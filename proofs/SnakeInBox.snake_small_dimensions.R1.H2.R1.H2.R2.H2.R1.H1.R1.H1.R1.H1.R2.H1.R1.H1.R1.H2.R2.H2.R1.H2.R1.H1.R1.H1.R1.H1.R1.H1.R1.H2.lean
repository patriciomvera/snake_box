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
def prevDec (w : Nat) : Nat := (List.range 61).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3580d503500d203440cf03380cd03280c803180c402c80af02b40ac02ac0a7028409a0254094024c0920244090023c08b02280890220086020006d01b0064018405e017005a012c04a0124048011c0460114044010c042010403e00f403c00ec02e00ac024006c01a00640180058014 else 0x610183060816e05b016b05a415e057015a055c14f0534149052013c04d813304c813104c012f04b812d04b0127049812504901230488121047011b04641180454110043810d043010b04281090420104040c102040410003fc0fc03ec0f203c40f003a00e6038c0dc036c0da03640d7) else (if page < 3 then 0x9682590958253093c24e091823a08e023608d023208c423008bc22e087021b0864217084420e083420b082420808081ff07f01fb072c1ca07241c8071c1c607101c207041c006fc1be06f41ab06a81a806981a506901a3068419f067819d066c19a06581950650190063818d063018b else (if page < 4 then 0xd8035f0d783510d4034e0d3433f0cf833d0cd83350cd03300c943240c603170c583140c4c3060b882e10b802df0b742dc0b642d60b4c2d00b3c2c00aec2b60ad42b40acc2ac0aac2aa0aa42a80a8829f0a7829d0a602970a542940a4c28d0a302870a0427109b426c09ac2670998261 else 0x10cc43210c042f10b442c10ac420107841b105840c102c40a10244080fec3d80f5c3d60f503d30f3c3ce0f343cc0f103c20f043c00ef83bd0ef03b90ed43b40ecc3af0eb03ab0ea83a90e7839d0e643960e2c38a0e243880e1c3860de43780dd43730dc836d0da83670d983640d88361))) else (if page < 7 then (if page < 6 then 0x13884de13584d4132c4c613044c012f84bd12ec4ba12e44b812d44b312c84b012bc4ae12ac4a612844a0127049b12684961250492124048f1238488121848311f447c11ec47a11e447811d847411c845e11684591150452113844b1124448111044110f843b10e843910e043610d4434 else 0x160858115fc57d15ec57815dc57615d056715945641584560157c55e15745501534546150454014fc53e14f453c14ec53a14e453814dc51a1450511144050f143850d143050b1428509142050714185051410503140850114004ff13f44ee13b44ec13ac4ea13a44e8139c4e613904e3) else (if page < 8 then 0x191463318c863118c062f18b862c18a862918a062718906211868615183460c1818603180460017fc5fe17f45fc17ec5f817dc5f617d45f417cc5f217b45eb17a85e917945e417545d217445ce17285c917205c717085bb16d85b516d05b316c85b116ac5a9164c591164058f1614584 else (if page < 9 then 0x1bb86ed1ba46e81b9c6e61b8c6df1b306c81afc6be1af46b91ae06b71ad06b31ac46ad1aa86a81a9c69f1a7469a1a646981a586951a506921a446901a2c6891a0c6821a0467c19d067119c066a19a46681998665198c660197c65d19686561954654194c652194464d192c64a1924648 else 0x1e0c7821e0077f1df87791de07771dcc76f1db87691da07651d8c7601d7c75d1d7075a1d647561d5474c1d2c7481d1c7441d0c7401cfc73e1cf47381c8071f1c7871d1c7071b1c687191c607161c547141c4c7121c4470e1c3070b1c287091c207071c187051c107031bd86f51bc06ef)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1ff47fb1fe87f81fdc7f41fc87f11fb87eb1f987e51f907de1f747dc1f607d71f587d51f507d31f487d11f407cf1f387cd1f307cb1f287c91f207c71f187c51f107c31ef87bd1ef07bb1ee87b91ee07ae1eb47ac1e787961e547941e4c7901e3c78e1e3078b1e287891e207861e14784 else 0x23888e123688d4234c8d023388cd232c8bd22f08bb22d88ad22b08ab22a88a922a08992260893224088b2228885221088322048622180858215c8562128848211883920e083620d483420ac82a20a4828209c8262094824208c8222084820207c81b2064818205c816204480d201c801) else (if page < 13 then 0x25ec97825cc97225c496f25b896c25989652590962258095e256c95825589542544950253c94e253494024f893d24bc92e24b492c24ac92a247891d247091b2468919246091724589152450913244890f243490c242c90a241c90123e88f923e08f723b48ec23ac8ea23a48e823908e3 else (if page < 14 then 0x28bca2e28b0a2b28a4a28289ca122840a0f2838a0d2830a0a2824a08281c9fa27c09ed27b09e727909e327889e127809df27789dd276c9da27649d8275c9d627549d427489ce27349b926dc9b626d49b226c49b026ac9aa26949a0267c99d267099b26689962650993260897f25f497c else 0x2aa4aa52a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a04a7f29f8a7d29e8a7929e0a7629cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a51293ca4d2920a472914a442908a4028f8a3c28e8a3728cca3228c4a30))) else (if page < 17 then (if page < 16 then 0x3560d533538d3e34e4d283490d1433f8cfd33e4cf733b8ceb33a8ce53388cd532eccac3290c7531ccc7131b4c693164c573154c4f312cc4930dcc333090c20303cbdf2f6cbc52f04baf2eacb952dccb6f2d44b4d2ca8b292ca0b232c68b152c50b0f2c28b042bdcaf22b84acd2b10abc else 0x3e9cfa53e70f983e5cf913cf4f3c3cd8f2d3ca8f293c90f1f3c68f013c00efc3be8ef13bb8eed3ba0ed63aa4ea73a94ea13a74e8d3a24e873a0ce7f39f4e6b399ce57394ce3d3840e0c37d0df03754dd4374cdd03738dc53704dbc36dcdb2369cda23644d6d35b0d6b35a0d663574d59) else (if page < 18 then 0x43350c843190c5430d0c142f50ba42e10b342b90ad42a90a942a10a742990a542890a1428107341c907141a906941a105f417905d416903d40f103b40e103640a102740990234085020407d01c40690113ff8ffd3ff0ff93fdcfee3facfea3f60fd73f4cfd13f20fc53f10fbf3eb0fab else (if page < 19 then 0x45f117a45d516e45b116b45a9160457d15e457115a4561152454514f453514b4525145450d14144fd13b44d913544d113344c913144bd12d44a11264491123446d119445d116443d10d442910844190ff43f90fd43d50f443cd0f243c10ee43a10e743990e443890de43710da43450cf else 0x4a552934a352884a1928449f127549d127249c526a49912624979258494124e4929242490523f48e523848d9222488121f4871219483d20d482d1fe47f11fa47b91ec47ad1df47751db47451cf47391c5470d1c246e11b746d51b346bd1a746951a34665197465918b462518845f917d))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x4d993654d913624d713584d5d3564d5134e4d293484d1d33f4cf533b4cdd3364cc132e4cb132a4c9d3224c8131f4c793184c593144c2d3084c1d3064bfd2fb4be92f84bd92ef4ba52e74b952d94b5d2d64b552d44b2d2c64b112c34b092b94ad12b24ac52b04a9d2a34a892a14a5d296 else 0x513944d51154445109441510143f50f143a50d543350c542f50b942c50a5428509d4265095424508d41e507541c506d41a5065418505d41650514135045410503d40e503540c5029408501d3ba4ed93b14eb13a84e8939a4e5d3934e4538d4e293884e0937f4df537b4dcd3714dbd367) else (if page < 23 then 0x536d4d7534d4d253414cf53394c9531d4c553114c353094c153014bf52f94bd52f14bb52c94b052b94ad52b14ab52a94a952a14a652954a4528d4a2528149c52654985231487521148351f547c51ed47a51e147751d947451cd47251c547051b546a5195464516d45a5165458515d451 else (if page < 24 then 0x5519545551154054f153b54e153654d553454cd53154c152f54b952d54b152b54a9528549d5265495524548d522548551f547551c5461517544d5125445510543d50e543550c542d50a5425508541d506540d50254054ff53f94fd53e14f753d94f553d14f353c94ed53b14eb53a94e6 else 0x594d64f593964d591163d58b962d58b1627589160e583160758195fc57e95f557c95e8579d5e657955e157755d857255c756f55ba56e55b756d95b556b95ad56b15ab56a55a7567559c566959956615965655592563158555fd57d55e957955a9563557d559555d5565551552553154b))) else (if page < 27 then (if page < 26 then 0x5d997655d917625d7d75c5d617515d297475d117435cf973c5ccd72a5c797125c3d7055bfd6f45bcd6f05bbd6ea5b9d6df5b656d25b416cd5b256c75b0d6c15afd6bd5af16b95ae16b35ac16ad5a9169c5a5568c5a1968459f167a59e167759d967559cd67059b166a598965f596d65a else 0x61b58676199865618d85f617985b61698596155851613d845610583b60e183760d983160b1823606981960558136035809601d80360057f65fbd7e95f717d95f5d7d55f497ca5f1d7c25ed97b55ed17b15eb97ac5ea97a75e997a55e917a35e897a15e817945e4d7835e017725dc576d) else (if page < 28 then 0x653594a65219446509941650193f64e593164c192f64a5928649d925648591e647591a645190d643190b6429906641590363f58fc63e18f663cd8f2637d8b762cd8af62b18aa629d8a1627d89e6265898625d8966255891623588a620187e61f587c61e987961e187661d587261c5870 else (if page < 29 then 0x6a25a796985a566955a536949a516935a4b6865a166839a0d6831a04680d9fe67dd9e4676d9da67599d567359ba66e59b866cd9b066bd9aa66959a2667999c666d99a66619966651993664198f6615983660997d65c997065bd96d65ad9696595960657195b65699596551953654594e else 0x6eb9bad6e99ba46e75b9c6e51b896e1db6b6d9db656d91b616d7db5e6d71b596d45b4f6d2db4a6d25b3e6cd9b336cb5b2b6ca5b286c9db226c81b1f6c79b1b6c51b126c41b0d6c2db086c1daff6be5af76bc9af16bc1aec6badaea6ba5ae86b3dac86b15ab86addab36a85a966a49a8a)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x72f9cbd72f1cb772d5cb072bdca77295ca17281c9e7265c95724dc927219c84720dc817201c7f71e1c7771d5c707161c4e7135c49711dc4070f9c3d70e5c1a7015c027005bfe6fe9bf86fddbf46fb9be96fa1be76f89be16f69bd96f45bc96f21bc76f11bc16efdbba6ee5bb56ed1baf else 0x7689da07675d9c7669d94764dd90763dd8b7615d847605d6f75b9d687599d637571d597561d577559d527541d3c74edd3074bdd2a74a5d26747dd1e7475d1c746dd1a7455d127439d0d7421d077411cfe73f5cfa73e1cf573d1cf373c9cf173c1ce9739dce67379cca7325cc67311cbf) else (if page < 33 then 0x7a61e977a59e947a4de927a41e8e7a35e8c7a25e817a01e7e79f5e7a79e5e7679d1e7379c9e6f79ade6a79a5e657989e587955e54791de467915e4378f9e3d78f1e3a78b5e28789de1a785de167855e107825e057811e0077bdde0776ddd9775ddd1772ddca7725dc87711dbf76e1db6 else (if page < 34 then 0x7dcdf6d7da1f657d7df587d51f537d45f4f7d2df477cf9f397ce1f367cd5f347ccdf307cb9f2c7ca9f287c95f227c7df1e7c75f1c7c69f177c59f157c3df0c7c25f087c19f017bf5ef97bddef17bb9eeb7ba9ee47b8dedf7b79eda7b65ec27ae9eb77ac9eb17ab5ea97aa1ea27a81e9a else 0x81f607a81d606f81b606b81aa068819e06681960648176056815604e813203880da03580c603080be02e809a023807e01c806a019804e011803a00d802a00680060007ffdffd7fedffa7fe5ff47fc1fef7fb1feb7fa9fe77f99fe27f85fe07f7dfde7efdfb97ed5fb27e75f977dddf74))) else (if page < 37 then (if page < 36 then 0x85fe17585ae16a85a6165858a159854a14d853214a852614584fe13e84de13684b2127849a123848a121848211d846a1198456114844610a84020fe83f60fc83da0f583ba0e1837a0d2833e0c283020bd82e60b782ca0b082ba0ac82aa0a9828a0a0826a094823608b821a08081fe07e else 0x88d623488ca23188c222f88b622b88aa22988a22278886220887e21e887221b88622168856212883e20d883220b8822206881620488061ff87ea1f787d61f487ba1ea879e1e687961e4878e1e1877e1dd87721cd870e1c286f21b386ca1a7868a19d8672196864a190863e1838606180) else (if page < 38 then 0x8a9a2a48a8a2a18a8229e8a762998a622958a522928a3628b8a262878a1a2848a0e2828a0227f89f627c89ee27a89e227589ca27189c226f89ba26c89aa2668996264898e2628986260897e25c896e255894a251893e24e893624c892a2498922247891624188fe23c88ee23a88de236 else (if page < 39 then 0x8c923218c7a31d8c7231b8c663188c5e3158c4e3128c3a30c8c2a3078c1a3058c123038c063008bfa2f98be22f78bd62f28bc62ef8bba2ed8bb22eb8baa2e98b962e38b8a2de8b762dc8b662d28b462cb8b222c78b162c48afe2be8af62bb8ae62b58aca2b18ac22af8aba2ad8ab22ab else 0x23cf8daa3698da23678d9a3658d923628d863608d7e35e8d7635c8d6a3598d5e3568d563548d4e3528d463508d3e34e8d3634c8d223478d123438d0a33f8cfa33d8cf233b8cea3398ce23378cda3358cd23338cc632f8cba32d8cb23298ca23278c9a325))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2553 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 57, refAt (2496+i.val)<9168 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2553) : refAt i<9168 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4114, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2553) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4114, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160801761273127397 79450360238507686 2603907824553382 160238540666378094) (.w4 343615454903345642 206396399461800818 214138584868787630 194997934235523018)) (.seq (.w4 299002749170685090 134760674299547354 40326893323882094 144194518576730414) (.w4 64081705749516654 136587611575486194 59471680142378794 291963366452831350))) (.seq (.seq (.w4 134485633151737390 358391370716751838 195283240384794990 352626738722838478) (.w4 212594887663357954 59465004736685778 202458648840968982 359133030059547506)) (.seq (.w4 11752810996900989 154743877158085759 113929443113632610 226524080835594442) (.w4 111960161980983238 358108508450260714 2603907688760986 214660432070294)))) (.seq (.seq (.seq (.w4 291966360181080066 286901081906291174 195278125030249894 45533106660253850) (.w4 359095749743284586 261003747436693735 130956918013231986 128704448133669418)) (.seq (.w4 38211390184036774 64537280376022974 159387020380284086 133357066217917578) (.w4 247216357028727014 212871981816812974 144186787466387610 80191671684629774))) (.seq (.seq (.w4 62559692700583709 59465757382477610 295622322266252826 292106835540386338) (.w4 212731257213623154 45533106713466818 82799302074503530 79448882974629426)) (.seq (.w4 154745036853676786 358109088305972082 14708882462941202 59320930806726990) (.seq (.w4 70375295094170 305338891093090794 132653838301077862 195138478403692058) (.w4 148416643101823406 45532977714499314 293061109677363562 129551866770032846)))))) (.seq (.seq (.seq (.seq (.w4 42583288930439470 25825339983069606 349803029490108490 119144207693713194) (.w4 207523789881936498 132649946880738954 280287618074479746 129981543898095150)) (.seq (.w4 126879632639330534 134767082352479266 159250419055663986 144196318134080942) (.w4 349668777699905658 311392608972220363 80192728429825742 95773585284731181))) (.seq (.seq (.w4 114920386367262422 93213876160893294 79450339020181154 229054984628016514) (.w4 45821007107921754 8655435310371030 144190348176073842 124766654892802050)) (.seq (.w4 212860740373682 212588505385476582 357829691216598438 11615565134366930) (.w4 118998204302305234 343190150059337222 217232370062923418 212732257905216494)))) (.seq (.seq (.seq (.w4 343615442069559202 8655435172614510 58759698944692226 11753407842159962) (.w4 148411729757536258 59465005669357466 343230080423757462 269166882503990013)) (.seq (.w4 131946087590986474 93100694084979066 262792430684147834 152630160646018710) (.w4 154741059695478994 40331364475666750 358531030197806618 11752110731106042))) (.seq (.seq (.w4 111958971942633626 59461590977809010 59330032118735986 211035943253774010) (.w4 159394528060841854 326866809107588646 195278125030249894 144194518468728770)) (.seq (.w4 357550076861026426 352628714283142766 131951159201474258 95497015217950402) (.seq (.w4 214138404405578734 52285631649126338 152632720402744954 10063050398302502) (.w4 356184078877094 38071769154127378 299563912374190082 8798964312122394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 207523789881937506 159395485622015758 112945882531569738 44973923519897706) (.w4 80153966354566862 195001765408084334 352626738705404334 212594887663357954)) (.seq (.w4 154716626911307474 45820199625884506 84662990485917870 242424380303019658) (.w4 247213355052243366 40046311774425518 330666897214872590 42854567533547954))) (.seq (.seq (.w4 295620410698171298 125443074578780282 354597926772739750 352297169129070) (.w4 111960526791312586 59752085445740870 207664497232905882 105909029577362822)) (.seq (.w4 202459430574951358 212730673146437742 134621895298192986 211039933537494847) (.w4 59183556324695598 353466250254683242 353503345791933298 354591518681536541)))) (.seq (.seq (.seq (.w4 105768292101588634 280289413502800306 195280809475118714 125439337946748830) (.w4 288867549726575346 59320930809611930 305470720731188634 300830348033726318)) (.seq (.w4 159253970975529998 40325398688241070 108583020470800386 242852743433462307) (.w4 74667437547261898 111960840454735602 129972885427783370 353606386323755442))) (.seq (.seq (.w4 307445113046900842 156858981084367886 358398955651409726 130823039670620282) (.w4 357552550797845578 358433869513172774 130683277125560177 308011434512942814)) (.seq (.w4 212590506858188422 195279619645574874 241295130635053007 234679914308243538) (.seq (.w4 15551584808541430 208225978106187346 82658830809503150 147284352178653306) (.w4 275072342380975842 69454842039706358 130819513376375686 143206336670273210)))))) (.seq (.seq (.seq (.seq (.w4 314938671205123238 238480453583179865 147571225878266034 147987893606227494) (.w4 358531030197150454 356844409620865586 107879169735987330 283662895515899482)) (.seq (.w4 81144072070699890 124766654690428714 59463717086234346 58759698943116950) (.w4 159250822626613102 194429018405148078 41873515350267298 134201451248190770))) (.seq (.seq (.w4 107879826871616782 212592937896445234 59465508021800666 48626140305622678) (.w4 353602537587110 37788017794942010 38210243161167366 159253124704182594)) (.seq (.w4 133354721087527794 195279619645579370 107914581821429162 147282050308706413) (.seq (.w4 209351010417190766 266065293334485706 15551584808541430 36526238270564170) (.w4 143206353862594994 324618943275640687 61855197848213314 36525460714494414))))) (.seq (.seq (.seq (.w4 128991867538706866 84233699695298271 205410859075314998 310396631505245922) (.w4 30471785805709634 40325338543096058 85360139684253670 54262825261010594)) (.seq (.w4 226801471183200094 74665556226805870 61861567284055110 40322680166485586) (.w4 116464010521677954 134619275331702294 293652761750998010 83529668656961434))) (.seq (.seq (.w4 69738696155662962 211037674172909326 35536948107083810 53410244101866854) (.w4 198373860001513482 299560910048396494 247210258315808442 291963989256247062)) (.seq (.w4 195138487065711026 128996749681989402 212306433556156034 78041323385981446) (.seq (.w4 147004814226164458 259735551250206346 280421226063922514 133775842559067406) (.w4 261199642 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2551,5172638438721096842348962319138962),(2335,702384678603142164289627705868153765707788),(569,23386858698222689700300536101054225201772620415053),(678,13252842640558981104169422451611423779608724447301745123411414357433761802),(1641,1569464023188723007273339340212037754337106696076137848861),(2184,862823205564475442773641026981240190684882259867162234829433387720768),(2546,2509111532166133921264620532827440044892028992),(439,162923432997689953274143897396237692275757343132550351681797750830),(252,12907100566611080221785786670744204783231989251185601755545664),(1992,729284907354869573562217629425869900265855854725928720061835126433286100869247007557094634875493645844686583328257869348057821454340)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 208225978106191649 194430324114920878 241260578412758182 3737504411094622) (.w4 208230513627562070 114916653112856174 29207051098721726 194855070578049926)) (.seq (.w4 78004645339010462 64110412115282330 123927650017939554 131801592122114702) (.w4 45810153411117666 79457232354087002 262833480790904942 307583118821493742))) (.seq (.seq (.w4 293655308728735694 94085560088729498 78463466952134106 29625926400804490) (.w4 38069501391210014 198373860147402134 299560910048396494 133354721087524538)) (.seq (.w4 206960826917396586 59465005675911110 159393862265538198 247211357711570718) (.w4 6545093187046994 131944412672495718 116463585298157046 74665556202950386)))) (.seq (.seq (.seq (.w4 35545697142775586 198375436400267238 1196446932468474 75368779747885062) (.w4 59462754949074030 133352818278605122 159394115736246126 207945989348066318)) (.seq (.w4 195001765408090058 213997310459712938 352628688712177606 350904681375537050) (.w4 159393961132756666 300163833443587502 350965513921832061 350937837374607573))) (.seq (.seq (.w4 73982961582326 252703340889973226 283662848207160982 156856713364316498) (.w4 134760034312064538 148413640886131570 31032956838057882 269446708338558074)) (.seq (.w4 73982970109494 132646893383779994 283662848086049014 343615442154496106) (.seq (.w4 247210189406801518 300127223142617518 80191671812034562 231031408426428165) (.w4 286902228505923266 148413640968049074 80158961201914194 357550077048590690)))))) (.seq (.seq (.seq (.seq (.w4 290316229492156198 307445830380756533 247214256930360334 144194716019659182) (.w4 358392792322613402 349673051192367002 132653837066675274 247207844541046890)) (.seq (.w4 49470027169244882 131099575423537426 300162600693074522 190493952364451081) (.w4 216108136591332578 55808098700039362 184864341155845274 182893960484164738))) (.seq (.seq (.w4 75087399295980606 203301519105397858 180642100538974546 178249485925159934) (.w4 206678398441296826 174871678826910614 173042039937110878 171071654968759078)) (.seq (.w4 168116081811722986 165160500063834762 162627147961799238 177967474060890626) (.w4 329120709116629470 196262406839799510 3035427619275418 19783192902566330)))) (.seq (.seq (.seq (.w4 84374536110016430 31033546329362734 282532163725364898 156993899053778182) (.w4 127020370127690414 130819607976152622 180924576221832266 352626738687448666)) (.seq (.w4 167834233149133798 128570183493685370 83529668774926094 59463888889383538) (.w4 113367162940755082 271837901229722962 160799072458182350 214422439208620502))) (.seq (.seq (.w4 185287202138034626 186553251147617438 188382855700747778 215826738922853630) (.w4 201471386315199774 23996366864066258 55099892775191794 71552043122698)) (.seq (.w4 37928759579182130 195278129337672002 44095590817271482 133630337861752266) (.seq (.w4 232857220396163798 156861566816423554 148412081846423174 115899291022857730) (.w4 38210243162341958 195278129337672002 133495458643250874 112943649139136982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79310353069579822 133357680324317486 81982363735982167 22871695245906094) (.w4 75093047339191946 129974994094596822 314517502582653022 74665577642795773)) (.seq (.w4 318560277845582570 95494442635301106 214413656093825862 156576995082442690) (.w4 207523764075040326 111958572597315274 112943649099025702 271837896934492342))) (.seq (.seq (.w4 129549165156433922 325455710401267918 358397585760783982 352296879595826) (.w4 159391568835445818 247213951847044526 144196318134080934 291969894852667314)) (.seq (.w4 3071711292624590 116182110296411629 8800815341572462 353609255363224610) (.w4 352296879596242 111960526998799418 132649946880743206 271843012457598090)))) (.seq (.seq (.seq (.w4 144190335045799630 194997749687851890 357552550815406018 299007465055135526) (.w4 31033261635512266 148834388661829726 198375423515496422 272124156470822094)) (.seq (.w4 59462755024044046 132646893370024258 291968576296259278 207945989348069810) (.w4 326870361149083650 195278125030249894 358434110159001498 131805315782477321))) (.seq (.seq (.w4 70722737759520570 152599023163084390 131803567735768434 154750633177713242) (.w4 199919485838501774 226521044294242306 128566979238631002 14854138144163738)) (.seq (.w4 38069501346907678 159391568841737478 194997745273083310 144227228878442858) (.seq (.w4 304767948054660617 74249313834050302 45256450636844654 127020370127688046) (.w4 129695550610279982 128569745272017018 55105063979130954 70564200644618)))))) (.seq (.seq (.seq (.seq (.w4 159391568835445810 134762095900956078 134201173370110135 156996578871419394) (.w4 198233281573229990 261459855775043318 109290105154774301 96899909601431282)) (.seq (.w4 357935018648209114 307730010986579666 159391568754446338 36953809808233902) (.w4 74382028483268554 157000646476107374 134756340787914014 107600297533967974))) (.seq (.seq (.w4 37788017834659398 208511730871631878 194995838304850354 325462969064915127) (.w4 353610960465235650 352296879587510 128424949120566330 64530318194445422)) (.seq (.w4 58904976294221606 128568559726823066 112945272650009586 133357066207043690) (.seq (.w4 194997749687851890 212594737534279834 6449677347268306 153759728344566373) (.w4 131942368193745138 307732012356935386 127727493441327462 208647318804696290))))) (.seq (.seq (.seq (.w4 134757594703005910 154745655236559982 352296986155914 286897899330667722) (.w4 311141890111508914 45532488175658481 154742953943043802 195278129289698186)) (.seq (.w4 43136050932162522 156856043341422802 98595476768921498 152632110446454259) (.w4 306598231451569826 43136050969649114 156853320332157138 98595476764724866))) (.seq (.seq (.w4 130965589645002646 36951091898290350 48486493599901630 159391572959888698) (.w4 353293394187694 134619936930202826 47118361921127694 245520716758853565)) (.seq (.w4 159391568600310314 295620406403077550 47118362041716858 82547259423400001) (.seq (.w4 130960160802152970 241022224019300906 313778256854458810 47080656326435774) (.w4 116469009870947598 43879958 0 0))))))))
def a1 : List (Nat × Nat) := [(1992,11485422667859827961564016068489684999210920599731549287755167376508968989),(2493,85740317212297627476621565381268684812),(2546,37388675394149630088576971077212241984),(1024,1020139065046590574951383908491),(45,306288028828849001213172028125509463900224),(2210,115805783791711017686621649387239479261964992619887014845959406851127587110943),(2428,8965456465265365644192968963498138),(334,5020326136089615579155011958181246592829298018485776550032194298402949377938802503909131145110075588478922594561471126715130474748035079)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 39908572092237113 207666919480955242 79593009080506122 43136050963480998) (.w4 134762632786550994 68332077381362315 129975793118939814 126738899633118090)) (.seq (.w4 14853764437058186 148416703089672202 83529668656961434 59465203164711538) (.w4 286897418207562686 311142946679101342 242985311668864841 15696887976101690))) (.seq (.seq (.w4 3173592152608366 85221134368971678 275362287035156842 214418423410661794) (.w4 207664699059017630 150209131596681650 130956943808858226 131942355473600786)) (.seq (.w4 9642131000329306 132649611999645318 95639508475151470 308993878064302834) (.w4 159387089122174910 5702297349592494 295620410698171494 309027894339637370)))) (.seq (.seq (.seq (.w4 325037397679613885 212588505491513898 307696764773142962 154744822247007730) (.w4 74387289829352150 195133745515662958 159391538685091802 352296914064814)) (.seq (.w4 212588505479054538 129551785316753999 246652389167403310 107741992782865342) (.w4 116467317795656042 311107285501942382 109708486450677598 64530687561632878))) (.seq (.seq (.w4 5701682956929878 105767441675911590 206256967495516166 208647374533625030) (.w4 286902391784544010 195283240384795058 201471858729489834 358398775410890658)) (.seq (.w4 349668777699905658 85361978132758710 131942368285362770 47223833494889414) (.seq (.w4 156715984457898470 95352492746838318 321804532931169958 130820217816810814) (.w4 305329987482879298 156573997142052986 52567183890420070 132932774760874886)))))) (.seq (.seq (.seq (.seq (.w4 214279361147377958 305329987482881010 212588767334960826 84803272553432387) (.w4 217512813256609418 82548805548050554 292813714104322350 136596532276559970)) (.seq (.w4 129974427082360894 156715821113476418 156573997114793450 159250423227813510) (.w4 107600349134656942 43700173633168498 132654263267558846 47397461832831098))) (.seq (.seq (.w4 82687966781833961 80013288753401486 95633273055414870 330385332129696934) (.w4 3456630803601242 136596532178527822 159248460319889874 305480736607248538)) (.seq (.w4 71839952346126 305329987454312806 156998619075777962 170760287975577498) (.w4 170508498856252810 168960416547672666 167412360008897146 168397445115613814)))) (.seq (.seq (.seq (.w4 171212362390508230 24846645809812119 163330990021481162 164738309071770258) (.w4 164884836177089130 167412329799418218 168397518130844270 171212362390508230)) (.seq (.w4 173182747358991122 175012394838987594 206819127338406778 178390193346778022) (.w4 180782807960327134 183316160062231590 164598142833071218 183593700845229210))) (.seq (.seq (.w4 196264112070529590 186976159376152018 186554659946176010 305475840405476514) (.w4 161501213693907482 160234529052496354 206396399461798334 45532660127831470)) (.seq (.w4 81982368030956007 130956935368347822 70161574499916034 152638153620135606) (.seq (.w4 153759728353878158 56510128136194650 154743293061828310 214138584868788174) (.w4 175998373307553738 291965389354770586 71426244818183282 65235315571624562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119136678407767930 66078043986529642 43699486258038418 300826383557920090) (.w4 305329987482878918 148413636707028666 151648739100399014 188523640410674386)) (.seq (.w4 59465125860281546 195278125045057174 212588762944181854 190213302021592334) (.w4 52567184021494642 203587306193486726 358254189482153630 291970680907179082))) (.seq (.seq (.w4 252704178686987250 94085560095147818 59463528114359406 212860923217558) (.w4 286902026642465254 195140071896584622 156998619075772598 349668777699905898)) (.seq (.w4 76073303955443430 31881037719477362 342072913282797222 353888754568331330) (.w4 129973340455505706 133772372223010382 326866809023432002 291970857055756442)))) (.seq (.seq (.seq (.w4 94085560263975402 107175516644510470 59322666075752206 71839775528814) (.w4 212143480840550 286902026642465254 195140071896584622 134762095915630774)) (.seq (.w4 357554260210946414 269160968544488199 270853988814488298 93101875170446990) (.w4 154743795540888154 355964985886445190 231443871517052638 243269376571409686))) (.seq (.seq (.w4 193307018454703598 128845275996427654 31747163501567506 132932770564997386) (.w4 252704178596030406 300826383555167210 33988921645269410 132654400706643554)) (.seq (.w4 156998619075777962 212588758720515822 275636675268874599 151648150633908426) (.seq (.w4 351355136167710894 142216359414146562 129973340455505706 122091006097166694) (.w4 99294401994624546 195001765299687790 352626738711172698 358391297871253094)))))) (.seq (.seq (.seq (.seq (.w4 64530614694912490 59465078595324530 40884405920007830 283660456067006466) (.w4 247211357711572954 349668777699905658 150205115745894582 130964052162709618)) (.seq (.w4 3457493893326594 142225670935478338 74240414656571210 156856709165682286) (.w4 109286213907455646 99294406288936474 214001326227656438 358398775410890694))) (.seq (.seq (.w4 83535411237167210 59322666024635502 71839775528814 212143480840550) (.w4 286902026642465254 195140071896584622 212594887663354038 150205115802003154)) (.seq (.w4 130958820637212698 150278940866715282 154743293044787801 58346128148991654) (.w4 3452859638940942 270994819529933850 342344647087686682 2322273924485474)))) (.seq (.seq (.seq (.w4 203862420280906094 129973340455504910 99299800842574262 5419864341676998) (.w4 94086818558315814 59470911056707590 59328563235725798 291968576296259258)) (.seq (.w4 247209927345119194 195138478586269318 214138619212272046 212594737534279834) (.w4 70408459000293074 3175035265945250 93203598278856274 30333445196156582))) (.seq (.seq (.w4 128849098356625058 85224879515312662 147283183876645426 212587865504551046) (.w4 71426244707028582 194432454435867250 226521044285855074 134203731781323886)) (.seq (.w4 134760687147484430 114920570116083838 78043432060390082 324613338637995658) (.seq (.w4 350093987856061902 58759698905235562 324650305148486670 78041323231451025) (.w4 244113170156292210 147285709354113250 324620416644094738 42700902))))))))
def a2 : List (Nat × Nat) := [(1189,479385465848300689524211723),(1054,37388675394146606593355239097966854208),(45,306865537557180764203989403848989280500778555772910378952071126823547323290608193514097160164955614634015),(1939,47139137144544924246945469889867731654693993578531),(2306,216720459976090864074007079452036198816447413114292150884965218071425229029637509489029707408320944660497),(325,177674939195297554857495012729168853836147864227893687701024997141296954478219356364758315470529389095727406288234011139364137736790046020450429487074795551)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127301596182676757 148549533546651214 307585837586907318 326873749771720998) (.w4 214278974454175694 212594737534279834 111958641562946546 75929685351796290)) (.seq (.w4 211037656992516278 36240588333973506 16396224497386854 194430001951868518) (.w4 493902096438686 283660456065827902 194998136160719278 208225978344083150))) (.seq (.seq (.w4 208086331831162286 217474800501330042 30332530208478926 3167248490237578) (.w4 269446463521359130 214000080673377830 132649152455972762 45991916588436466)) (.seq (.w4 79755438792269 493902096434226 194998136209474622 272999625597457834) (.w4 31455028388889329 331655229398782054 194610699997089414 147281878222176865)))) (.seq (.seq (.seq (.w4 194544515624670614 245802509814794442 272964230686642306 48625487412659470) (.w4 198370647330718458 299560910048396494 133354721087524538 36666228341544362)) (.seq (.w4 46806104905260623 148698543400748198 272964243581111694 308014793092695322) (.w4 6406912306382910 201331520779390710 357552550815536734 358391297797334822))) (.seq (.seq (.w4 107175516627863878 59322666075752206 48625908201756526 198370651625817702) (.w4 299560910048396494 247210258315808442 291963989256247062 349668249279861170)) (.seq (.w4 6443269329065386 130960727600857221 59465203313352170 198369668274521750) (.seq (.w4 299560910048396494 207944499064671930 159394115596260774 208086331687376670) (.w4 85643268295853074 356842820241918554 58346570544517230 331656161342591110)))))) (.seq (.seq (.seq (.seq (.w4 148549847325152718 307582899643027546 132929871508742706 206961544116242498) (.w4 57638055243883154 71053825213646 124767200073941002 38211389912320626)) (.seq (.w4 132646893382600346 291968576296259278 207945989348069810 326870361149083770) (.w4 195278125030249894 357552550815406018 358433869513172774 245239344846022013))) (.seq (.seq (.w4 355718256075021610 243972492784245026 199501340750847298 3871322587993718) (.w4 111959543370289030 137711711913446694 130538042773117755 355722027280437114)) (.seq (.w4 46945300400375046 127442075895795598 194999334351867418 201190375150523818) (.w4 208086722476185206 137711896498602954 315751949156385915 93354995943679374)))) (.seq (.seq (.seq (.w4 139404581884989094 222999746660598158 39767482335560862 14707091166397510) (.w4 318277836359794690 199501340714008614 138140019023615570 2603761677965078)) (.seq (.w4 232675428498997494 139964662906300286 239008671379296134 337844616567524082) (.w4 138701048976844154 38495686665110050 326867019559145070 201190375293132954))) (.seq (.seq (.w4 206257143770718698 195136743313315422 357554526431155994 109708288907089818) (.w4 123359945549876518 349670585653331610 232572931352140658 36663462314443294)) (.seq (.w4 132785835611325682 46945300573791642 194996070345802918 207943854743819690) (.seq (.w4 212588243242522394 315751655822034182 140105550608014054 93626790006036678) (.w4 201190375038192286 44271283830162555 19079591233912834 44966669240833446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 40295768687838222 2329545294023410 316593212962180858 138135225879957182) (.w4 139823809266909294 243975699969578906 45251378246524146 202316627257001030)) (.seq (.w4 46946335765595207 232684636784231590 140248783579718414 139828868826998214) (.w4 242319042049415066 130956239362261125 116179378715173618 127445292816207718))) (.seq (.seq (.w4 214279356649118438 3876626872604198 2328656236184594 98587840252972794) (.w4 52716842297429882 4714712307508931 2322750547501810 130541358530724383)) (.seq (.w4 345309033503074206 70375208322666 301531166449008654 41878888346491958) (.w4 130819775606233750 138139933118633382 3871322653136662 2328656236184594)))) (.seq (.seq (.seq (.w4 36388188354744026 1901203781518462 246931300250877954 138706087251616150) (.w4 242280958489199134 134907682317992002 38495669533608002 115900897449283174)) (.seq (.w4 111960019972853030 59463558150425202 247213694217555082 159250423227819082) (.w4 207945727359391326 305470836618630938 139829049266999126 352628688712181706))) (.seq (.seq (.w4 273354872138045338 59183281498167602 140112474083757346 212590794470133626) (.w4 11161790107948662 138700177089826414 114634186941736334 114211892953156774)) (.seq (.w4 59181937163701250 85224952412835114 246083374834192122 139966973624520594) (.seq (.w4 202316674502823558 212588243242522394 137712854276312782 226942675929894634) (.w4 67485431796796590 226661691526547318 133490368970424638 298303412392764194)))))) (.seq (.seq (.seq (.seq (.w4 130542363737916430 305761528600661738 214423538699141194 200908852930353094) (.w4 36099283906532982 53411326419206486 9501049666994186 43417534520697154)) (.seq (.w4 195140011709371910 305476669346092826 139829049266999126 352628688712181706) (.w4 338653785379903386 2644783060427266 59746403248315701 272119539470501514))) (.seq (.seq (.w4 2607919274855974 493622927232914 38360107453449422 133354824013512722) (.w4 207945989335879510 305793865502365094 102109302054914641 312234890509878058)) (.seq (.w4 74382363320061674 196544019215615066 246089155860174294 139972763111198234) (.seq (.w4 201190375150521990 14847923164878454 39618103369334834 41589244216804678) (.w4 634489355174158 195136597270922450 305476669346092826 139829049266999126))))) (.seq (.seq (.seq (.w4 64635142273177498 138699670471378594 134899307189439058 262409146714619982) (.w4 338685983399551442 202316279353771278 35396799024268234 299561013167325194)) (.seq (.w4 198370814834836546 208086331634159310 139823809406637846 2752220444989338) (.w4 96900687882030970 58902432496850470 82827518815440318 23153638385848166))) (.seq (.seq (.w4 139119048170344074 6966576867770502 14288971922214566 129973340455502222) (.w4 121812163879838330 133631325508144118 36530481706110866 41588217847547206)) (.seq (.w4 1759392586342722 43417525895627174 245239143125419210 208230436280008814) (.seq (.w4 139826910385084186 357552550949754406 195143198648903462 326866809059218854) (.w4 155732518558406063 2893607655608655 37225334340653366 195027152764476490))))))))
def a3 : List (Nat × Nat) := [(286,1094396425604578366517079597114),(2249,318538193287471924403975209999303568539659),(2417,2431061640414210792289953728122398174513192971),(2408,8965456452268970352461939414138938),(2480,175118223705168547782909770928148730718128107526651915),(135,882820705812898538432540625502644560454975470052606853131),(18,48231984986030650034362168620072074529090293719051),(1387,557134678872480012813656981568),(1107,7527136316088006541376),(1385,974606192057230407194940239814892035725944493956723332231302769700381511376838663)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70383790134693 197103086810890478 207664527326778862 198092363660859330) (.w4 13301411891877378 354136661168691650 250584951439427802 115054140313114498)) (.seq (.w4 195137353100500206 5841750613364302 211121275995278 633569960986222) (.w4 210057116189399678 280847548742835286 132649633474351538 158265621675839046))) (.seq (.seq (.w4 144469318994300526 216386171254147142 214138619177406006 10213678298403186) (.w4 252563389618787762 290839884657530662 260611655534313626 13025774951137605)) (.seq (.w4 195564281612409470 260580324001912174 8092764245001250 142502657918828546) (.w4 74522782986735626 158263383848061010 222864914648864774 149116185797529142)))) (.seq (.seq (.seq (.w4 157139945035864002 224376692832276154 8796696467800946 79766955122039882) (.w4 349701651116402481 20062417168828633 55380203815895454 52293758753768978)) (.seq (.w4 79768991105877290 13867373632366417 315181607332813802 241859656637550546) (.w4 79732612649131698 207523789838423534 213995901683963662 132649045028575174))) (.seq (.seq (.w4 198088489724874310 23160037020243458 232007096034203750 20196506077698270) (.w4 57491270468043090 52285757229696598 44443752539161018 155033152873375569)) (.seq (.w4 11893569786944466 142503989084487686 158121847632234574 255233845566833902) (.seq (.w4 159393776349418934 213995901683967782 290837943262451654 62279755354019238) (.w4 349662764469652082 271837905524950826 158263714585844594 203160777336334119)))))) (.seq (.seq (.seq (.seq (.w4 88597137372387155 227504162276318430 168819610339968842 167130790542774838) (.w4 213012680624120702 165019758280380010 168960489556480578 5278309880271578)) (.seq (.w4 278175597875761374 74808290942984958 171353095583631450 173182747358991122) (.w4 175012394838987594 206678381260116858 178249451563324322 180782807960327138))) (.seq (.seq (.w4 183316155767526438 185427286814430314 188242109598209190 188522824367936026) (.w4 161501479938101758 161077038351329106 160799798282884034 20341469780711646)) (.seq (.w4 187256749748847586 198516190887612866 308571816044729870 206397069502125798) (.w4 207664505781688106 215826738922853718 299002242298746142 201331507788190694)))) (.seq (.seq (.seq (.w4 214279361011979870 290838913921258146 67344879003310030 102107072983795338) (.w4 118436547252784278 210052567621240554 144469001364898234 71041081479570)) (.seq (.w4 111964985224274330 59746295874913946 280282756319480974 149116164515371890) (.w4 13300102871553243 154988884608752066 158127851972405074 210620083090818630))) (.seq (.seq (.w4 305336275261658914 193027433318654646 11757312059973422 158270066977996802) (.w4 132651579100565646 59746296023422374 62279755354016910 15560045947587186)) (.seq (.w4 112943649088939730 157142315888614958 94648805589487626 318564036116154574) (.seq (.w4 42301547663655162 132652626898518938 318600852349849330 308433913054435701) (.w4 326587387182383114 70534107956142 207523789768303454 149116125767735054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134615882325888698 93213124528247182 250587120397912270 299533973221349926) (.w4 212259438926462 308426564371546114 318564169122518454 217230596175237074)) (.seq (.w4 108586954664384250 15562253595250206 132651617766936586 113367162949279818) (.w4 59746296023422374 62279755354016910 349670843303135858 271837905524950826))) (.seq (.seq (.w4 155871563956427634 93214164082038190 18933218860010122 57217114336988798) (.w4 197253371768930306 46515335746229738 208649689523361278 30330627698107231)) (.seq (.w4 40603218518940142 353091459816230 303078183505827250 318568541411549762) (.w4 207664497191753514 128570191938261134 271837905524951666 129693678116082034)))) (.seq (.seq (.seq (.w4 93213124542792978 30332912467118810 151933778773741218 253231176389039466) (.w4 302665110788441550 71521982809690 195560712504017522 23156138231927218)) (.seq (.w4 158263362441905426 158123204709912114 313921571545619162 352620051359668702) (.w4 105913273078195922 94084911592836390 59745033115862730 112945285534910106))) (.seq (.seq (.w4 247213694286504042 213995901707297866 195032933901866950 252557771517534789) (.w4 129973353596920866 309836696901977910 37227662096932842 157139936476729734)) (.seq (.w4 37266613229262606 128985996146055541 252553584128466923 278312731016924754) (.seq (.w4 128704744561254006 75935642538547574 93803333507943230 151928685251070598) (.w4 8800824019722218 207658638965280354 21154302120498950 195837819402000962)))))) (.seq (.seq (.seq (.seq (.w4 45670262195297230 158123204704281482 158269242271796982 353751990091849394) (.w4 112804320407653490 64670681988925090 74944621722142514 37233559095289554)) (.seq (.w4 130823039610456962 201331507728945486 157139940739847774 132650956321656526) (.w4 33144350677598362 37261918672978982 151901739490682701 15559986028808394))) (.seq (.seq (.w4 31737907821321959 237077030049219426 232432787536291626 136869494721552050) (.w4 158270109792804582 113226541598451526 94084911592836614 60026362092259114)) (.seq (.w4 59885620269876890 42574226442880662 8092858727072322 308566945366868122) (.seq (.w4 130823039659876778 213995901707297866 214138589153269338 144472982598127986) (.w4 208649689660069294 309871361582597155 97745078579306665 129549126544855350))))) (.seq (.seq (.seq (.w4 229341669528374858 5418846460387306 303228335377416202 208508462490390670) (.w4 154996138768668458 152918945556668034 98173819144438062 158120851218042834)) (.seq (.w4 128712973933681734 54685286910333150 144467197160522830 81141525224036110) (.w4 118440051968510578 212730892058035866 207416669024884314 217232142353243205))) (.seq (.seq (.w4 158263362370604270 300552682667839142 207523763925090718 59465443667547942) (.w4 201331469123914686 205127338729773938 151929011656788310 287462416858290846)) (.seq (.w4 264938323981440774 294217725926907318 349662764701258118 83530570589474086) (.seq (.w4 105766037198276394 37233980063156438 149116125893172082 129835128526280606) (.w4 195277674058550990 158118965682275363 114631043188728502 8363))))))))
def a4 : List (Nat × Nat) := [(1386,19184564008355736052865987468050068921787498283827291385618444),(1851,25912807824988815119625193239207731251515676961544721641119751),(2484,544489175789564510944241001003616129613840),(566,11751513049925054099144464005539733969595654881291987790675975),(315,7012962930960283001473973316878552954306494276781641946697402579169656837),(2516,8965451508669726639186531148980282),(1492,145079400374988602577789024),(401,2341865723676237311140867610853384223571814196881559511052),(2191,2709664653119232851261878578715698354260430169527153852421),(2153,2709676625740645866019082963839881390243961510901093629957),(1385,2609493476590070656334227470255244217055445023),(2042,82211124900635019602698247),(1629,10035537700449215938567),(2515,169258507090112042493141154),(2201,149915694021327166648098991),(264,20554664029418602380240737990654696877923311542279),(2090,956033998985184362961332922228541851160915076499359343577320548314450597928566789)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303222395437654185 284223405933008674 279440693629752686 128572571236635058) (.w4 114211892869271506 74944995520875450 60167082361294446 102108657832239730)) (.seq (.w4 128004287189426790 213012719262440306 294250973406762950 304214571771040053) (.w4 264979474192601486 151930140958982745 236513101094133470 264945402090688822))) (.seq (.seq (.w4 299560910048395846 144471101417131654 195560635092111034 131802296394489195) (.w4 278176130729447646 155029561241045722 58336094805893506 128568104518359490)) (.seq (.w4 195701445595043182 302655970876129614 158263856297610938 40751150212482551) (.w4 144471857292584490 325848799804853946 122516714807037630 8799088880323598)))) (.seq (.seq (.seq (.w4 20342895917729270 142498023436910602 264944680792692230 193024628642484234) (.w4 40884912540554682 133352818505220098 133638703107772558 13448696077422902)) (.seq (.w4 232007529830088954 144471101417131654 123743848026934862 122093050445761730) (.w4 84091059608948266 105766076106872706 83671887890550274 59181928534838734))) (.seq (.seq (.w4 93945144717674146 247207036913519222 157841888708990914 128572266339967146) (.w4 11757470921853142 302655971146796622 212860861219258 159391173601731046)) (.seq (.w4 53730605800033978 203443287405560965 11752828015677026 302661859437903874) (.seq (.w4 15555540594135474 53730945102454574 54369633465607057 320389491417220566) (.w4 20201814617165438 14707074008023086 198657005972953454 8655461010183698)))))) (.seq (.seq (.seq (.seq (.w4 280842132727865678 197984242133042706 13442713006318205 155024098050252510) (.w4 208362119945723790 312656415873376742 192323668567332282 157841162793850362)) (.seq (.w4 280842132730486954 94085560163176590 158262722555746130 59604149630740294) (.w4 113225119765958150 53697792166790826 247210193814624166 268007448570822990))) (.seq (.seq (.w4 155026979848657922 207387179809841486 22026664862355854 149119939534192974) (.w4 234682633093713930 105913273016714986 111964216152229538 53697792166266522)) (.seq (.w4 93211488159340454 191474957222087298 191758476637309662 216245944912907618) (.w4 342490993840954390 58343413569097266 253156387100102382 279861226740322525)))) (.seq (.seq (.seq (.w4 191340340065019434 189790312168101178 187397701849650438 185005087235839162) (.w4 182893960483902586 180360608381604918 177686518791476210 176280011489219502)) (.seq (.w4 174590195260003206 172619814586880854 170649429618529054 167553118972875490) (.w4 164738279008572030 162345660099793466 160794171881492986 210759287223030986))) (.seq (.seq (.w4 182331087680247646 257062565424206282 159670664304858546 164883277100161390) (.w4 3454367199985702 303228082156929270 71427467182122 353751990040206698)) (.seq (.w4 105912122040985418 119137971227659610 62279755302899206 60026362072730226) (.seq (.w4 59885620269221514 53697792166266502 190210651864244014 179238316244802418) (.w4 201471858730669982 167835994150868898 159811487629906062 294216536358983590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154003636360122378 150522770357558390 285776032144237542 158122680739890450) (.w4 216391209265472550 33998899091807922 126596791721066914 214548747192654)) (.seq (.w4 305331787076535970 195697442565981998 349665453120492982 247209321822884274) (.w4 213012332715380358 294216536336832454 22029593853103802 213992491392632154))) (.seq (.seq (.w4 197252799445307762 52573464395455430 155022611887227782 358251204572555050) (.w4 94084911592839918 59466418668111658 59324963891383850 54677551657198206)) (.seq (.w4 213010739154584494 132649491683021170 34024926467393618 155023311987481497) (.w4 242571994236135210 64531009654557806 127580347965182350 310679815998606878)))) (.seq (.seq (.seq (.w4 33988105867171694 132646721432389714 133353565746040974 74810915167962615) (.w4 134482227408732530 192884690044656498 15561033744061806 277044255193796618)) (.seq (.w4 357687322503227194 213012684885657678 83530798429833430 67344878993868442) (.w4 59745406809736842 201331469123914690 255513502747430442 116462790734317922))) (.seq (.seq (.w4 154041233397719262 292945479302191710 158126580561420174 18094308643505094) (.w4 129834883647471950 159387634637278926 64538809271650630 212730892058035866)) (.seq (.w4 37226704472053338 155871563914745254 34029247211578442 82547173459566521) (.seq (.w4 37514333984859410 98167952218718846 254664856969347086 129834325305138046) (.w4 83533590066170070 59463558398280122 201331469123914686 239926642204023666)))))) (.seq (.seq (.seq (.seq (.w4 247917372905820409 279856695452045594 39054904460255814 774062719444522) (.w4 11897048892768270 53132750519861602 235667207247302378 296046136736026302)) (.seq (.w4 214138619169279622 290837943263104618 94085487193950422 59463558398280122) (.w4 201331469123914686 8942841463642994 39094662905270282 132789597794013405))) (.seq (.seq (.w4 257908695291200346 150483811900526602 82546533466178046 18508124565343822) (.w4 279897574931103910 82263641154193525 293792361133967658 257901698789478710)) (.seq (.w4 125616748900057434 134618403460025734 239891874416231510 8943253830572298) (.w4 39337436094731782 33988105617605178 126314239029215674 64530687561633242)))) (.seq (.seq (.seq (.w4 105910932194789026 290836448638733246 53700266200731206 144468168089604486) (.w4 155876743536909170 212871595286270094 133354729630144422 197244827989022118)) (.seq (.w4 151935892024624259 71287156654285414 111819355494876834 300411841977326298) (.w4 74524458017430602 68474661552852666 128010214203105451 270428898561401459))) (.seq (.seq (.w4 30057033830828014 52575225370579166 142500810851946866 45670253654083063) (.w4 313923220697714938 93803333498898298 142498345634176726 158268284339028414)) (.seq (.w4 310260609948918430 192184584605599814 107595057573463570 294251007740939962) (.seq (.w4 247772984998695193 132927526315697038 277756366333743414 71427146630235966) (.w4 58903468714560326 58761782010381978 201331417685100182 53736004582053798))))))))
def a5 : List (Nat × Nat) := [(2276,702363576804351601759854547089802043424772),(1406,64157763571376400303132408839429279020743673230844289085898999027536194272388876628705284),(1865,1551066594723465801745920330452487158196720148545260339264),(1988,14522723508698572630584164894054545442049032711232105843719869416079425541),(264,2509114261403637985869230711749840927480872991),(288,105184663306261867960827932),(2204,40214035515108013165854795532034261088),(2090,7831913900167920326199484697348006575742489502478622977389568760913718902378813595655),(381,389121120860639575719348961917603602777508204316180704529590647308306837221638821218498379807)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107601354027107829 64391204325459447 136877878329018098 79590212972126378) (.w4 157139906326889974 40885479516214622 294250861714803698 92114689821969201)) (.seq (.w4 142504959982640946 349667020959449534 66368216332570306 251992446532519822) (.w4 68471655086624210 59744895705484162 112241581079070354 127582259182374002))) (.seq (.seq (.w4 294216545019562686 352296849311334 208652580281188354 247211735699625766) (.w4 212731257170633802 157139906369361498 74526450885529194 107597858036191566)) (.seq (.w4 270431431729447970 248191499429679354 151927512418026070 149113540081165018) (.w4 192882198837793158 320252884816467314 93808285788606686 128852744818984642)))) (.seq (.seq (.seq (.w4 54680583853908662 129693643564188802 58337778521411142 30751782460690822) (.w4 151930785204077202 71144855797833222 52574661441064914 93810012251161478)) (.seq (.w4 248191039660164746 195560712369145466 68478303764551026 157841162810888626) (.w4 247210193696531058 311839762085908154 198375513712042945 155023947811201510))) (.seq (.seq (.w4 213977458220758 57493078764229002 59324963891383858 311810346044032502) (.w4 40885818818626690 157139906320606282 74524458078113486 107597858036191566)) (.seq (.w4 311843193938576418 155023311987481497 59466418608479958 310679815998606878) (.seq (.w4 213010739425515374 132647357084275058 64391204325459447 68479458988328690) (.w4 213010112152537986 320252884885278514 94089971218714846 127158135500113706)))))) (.seq (.seq (.seq (.seq (.w4 322084182693971606 54686029763907378 213007827155879050 74529968486551142) (.w4 326867573527877030 107597858036194162 21428922479871010 133490214246744630)) (.seq (.w4 123783352056480370 193172693517664258 71286404858582378 159387295345877954) (.w4 122093183789106834 158125678575685162 132648366551401974 310260610009337998))) (.seq (.seq (.w4 157139356460582982 195280809507492174 151928685180788907 54544029559889022) (.w4 93239065049370578 97745082937580618 129697139773874522 244927582939055738)) (.seq (.w4 151930141040772826 52575225370576398 244993608304625170 244958329452568921) (.w4 54678943149789554 58621984155211094 15699692590014230 151933791681184606)))) (.seq (.seq (.seq (.w4 127165724814020918 244958428474182374 352296849310906 149120489562904042) (.w4 310260610005929678 158121791595286206 74524462467320822 67345759458232578)) (.seq (.w4 60027165254289034 59463558398282694 201331469123914686 208507384559640686) (.w4 58342815387457322 30337833499067858 272824352224773598 158262301513687606))) (.seq (.seq (.w4 42579096988490222 157841162810889558 158122620740903538 74524462467320822) (.w4 105766037210336070 157139549897561722 54501892717878130 152912777942205770)) (.seq (.w4 236228847157971322 342909735918706550 155025326366590870 209911632524937430) (.seq (.w4 158123397912270678 52574661580132746 58339591096828806 74524462338876046) (.w4 212860814299534 149117341246628326 30329569960234702 155026979883123346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98168278917783114 210200558343522374 247211576705091226 12596805341255094) (.w4 205692540333654922 97752650437429626 129549152380721226 39477688179950682)) (.seq (.w4 354779363476150 57636667963670542 251296605954705002 220330961340143466) (.w4 210197449704277458 311242735880835466 193168170820243858 51722326346634602))) (.seq (.seq (.w4 214138619050918990 128573164014997198 158122620542984266 74524462467320822) (.w4 349665161082243910 202454104722442026 247214312688261022 55952322489848178)) (.seq (.w4 38632683233811870 181769550929531966 180501315805053078 180642040407462914) (.w4 182049376637621206 183175246480741302 184583519013639070 185426999052145550)))) (.seq (.seq (.seq (.w4 186834348166812530 187960222305162074 189508304613741378 190493436968375074) (.w4 170932270400606986 38915498401273566 93243798155756902 129551840974282374)) (.seq (.w4 349803042340143110 184300472128049546 55241154300156154 302938717373664818) (.w4 316317003453110766 130823039713481106 214138619197330386 158123385042439786))) (.seq (.seq (.w4 20055536721922674 180924533307282474 186553873937667674 198657031653103402) (.w4 198515941811493106 133354776867315126 39165921808947146 155026400028984798)) (.seq (.w4 187255109046704566 167975340028269286 165019758280381062 162486406178345538) (.seq (.w4 160797496186442238 224692272948646358 128569560639674090 214422439208618198) (.w4 349665706552922510 39337186851096362 149115438675858906 41730265225795307)))))) (.seq (.seq (.seq (.seq (.w4 39165079996401274 155026400028984798 159670561329060278 208790491589974282) (.w4 57219025527052010 71427485140062 94086427722974394 107736362014544270)) (.seq (.w4 128566923378757310 294220633799991522 37227340144120198 247209360585068238) (.w4 212733838452270154 149116490807318106 73115334069163438 108721631816517274))) (.seq (.seq (.w4 271843012457598090 250875252571931683 155027164645492182 134760047201688690) (.w4 241859940310126994 126599832883371662 101264031006132358 112802993232350138)) (.seq (.w4 59181911352870570 73401212399322642 72595752552482 72417591901494678) (.seq (.w4 282392199285514650 130819418937558950 201331507789762702 37229135349880738) (.w4 132652626976245818 250415795218091026 287883263365678550 157140950135279838))))) (.seq (.seq (.seq (.w4 103690013171454350 344850164510957865 155023947623111226 57499778909281686) (.w4 15832974015136950 195560712459592166 5419533712037206 133353234974055282)) (.seq (.w4 94087836508688058 58900694073804442 59885633178896006 103693140075157358) (.w4 223289034008763921 82824997812244182 131803713836352146 278035040908020182))) (.seq (.seq (.w4 155031128852997278 98028211279174514 132649152401575998 203442243621555958) (.w4 59464460093559186 59885633178896022 223320005177186158 780084184154425)) (.seq (.w4 52565729165909826 192458577810883426 42293361437385046 72553338490651546) (.seq (.w4 128847084065328946 158264131198453402 203301510359752474 127160214235975358) (.w4 203480224090230518 0 0 0))))))))
def a6 : List (Nat × Nat) := [(1659,940910596869560737366174040155),(1385,306288361987748774548432355385920855736351),(264,329432215662385011569681146400901193416734),(2006,92570630094487232294690193362901905638038775509887746006393028638),(1893,40378822333296855095317996856102675336568868429970),(1445,648158701167813762323438742697761461627677412538507015040300643435577288371880415662039203715657786946350056454138085405)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108728327795842897 133355270788550330 98024796947288454 157139356562163770) (.w4 144474576211218766 290135062340277678 349950042032644002 212874511512446226)) (.seq (.w4 155869759944595366 54680618141419262 298827214936937814 208508930701329526) (.w4 94085560123203694 59745406809999002 201331469123914690 76180508395508082))) (.seq (.seq (.w4 277184993802915446 155024441778966230 79588971754098310 52566416401932155) (.w4 142505221875900282 4292616039236034 149115361368932358 213012684951328670)) (.seq (.w4 62983949615829362 195701445562535998 23160036695839154 210899793108340958) (.w4 196963715033800746 37372144825991290 213012684768871026 62984095665687266)))) (.seq (.seq (.seq (.w4 101551012127117374 105766037210335558 76775519030675322 212730892058166946) (.w4 134482214379918938 205694471928123794 79588971754104082 2885825241716771)) (.seq (.w4 493266458972382 55243417841244738 224694527867034302 52432383281667442) (.w4 302661979698168950 34692402949064282 132931379045924866 241861486288900498))) (.seq (.seq (.w4 134482442193545182 157841162810887814 74101279098479218 128568104578125886) (.w4 349665706552920390 202454104722442026 282398684777093022 195278021915646834)) (.seq (.w4 205831086201480266 129559640603041474 243687444540624850 155870760546146914) (.seq (.w4 128568491141961634 144471668216629462 240876242329440211 34692991604819430) (.w4 30194653163225090 132790649956663954 132929888640241974 260723685780819022)))))) (.seq (.seq (.seq (.seq (.w4 349667111066865194 65233881066051598 61153309934029934 59746162685839686) (.w4 105485979540588170 202454800510421950 149115777959403630 201331507788191694)) (.seq (.w4 310260610009339846 146298880536937506 326867573527877030 73504563333110642) (.w4 273103306018982742 84515186662804498 221318159498152406 130823967568631510))) (.seq (.seq (.w4 303085823252335330 158119240360461842 84520229913928103 18649570677164330) (.w4 257339139556052554 208790135096286358 251292796449921142 33848673820287386)) (.seq (.w4 52566377748430850 23159788976542006 158263942127093010 158122624865478426) (.seq (.w4 76779410447603850 61153309944122802 59745235016812870 105767454516774554) (.w4 273107274729988010 68189742161012434 144475662653261566 37229135440449926))))) (.seq (.seq (.seq (.w4 194996254826104890 212730857798047654 130823039682678926 157174549533107274) (.w4 63124313397075997 23158977206979819 45670262032105554 296891751264591903)) (.seq (.w4 292914449261989614 150388007271596470 285776135223449434 133075857396143542) (.w4 136727863698981490 210368501302363166 58340501542872417 104781652289195766))) (.seq (.seq (.w4 330526623794138926 132647009338595250 220750300422278154 326867573580174958) (.w4 327748913737440114 226238710439416025 195562297345773358 52573094974657902)) (.seq (.w4 247210210861319046 134481157810362286 125438238275993850 83674640963145226) (.seq (.w4 63127251386443022 116745854827959918 251824737746881254 60029342893805070) (.w4 264378560943295574 104781652347262810 333763586026311470 134618970378669598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54686515201643942 290834378336568238 108441389554796290 220750300422278854) (.w4 326867573580174958 157139893478693746 224406223914050659 37091782126273106)) (.seq (.w4 37508024569368794 104779075113526366 253402020395943462 208790087850461402) (.w4 240035515421368642 247207178802496974 33851289600724614 198230498292597810))) (.seq (.seq (.w4 157278689741833466 211746411604842394 136728275973637862 336724201300889090) (.w4 128570208994920654 144329603676964610 212588608401378550 249457217448617315)) (.seq (.w4 325456092657681026 327602163115688594 60030742981709293 272686951881837654) (.w4 18939188847512482 31042892035850490 98168278941634778 44832679111232758)))) (.seq (.seq (.seq (.w4 70813312688538 132647009206477922 133071699829918586 202035401298612598) (.w4 247215373502846894 327747221536445870 212586087225697585 249465377113345722)) (.seq (.w4 264410914891825234 291546539910431877 59745037555928650 136729667643837554) (.w4 108442282822540634 157558897540141062 52989009991800730 98174681372794086))) (.seq (.seq (.w4 18929830133304566 44271176623523074 244249913220465858 335030317649560410) (.w4 157559511910125786 133070845176915042 213292420509014146 326864743117820042)) (.seq (.w4 144329603704231534 327747221536445870 30471270631545805 269554929687266938) (.seq (.w4 8803547084688782 23159775913906482 157696830545137290 265652804798320306) (.w4 126315351198342726 54679063395634066 58898804243891118 102245787493009066)))))) (.seq (.seq (.seq (.seq (.w4 302660768429575014 133352328866240406 247209803090302638 212588522528771718) (.w4 202038639654409646 157136715117301434 107315764490183779 131663968462637658)) (.seq (.w4 253962827212950507 106752810219669670 59463420700068030 101545205312325282) (.w4 91271347226872650 132364937230616930 157278101094073686 19351415405186011))) (.seq (.seq (.w4 106757328502850762 195842101479015010 30757165039557678 54677753374639630) (.w4 33144926240572794 148980606607491698 58340321088048742 253861204034785654)) (.seq (.w4 86907587449915845 152772530117216214 86946839242149478 70582227736530013) (.seq (.w4 60026714257820790 101685942800680610 84515664317713218 30751783318655154) (.w4 47925154205862310 142355984524707174 325457106136139298 299566115732133350))))) (.seq (.seq (.seq (.w4 299849162667662366 42292923121607066 14566632871494706 157698136202477570) (.w4 23154591872126370 157566237562965806 97752298251684046 128568242034249374)) (.seq (.w4 129692904888012474 204990394588269554 327717414406786758 202035401298612598) (.w4 247215373502846894 299881198842090926 125476960715083265 134760244755237606))) (.seq (.seq (.w4 320255772148830594 40885909195785346 132651596290785906 134477953746799626) (.w4 126136110346208094 21079268134161878 204849657114862853 152773479300769031)) (.seq (.w4 142366146536473046 21604491034952126 159393059103381286 129832259445791602) (.seq (.w4 68472071688359610 157700987852623598 40610548965152666 633342358390314) (.w4 21610108643508870 20156090 0 0))))))))
def a7 : List (Nat × Nat) := [(1544,73448568785136328231013281079399497867),(1940,37388979726863284314071245663469944862),(1972,22198467944456950648170660405259953168154865346336489525592198),(1116,37388716062957614080619184007070416960),(826,40214035512633342898610425440863797387),(2055,10466032874649041917321898744848401),(1059,85737802186075506881550130534242557956),(1494,7831808281046104595440869379644531742978143914378325902975797303726004141155693076488),(1385,3170935793576820588271687307333367437270242380439648461024083551508130701173446953585677942644765),(2371,2843674443532813660697908659708554232111824960),(1813,7801474464893430148228220117122378241788529819431136852336747930050846831097013329949),(2392,1563313836678439221338955470722153545687748739767433003080),(2327,143996011828849771286711501622265141227965933003570939830678536209),(2380,42041582007684432976378013545248604299),(1878,702368727299163943461943799204552749826065),(148,33070422095037217689560410413655250072443065548834),(1735,34714276993917797612565882745829191445671164747802),(2328,168384995199077522722370067343024107058906495902547999),(762,41542878107970445126609701900979093658),(1803,1301289434348898260347408818138811936230961165577471097157985382574181363954587700243993838443787662009686219841606123530),(2130,1434584211245671082974704267702463409886567115590650560543),(31,14245962798377507913486925584088233535045735144984825558678769048802951213),(149,191585238078498204578729494391556548053494898317377662),(153,59236523568872409734193891026885978905184027036876558330995348526302344601569428347510387332871801289544993165294623214752940049)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 30332212363854437 212588608300582362 121108308948320871 204849657338340570) (.w4 8381540935443675 211121285563314 15700392542142630 58621968130052046)) (.seq (.w4 127166592266601062 20906842234359510 198230360831367826 42855916253288670) (.w4 34692235440227506 136727176463450114 134475595731510946 63124687118735282))) (.seq (.seq (.w4 107597119216225978 327717414406786758 202035401298612598 247215373502846894) (.w4 212589935707099442 90148835160330610 82263095732013174 331509733026237234)) (.seq (.w4 71853040035763762 102108438919579458 83390056473758826 129128451716221058) (.w4 127588426897760138 204852564875741886 130823039741925050 213434888820822350)))) (.seq (.seq (.seq (.w4 202038639654410158 68472071733709834 320252962173985890 151790107949600142) (.w4 313923444183600094 71427146625778818 72183405938194 212452475146013538)) (.seq (.w4 299847453210255382 327711199547951002 195279752779862350 132651248504866562) (.w4 327747221439449978 88174362264411261 85782031272840822 58900977564060482))) (.seq (.seq (.w4 289576369585456786 247207964627379310 97748441473289862 79734157969164494) (.w4 260295580529402178 157663790370981498 57219025423508834 71401719006402)) (.seq (.w4 69182489384263710 128568242034249350 133071699852461826 202035401298612598) (.seq (.w4 212591520415946670 249457200268223599 257630183867620250 134616376175953530) (.w4 207070306554151162 52151101613743278 49047862979396534 70383777285762)))))) (.seq (.seq (.seq (.seq (.w4 11751951803945338 134337310960982326 125477433165287670 104505666174257938) (.w4 81003411880087050 59181911352870570 83389502401612110 63123329843930386)) (.seq (.w4 74806319490338414 30473727311287990 98167960872620038 327533878699692418) (.w4 14567620964319770 151794209539031042 8797023196219726 132649629303378226))) (.seq (.seq (.w4 74946885230988298 157284144137834502 213293829233642730 195280809507492174) (.w4 331059771920160666 213294151228918458 45106942996030659 70813312688538)) (.seq (.w4 331089573506260314 157565842527682810 133070845176915054 213297638894278786) (.w4 75228235720757386 74524904642907950 212589935573017698 6548988987150706)))) (.seq (.seq (.seq (.w4 159387724833557214 157704518530174602 105490854602542770 83530879879810194) (.w4 59463420688531610 102530393540722690 116603438104256922 142365983377919694)) (.seq (.w4 74522782986604550 108448235730176082 247211563845225338 212588522528771718) (.w4 326864743268947374 198095803014812018 255269107191325082 289290079954216037))) (.seq (.seq (.w4 97752272467333338 194966612143052698 154882535844420550 22026428443337830) (.w4 326870605628506446 157278900215157122 33399984100283822 54260278259418474)) (.seq (.w4 31034010198415610 330531996670164994 8940934471554994 157697629208773750) (.seq (.w4 327889651189097466 226094777495133081 327852705764803426 328129726868293074) (.w4 132512409213145462 324055306407055746 59465005621781578 327713750856833378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 212589935562267506 210307006890185074 285771642788187042 71041045438494) (.w4 63129639131618390 247208948233080518 92678712548235162 76215811805087422)) (.seq (.w4 130255124800536658 82263581045493550 127160149809112634 210336988966620182) (.w4 97752272467333338 213294177065569926 144336269428723270 194963025844573614))) (.seq (.seq (.w4 11752252470920722 157278251610996738 127160148856379290 157699918478904038) (.w4 210336903213423702 133071399279202310 326868776117538026 48766558892039026)) (.seq (.w4 321234973063317026 255266723374630162 226094777495133081 289572109025346438) (.w4 255232067332940978 213432509281404370 116324333875564270 196828921879400782)))) (.seq (.seq (.seq (.w4 195277669619400958 54958351235389338 2893281107050654 31036788865040826) (.w4 151789420705555734 125337339905645758 116745068839374366 8938056905331074)) (.seq (.w4 254674499082983258 63127276990435054 83530798233363530 123359825247930058) (.w4 76638539639229958 213294391723887574 144332799341566834 328169434001511854))) (.seq (.seq (.w4 91409396244090829 30615267910031966 11758832597663890 2885593376030874) (.w4 56900382928080686 153898228105151870 134618201572053370 633501447258483)) (.seq (.w4 323914714667094450 45106762444637030 42856311390280934 15551580731408386) (.seq (.w4 150382105977622318 124068765498673518 95078165868776242 101546644301482714) (.w4 151790189541527002 133073546755512218 227399794624993115 289434713018666798)))))) (.seq (.seq (.seq (.seq (.w4 20870284597596166 302662804190593562 71427493528810 30191981684528550) (.w4 210336903215907066 64532062002286322 151789785795071450 133073546755515590)) (.seq (.w4 127588413874704758 59465005782208894 327713750856833378 195280809507492174) (.w4 40714738555492250 40890191168083430 104789018282858719 45106942996057902))) (.seq (.seq (.w4 70813312688538 154881874398615774 116745068839380286 64532684829692290) (.w4 151789785777244486 116324333875569862 328134262435161074 213153903343897710)) (.seq (.w4 326867573686736814 157139893478693746 208790946879674203 336011812189307998) (.seq (.w4 237635723684544514 84939173892394798 124068765523578506 95078032786393906) (.w4 128568452519103194 204707485144910662 144326567222253246 251574631250368410))))) (.seq (.seq (.seq (.w4 71401737102422 276341848817997222 134625356942476166 196966923287993202) (.w4 154882527213852122 111087013247913990 194995962800704418 144329711014976858)) (.seq (.w4 218641663714891674 12173807792358326 131519657464627518 100842407013715758) (.w4 123645350564142626 98168291650113214 130534696927137211 5559635505250310))) (.seq (.seq (.w4 2893281236686722 136730466482979258 214557498911953142 111120147738594994) (.w4 33854695426301834 125330562525364226 157699918478904038 154888922439951410)) (.seq (.w4 196968121473377370 133070845176911706 151791533922522814 157559511910130674) (.seq (.w4 195278021903721582 63124687178766234 64531237350745162 62280146142693702) (.w4 126315660402691182 106610986251781786 247211907524396690 3031))))))))
def a8 : List (Nat × Nat) := [(2358,42374193252680050976147168465555497056),(609,707801318124935599535531472919668779868763090778203877204074329965574774098894858),(2392,14251191038651815226539639070190013031805020790813),(2328,2509131956086717849908414401337496280389648415),(1813,1427417854162439445911013607616683720325701658),(92,34895626539543522210516443248175180893355363598367),(1615,120900883928647324251857036),(2316,517470055449657697823580615504844909566490567208035947546902694299054371169521446127768281119),(757,96273316722910513848347087968355244277710181958784911353989038111)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157139910781897685 54677753622334423 236237015274194058 328129456283125338) (.w4 251012952522327510 331261535409604114 70813504314265 31737010366260422)) (.seq (.w4 45673487560279510 157278951777046834 264245129440202486 323771404661100214) (.w4 71430788960033366 213153903343897710 151789339233818542 333592922208150786))) (.seq (.seq (.w4 108864327822413430 68330471123913974 130818478589676170 83529625830496154) (.w4 213294168543397530 18936516485421938 260301133917263366 14567637915605914)) (.seq (.w4 31737908102889474 45673418937927290 127160148849689438 157699918478904038) (.w4 273668218689231754 148977144867268258 59465443678162502 247211907517585762)))) (.seq (.seq (.seq (.w4 212588703082680538 157559511897384203 116324334060250378 324054314158853830) (.w4 195278022073715670 228629864573114266 327712037165012906 214701915901762418)) (.seq (.w4 40183169936103398 159391177980713694 134625674851851338 45670262136835654) (.w4 42855718434439582 336476978590844506 43559105440980401 227086815998054066))) (.seq (.seq (.w4 136735345625861142 212588565522224766 298437918098498827 333623028970492286) (.w4 100000773743251094 130256542018636578 333902201608278234 237219223712244730)) (.seq (.w4 63125309949021830 123359945553284570 59183805483649154 136728765718272122) (.seq (.w4 142358243791013970 157276563542181966 228629864534713714 212591520469424042) (.w4 84093542222433439 285767485158761739 254812779810718042 6269383306710626)))))) (.seq (.seq (.seq (.seq (.w4 94649012635502890 128568241957315930 97746152122025730 14567036569585870) (.w4 157278775628726274 228629864534713714 144333838617089962 261990996398413722)) (.seq (.w4 262265638868553394 76213359407599994 82546511991345330 116745068864669986) (.w4 134482442180170114 290838566107942534 59182452580747010 142358265252485242))) (.seq (.seq (.w4 58901059181807694 23157469563653046 211742100607799670 136730874567524434) (.w4 113655703124907930 213153903343896834 74944986964629422 195562022465086811)) (.seq (.w4 8093417349387630 238659656957894730 7670371401924845 208790092145303530) (.seq (.w4 198236481365025090 42856311390280934 238620413685466162 208756162917769290) (.w4 71401737100262 336015617719992654 238626422321513634 134344384584681086))))) (.seq (.seq (.seq (.w4 124064908619746362 157558519765081994 151785469259621722 204568186545186058) (.w4 148980924459715742 59465396396427522 59183805489551714 213154470422845562)) (.seq (.w4 74946885180001902 74806319489683462 33004711725471642 157415312600400306) (.w4 104647133987540674 228629864567213674 157703900010846122 70812512917402))) (.seq (.seq (.w4 40181826593816978 52575719166518626 98169094821445818 333909674897378014) (.w4 63127276923586758 59182452540903018 324052110658050170 213153903343897710)) (.seq (.w4 30473770300413870 157249227256041478 255199723127642926 336716221191494206) (.seq (.w4 236404725933475286 157699677950780665 2892589628463678 134484937384207118) (.w4 154886010531941670 212591215629897398 213153903343897710 213293902147815074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98174587177376626 335344176869483834 327285714424631729 11751951792406542) (.w4 130536960496969682 276339911693641182 133497399907651970 244816054381518862)) (.seq (.w4 61152365102961014 239750076062436826 202732620476255850 335311698156916406) (.w4 59464137997493242 247211907517585762 288764629415563570 247214428589203745))) (.seq (.seq (.w4 223712203416639106 22167170421686510 5844589349109774 214562463639601310) (.w4 23160424553451186 30194653299412698 157565851114733650 112662156967486810)) (.seq (.w4 237219275251721210 61152987812269638 115900738365099482 142360374087716274) (.w4 129837649682567474 213153903343896510 261676443647940526 318700044566990562)))) (.seq (.seq (.seq (.w4 11752549106386554 214705984357080350 333904353418745830 128707467584801554) (.w4 84093061163065382 75228153987010698 144326562813513678 204568092063107142)) (.seq (.w4 125438856846841534 157699918478904038 215262620583271306 148974735502548578) (.w4 136728744192446022 133073782932310098 201612630477702794 289538768375453610))) (.seq (.seq (.w4 240000606841539258 302657345262781922 128568242139110630 326054884162736434) (.w4 302657345262789725 42292059808006394 207103011810354271 84513426576707762)) (.seq (.w4 326300238343372814 130819547830754102 2887401418983170 8804161118340034) (.seq (.w4 144328581505811290 267444210903488410 12177832159936678 152773062942073914) (.w4 255517579590306586 98174394847663578 326023204394699798 30196259369844738)))))) (.seq (.seq (.seq (.seq (.w4 157563622026707026 204847475420764134 154881874683827898 136730874558745758) (.w4 75226474665412686 126315587422588526 124766963960581554 59182589962160454)) (.seq (.w4 247212375675831962 213294168475635334 63126722992476298 106653832778949706) (.w4 264524572717287241 57492987595164478 70375197582406 157702869301928422))) (.seq (.seq (.w4 210760816410435374 142364136500174734 212588522518020538 8938104233432935) (.w4 280847548825409382 157700902174265778 212588320654557626 315181916770441063)) (.seq (.w4 302666179992944794 208508926237155402 308287145440745255 40181826432080970) (.seq (.w4 195700341802729726 66225060794799974 58900453646864766 83531605730460090) (.w4 342770325596997950 343058234376136130 128568242034248022 116605078704817922))))) (.seq (.seq (.seq (.w4 237217080523426006 247215399226775214 155876743506106282 157139893478690822) (.w4 85079718302754327 301396883262904242 39345364604622274 75232826950706)) (.seq (.w4 128564402404138942 257345934442799523 301425462991589810 57914608182690861) (.w4 159393879482900262 224934840990638274 54676786993889282 66258145028284226))) (.seq (.seq (.w4 142357990267880493 301390033680147602 132933930182840042 64253821104494906) (.w4 59181911403597018 104789567795693886 31034010181373742 127864820828410234)) (.seq (.w4 148974743973727786 133355004420492870 157276572137491698 157530487484387546) (.seq (.w4 325319517126337590 60028711460212238 111819359813830290 151795433863718414) (.w4 148977144876443158 202879276461002446 213154470445125302 319525238))))))))
def a9 : List (Nat × Nat) := [(2331,702379361670876612604190117684531276652572),(1678,1557180104757601399124244334402401159504620847096534507548),(2353,702384678603142164591859156274810582335533),(2354,175120142963178796985311631842504180887533624939864160),(1762,1434510870352190614003008168228241898491688052018622226442),(2302,17710027363672517157071),(2370,129363512176848624833372299),(1739,82416922944466833030983143069445619784),(2120,5665078093690140923980996693225712923457454252),(2327,3150939551951648422374488116638983869537396496697332572177),(757,2609493476256911756568448254554992269603635231),(1879,3310494193088634884427877433062202553356655876098292318342),(1497,57450026860415653198612735067899279883801231805776158187484618091926844071953),(1481,7633807872794022168136580609252481435147444463240130525798407),(2469,1477503814967142916524270309436541431717338459096344576096),(2141,849309083692131827902837791243769324080522620100007704622219963637772),(470,56998266188578790277854876223791213356640710046243430773689085405912574959626),(2437,16406366475700125212915058043081308752254779516335932561859982281185350184676255075190580501958623263)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 79590032843417109 327710495263362290 212589935732265294 48766103749103986) (.w4 27805779352028706 43562915099902826 45674118971722198 127864597564033142)) (.seq (.w4 84517494004715902 343761196001463946 277192862423652362 94366545483204898) (.w4 59181962914760838 71707925773616810 343331999861901298 347556027438932946))) (.seq (.seq (.w4 155870760648248026 290840528907998638 326865245617850114 204287703703819914) (.w4 247211886149438422 211714837061375914 224830510736941734 239756295141788950)) (.seq (.w4 69597241421270314 112099215564408550 128008809729559658 130820295149685106) (.w4 63124687178635186 237215465523318002 213154470422189742 19492144303349787)))) (.seq (.seq (.seq (.w4 336715667371792986 30470634752249414 239748117511833763 104786458464945958) (.w4 130677130921840430 63125309949021830 134760549733437034 127583341528420738)) (.seq (.w4 66224776423905178 301778381299188898 151787402235549114 31737233533510694) (.w4 127864820828410234 148974743973727786 154886010432196166 58338061122246554))) (.seq (.seq (.w4 98168570835435962 284370285258019198 128568241957310082 66256577206357710) (.w4 14144476262891933 152771013914732498 153903313566240718 77619084968660674)) (.seq (.w4 327146815098129118 84945581919510086 66223450169609122 104364164301655626) (.seq (.w4 124484282065684614 62137725050227138 112099215564408518 289155106534394986) (.w4 213432393397371130 129832259420362670 79590208721981134 132510536670713482)))))) (.seq (.seq (.seq (.seq (.w4 213154470414457430 26924869929996594 49470032516941254 157415080466914178) (.w4 289852832554485206 327146815224615294 118573410617861678 153898618995411078)) (.seq (.w4 157698161791535958 112100843424254686 347561103894580330 85079718252715350) (.w4 213294177042238366 79590608166258434 204287703703819914 289046121667958682))) (.seq (.seq (.w4 49054614689880869 152780192281723670 240452303248367034 83389442498824438) (.w4 59745080356833410 315043051798595218 96477431911359086 203017819246365014)) (.seq (.w4 310151844254127742 31736748368141209 104780190945608866 23158040733097766) (.w4 48204258664979406 230739114336912422 30330322677470686 31737908083232986)))) (.seq (.seq (.seq (.w4 127864820828410234 213151038663757354 63127272749078426 129693639419956842) (.w4 15700225282318959 157423627466900250 76213359407598046 84516836889664078)) (.seq (.w4 82265101487771274 323629679395408170 342629523638651622 151786775015398098) (.w4 68057070673006974 83670779829095950 114212004525704890 59744895705483242))) (.seq (.seq (.w4 112100834816231058 157283607499050090 343052354746916886 213294177065569926) (.w4 63129639259148426 79590208721981134 237219219417408586 212593977091364526)) (.seq (.w4 343087607767702386 75232976903513 247460514266686758 71427490256322) (.seq (.w4 52430696265488666 211746412561506330 157701163920720754 325318761036714202) (.w4 126456037276853226 59744960138906910 83248777775351434 157277336859380034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63124687118735282 79590208721981134 237217080523429502 136732974895404718) (.w4 14682177321897990 52432490737763866 208502861766263970 157702787597930930)) (.seq (.w4 142360374080114826 340095655163959194 115764287274028754 126175017393784482) (.w4 134481102140018078 103515981189940994 212590210526678710 115795851109276530))) (.seq (.seq (.w4 257205883948433929 152775407688679894 342487283123294586 150384794574454866) (.w4 130256499114578306 325318700879122650 82269761487051394 113789951117829570)) (.seq (.w4 93805017171430906 59744869911824702 259031159217391242 157558519578043446) (.w4 97752478676487386 213294177042239134 133350696780370058 202594043387907314)))) (.seq (.seq (.seq (.w4 204287703704082050 144330467067632498 41734645279725466 8800016523796506) (.w4 111643546350587630 265648887757737470 115767199325260687 132508414906797806)) (.seq (.w4 104078694942838790 247211632662088606 63124322004178858 99438862135039898) (.w4 102108846778556298 244816471024797330 157277675994418362 202879276438718210))) (.seq (.seq (.w4 213154470414457430 136728744192446062 159353555072649298 5418752166665138) (.w4 492759455013899 195985750786638210 20064328638601594 134337860617961474)) (.seq (.w4 126459949880908022 83670242916632506 130819483614382402 8800055400402502) (.seq (.w4 98168506292440814 211469370951611 267471598771971166 151785469259620382) (.w4 108863623494436794 148977144770402150 247212637586917122 154881874497836970)))))) (.seq (.seq (.seq (.seq (.w4 29315014935252998 358677097619064414 157701018032472914 121812223989451486) (.w4 80582402198015722 83670779955976214 124343394230405382 284363602152721886)) (.seq (.w4 144328723234097494 212860960939923 53133266150563726 31745127947371682) (.w4 336046025895379194 259029900769167657 125893542416811682 157699351555286578))) (.seq (.seq (.w4 284364727365739854 8799625829093758 144330638981927218 74944986804064046) (.w4 132514814390372442 79594289021130374 204284533937867646 130823039841536982)) (.seq (.w4 213294177118916942 63126722992476298 332326396430459978 150382668516098518) (.seq (.w4 329827420267547002 130263134838396562 31039078039750966 233839969144472850) (.w4 130823039844157646 98025587203184562 157559524633020474 144330196432784938))))) (.seq (.seq (.seq (.w4 233872623757236122 259450841857202657 253263159798602406 57219025374740830) (.w4 70383777154226 290132000890750502 289571310128140534 148973197740678502)) (.seq (.w4 157697959996362310 240000684219368290 54676516655399450 264802216505320334) (.w4 132789185604554454 154892178045995998 120262926360058358 106471318075279494))) (.seq (.seq (.w4 93945539914566462 80996286474684810 59181911352870570 72974610426038310) (.w4 68897737454979082 247211563845225338 128568242034120618 326865808251488002)) (.seq (.w4 134766146067695674 127161133359108470 127864812210557310 212589935562264910) (.seq (.w4 253263481054531954 301398258587075882 237222401922502322 33847454135032690) (.w4 9366249997914 0 0 0))))))))
def a10 : List (Nat × Nat) := [(552,466912154704146679724027625809197707983887650087109487354422186870422413003448349),(1639,85408050778171210311602825512318623775),(2054,64181658651249835003944448903815402106173871723182606864921870353),(1392,849328010158371934410934771297710771815421685856732063282857037217802),(739,5192886186003796136614050162884750),(1794,85738370128196755114363120142619123724),(2387,407623438355341511654524112325553557560022868614593831082612389411800974589370385),(2328,306288028828849008769216655133973403926559),(1898,192331608417127450130810268588149590145274449953882176),(2180,1303811162519998246756256354624097181655046207386110618915151698914742520553648380779084032048192772124045047420971884561)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45670021779236037 257312679476924798 18937157395092822 301362113059558914) (.w4 253265075574740442 306884246023380198 71401723725402 2885825082369222)) (.seq (.w4 151790107830846738 59463820388409158 267200676737650478 148977140645567346) (.w4 74101614375667458 157278255973470266 157559498863611446 195277669727145514))) (.seq (.seq (.w4 211712522074003354 59744960112829714 128706660109715090 295516532894015302) (.w4 72412566755411997 102568610128664470 54254681896322601 79605108775290)) (.seq (.w4 56231314966551562 499446741402982 29767664561887826 198517861840126538) (.w4 257487401863806998 52571338414956354 195704687290975074 70979984400194)))) (.seq (.seq (.seq (.w4 40189351376519722 65517997405577602 267613341292236750 292249097714339538) (.w4 73257618761123850 58900462205082122 83389502401611410 148974623717926162)) (.seq (.w4 128005545410629190 79591119265534330 127161133288853294 345167707619525474) (.w4 157560022811347838 102534499557641770 146159208200472634 247211886034487042))) (.seq (.seq (.w4 23160513547835306 132508101376802898 154883210200816214 103522956219982030) (.w4 267196355911814386 148977136382316550 326865808251488002 134766146067695674)) (.seq (.w4 127161133359108470 195278021888119166 320502600572671898 217130107864598) (.seq (.w4 48069581112025410 57219025384185062 74957951927490 94938016783993186) (.w4 134344504819779790 204988212723647122 132648237528588934 204425374538208878)))))) (.seq (.seq (.seq (.seq (.w4 247216017913223290 148977140645828522 326865808251489862 157560430871119930) (.w4 112803178026440110 100143099535265198 116603438104250666 76778925195335342)) (.seq (.w4 106471318103066954 59745239303129918 72833885809477258 267192202621683738) (.w4 127160214235976058 63124755824971318 74108262771919898 157139893602029626))) (.seq (.seq (.w4 82937720264397134 211750149141499510 60450159383087238 61011597635423038) (.w4 128706239189550754 344457229758040098 330531369537445702 213150918516475810)) (.seq (.w4 63127272749078426 330559437166152730 230460409668896885 214699013736306694) (.w4 79034289615079734 212590481010526550 230494748045416370 5988135749615753)))) (.seq (.seq (.seq (.w4 132363609946259574 307167249905025666 211750063284619534 84939663522332754) (.w4 134485263782316386 290837943260748658 97462607058374662 58901729173636754)) (.seq (.w4 98025586999756822 212588608428118074 240029536609667795 81593935454339678) (.w4 75232815159409 130536509664993406 23156129542514238 134342176948158546))) (.seq (.seq (.w4 346006905644584750 97461632103287790 83670779946537178 124485398778416230) (.w4 59746506280995770 72833885809477258 103373787650918426 148977136382316218)) (.seq (.w4 157277134740590150 204708829487900226 109003446352549566 267200208517535662) (.seq (.w4 326867573686734906 97500690587129262 230180137397324065 212587968570009218) (.w4 200483968886446002 228629864525006858 109008729039902634 346885715927304250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22735424414483389 240028437260998106 198230128903128546 5848406684566466) (.w4 12178137102614978 4015715184482650 53134769375351218 260299995801785862)) (.seq (.w4 70495473042626 132788760437919990 134623841031622086 146159805248379762) (.w4 30192252334577338 144330926433308978 88878048551341806 82545047407496822))) (.seq (.seq (.w4 4156568526065130 129554976533980802 346568403752132722 124766014777396742) (.w4 136728284616001862 97471265781127290 130823039857403058 63127272749078442)) (.seq (.w4 344600539955268634 146160638402305450 212589935732270178 261990996406145394) (.w4 298012114802246870 131385414046912462 222444518966495350 113789968108030242)))) (.seq (.seq (.seq (.w4 150382045802334342 104077195908287318 130958812231177862 112100834816233262) (.w4 323777125687958102 116604168124959586 247209803106162350 213294177118916230)) (.seq (.w4 109003111294898314 267200638016490210 327711702104082490 157139893478696010) (.w4 88176011517797959 306739866522159922 213432393336818314 31991956242503598))) (.seq (.seq (.w4 18930070531539634 29344756593926462 4437339019477274 306742082804581214) (.w4 347979992058495634 317581167017922942 132648237528588934 202457111334819518)) (.seq (.w4 272826615672412054 101264031006132358 102389746266213842 59181911352871534) (.seq (.w4 72411664767191074 157284663880255378 98025922188617282 63130764494834714) (.w4 326866809107582534 148977144940532046 63161907312924570 85787228125468461)))))) (.seq (.seq (.seq (.seq (.w4 37789048747656654 85815991584622170 318143116302550525 303228081982348178) (.w4 31032704229247366 300299090641487122 257629183176417157 8797061586298026)) (.seq (.w4 329684217373462178 15560655917353302 128847088419543566 62278814784622214) (.w4 157560430779893402 133073782922482042 247212409953786366 60027994283382698))) (.seq (.seq (.w4 59604149630731942 303193813702743918 300263433556789638 327993348861665310) (.w4 134760691444950170 157700262121375834 212587869695315486 229757997964791494)) (.seq (.w4 113229818603314034 59746295825499818 283979580643411614 70727606279617) (.seq (.w4 301821755142643502 231831475901504666 48203721727476382 54219842186708006) (.w4 248620351954294246 46514463603498318 30470634752247034 248340864203458006))))) (.seq (.seq (.seq (.w4 301817511818892774 128711526361138206 136729667619461434 31737233533502974) (.w4 330249181666541818 64532684938219142 134757955484321514 157700262121375834)) (.seq (.w4 157418774260026910 195277669727145522 132652227576928154 213294168560703874) (.w4 105906787551874194 63127203886335650 208758958963890098 57217114319033694))) (.seq (.seq (.w4 54396707844195266 240069020265284906 25123641001185557 15838858167521230) (.w4 33145347329956814 144327224179753694 208823910680954326 260299858316830281)) (.seq (.w4 42292923121607082 49054339953000450 217935984389853430 148974619379573762) (.seq (.w4 144327224304930502 324369534649697750 260998954436728325 42856311350828062) (.w4 331225681023272114 33883944041120402 0 0))))))))
def a11 : List (Nat × Nat) := [(1854,1998562765769781115015109571553645157607710774029245980684),(728,310374409151131753283116444763131711938590),(2144,856081985923698625229533270473511828223417283554212619733449484763170),(2348,12856938938282071749198844196756215635130408158405478297632798),(1637,13252943807009350596611478991683790764045768752333024695147969474271641664),(579,1434544543532691625654563886284994442943777438028915638282),(1399,211459087404675595404582780031206834135207904239742688395920506890),(2179,184318708887919535590314840141242491993767643713542222394000760896),(448,37388675394146607515773517472408862784),(609,1732272841809562675678062007227615920966127811151522418121342131085329),(2133,466926628880966846524762859890578268238324993052072973352973039713604889114451982),(168,212282141204935522394382729301144043172709723819863325642122952720),(263,2119556333578347465259720583410199564914189814124917507850383319016354676619881903112514919596044),(2346,23477979543103885035428016990165742926592058327071),(1705,1544930616474410676170824531083188422672077142047353962538),(2304,16083984845252047839974992049664590768755111181960762358690987842477959959430871101724398719506690347246159085585),(240,3855450506924496298918462423245514435090912163462657956194619910764031152387550060561)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 234689659616170201 30473727259250478 157560430773604358 324332739772457987) (.w4 72277361192669490 146157812336101386 201610500176684202 326870361033349506)) (.seq (.w4 64530614658209706 59463820169905898 58759698931320470 105906787551874194) (.w4 63127203886335650 127158616514566066 157418787144666666 212589935573012018))) (.seq (.seq (.w4 323911990662238578 285910812616629394 93239979781193810 150380332159797862) (.w4 84938130233036406 340094651140999522 131662903285194438 157559730783719046)) (.seq (.w4 57357425603612366 52574662495508894 154881874400052066 148974593751852202) (.w4 59463717074045254 59885633170376342 157419689088192246 132510510836289542)))) (.seq (.seq (.seq (.w4 58901759360702358 351326034718033542 142355988813512874 2892619884332398) (.w4 130257134716388626 340094651097747674 136730509427941062 235109131981227954)) (.seq (.w4 146159208200472586 341928211400565930 144329543641402610 83534208666242694) (.w4 59322666033547198 76914830589889370 63127203886597802 127158616514566066))) (.seq (.seq (.w4 127583341529207158 195278021888381306 329927107439826842 212594037427084982) (.w4 59322666023454702 213294168560703874 105906787551874194 213434841449825954)) (.seq (.w4 332077119745729643 56930068534068758 99576469767783806 52569564562131678) (.seq (.w4 46518548159074610 132370644081414530 57782653942431758 91268658713006258) (.w4 234120872968654986 59464687743212402 229936385114965654 152771460630911653)))))) (.seq (.seq (.seq (.seq (.w4 198230171888195974 86062767332985278 128005545355185910 204990403233517946) (.w4 146156850295675390 213294168544452302 105906787551874194 59463820121147042)) (.seq (.w4 52571965415163542 157559498863612210 322503938346389034 155869334718188214) (.w4 87191535449774962 291786659729577662 249040953685508098 87187791036883330))) (.seq (.seq (.w4 97885961983826174 157418993295367026 157560430868891094 132371229221882639) (.w4 324893202699976730 91275801153572814 247212543098163338 101545183980359470)) (.seq (.w4 213434841449563802 57216938174225263 197252495544747202 152771460866315702) (.w4 128714275111246702 148973197756931538 102248463268776194 134758771527452298)))) (.seq (.seq (.seq (.w4 157418787144665178 132652227576925746 229762417404216198 113229818603314034) (.w4 59746295825499818 59322666033546910 154883210304100206 127583341528420738)) (.seq (.w4 335563199800480078 23158886893551678 136736311996122386 128005545410629770) (.w4 127583341528420738 277468418834108102 213294168560703874 105906787551874194))) (.seq (.seq (.w4 59463820121147042 155873281867974294 335563199800480050 23011973294003550) (.w4 227225264263597642 104781652399693462 327993443523954426 229758010890063930)) (.seq (.w4 213156901405923838 64530614598309806 59322666033547246 113225102585563994) (.seq (.w4 59746295825499818 213430327580231326 128005545355185910 127583341528420738) (.w4 157139893478691150 276626479698643922 97750829604218306 62278887726848882))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59322666033547198 129691414493727682 202034860342840562 102252019633034882) (.w4 213434841449039498 128715043007731610 347418897673685730 62278518368700758)) (.seq (.w4 129691405903529918 58901759360702358 244506805043791494 96194075580630386) (.w4 343477049499523486 52569409833993094 154882531543028098 150379490447762979))) (.seq (.seq (.w4 153898129362059278 152778362620159198 96197129281667890 23157971992386666) (.w4 136734911818700754 72416612720119394 343474300756232930 151786774936358090)) (.seq (.w4 154892062081885842 202034851557875570 116611443923293834 106477752048619214) (.w4 157278955894673786 75228068147695154 130823039661837878 212589935573017674)))) (.seq (.seq (.seq (.w4 114351109889525742 123359945517107134 58901759225693850 213430327580231302) (.w4 3457320997196146 72149287766406 116751506109866014 63263762580284291)) (.seq (.w4 319830755077984314 239610382352584494 130825556695388378 126314127094517898) (.w4 132649143864463366 213294168544447498 105906787551874194 204710147963946658))) (.seq (.seq (.w4 59465203275340286 329719264358893206 70727606280285 257630183980735386) (.w4 197394108444279226 234265128142050822 42856311354235802 128708485672140802)) (.seq (.w4 62842486365428070 52566420727467822 148978175681037946 30471476613023530) (.seq (.w4 62880960605257978 125477639393189053 212588084405668582 59322666083093614) (.w4 214702062141672458 72277571788678770 62843748933110498 84100744759682302)))))) (.seq (.seq (.seq (.seq (.w4 73116541924870982 201608253862905686 229757259135913670 60027994283382698) (.w4 59604149630731942 247212543164881710 211037674172910886 106477971045947314)) (.seq (.w4 195283240299726594 12288218334042010 129128138283221010 97181024812735306) (.w4 88738630781702522 82265037006899666 111116836352366554 333199828538952034))) (.seq (.seq (.w4 300266994172890606 130819599310063354 111959221144326282 58901316906453718) (.w4 204849566913463942 108442282908391106 113229818603313538 59746295825499818)) (.seq (.w4 234123059137021598 79876880610827122 8800725147124570 15554741913063730) (.w4 290700594591502126 59322666025559114 155873281730221934 157139893478690822)))) (.seq (.seq (.seq (.w4 18789032650901243 134338745175573302 157558897537000686 264375374050297594) (.w4 204706484440072442 132652227576927934 213294168560703874 105906787551874194)) (.seq (.w4 151786302517216930 144329543758188850 290700594591502126 59322666025559114) (.w4 155873281730221934 62880432336213914 88317577946669921 82270959817132150))) (.seq (.seq (.w4 157558197541602938 345591496314001806 72411643487785346 146164761560812258) (.w4 239613929995568890 101544574018854982 111958572587484970 120826112387254302)) (.seq (.w4 204564286578820746 229757259135915710 60027994283382698 59604149630731942) (.seq (.w4 247212543164881710 211037674172910886 106477971045947314 195283240299726594) (.w4 334577066667743130 157697324271601110 62875402791358602 0))))))))
def a12 : List (Nat × Nat) := [(2330,21376970561586988913229972525161732063480563974240),(404,6618020032540767638057214554515620022510642878433641401721305495508518045593956319294),(2012,21468314413920170345617702827206499752209059758176),(2468,289609248741708347994896542720682716404066378667081824),(756,42706013411879746953972467245966229568),(2133,6957748962655169458885285548894961122994687311102449729904486970885906449),(2272,10344662800239678372117314237063343),(2342,12856938938282071749198844196756215634223344822770490103398472),(2377,57448204627479174142319882880261464559419311722947970885224718155995202928657),(2367,35352925695454854224127912540600537134073910657088),(2065,2609493476256911791235908469951697547482955840),(446,104499784846046404475399899937803846417494499261101274185492307985)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 312615064844439557 318181985856980574 49047862972056261 227080304827629578) (.w4 305474096801060210 207517532054036270 8800059563249230 144330956501222242)) (.seq (.w4 775749670115226 11330778720962050 318143116302556314 99717172692588298) (.w4 204564505770396330 74806319541327550 144327224294047994 74946885168467190))) (.seq (.seq (.w4 212588037121314874 306457184437311539 3457390973622558 325456595316711746) (.w4 54079671625516210 195560763945065362 264376765592437938 204005640269267026)) (.seq (.w4 116744742447288042 134475600042462962 108442282908389514 142358256668839534) (.w4 74102747950811214 303185653264093190 29344648955363866 157704423827767298)))) (.seq (.seq (.seq (.w4 332637685972799210 107463167932566986 234680030326493566 74100574825287470) (.w4 244822922099236934 204708928261656250 326870361033349506 148977140645564750)) (.seq (.w4 104218010766346498 59322666083093798 113225102585564522 59746295825499818) (.w4 213430327580231326 212589935562263506 323911990660141426 285912307219635346))) (.seq (.seq (.w4 2886512257074810 150380332119296614 151790193848553078 82265058489469722) (.w4 277192862407269498 130819513459214546 133353316638201778 157557905411214578)) (.seq (.w4 633779635853210 247768548019477682 289850461581414778 132931370385345246) (.seq (.w4 291403242516325458 244816054381518910 213294177042239862 60026886093474118) (.w4 212453664814073510 58759698927392430 59322666069727130 249036735894821679)))))) (.seq (.seq (.seq (.seq (.w4 298016293805303006 228209911214966938 97885373505147158 82545060518365962) (.w4 247209386251585738 157697959926763142 335597694709371262 2886512494451186)) (.seq (.w4 58338212357931666 133353316586423174 146156150239202926 43562262241904943) (.w4 157418533599380250 151792311121805394 134056497215248562 130958812120812322))) (.seq (.seq (.w4 98174841457547526 133773506100399126 325319430953048878 136733631927751038) (.w4 202883515633441350 74812478591538814 212447205143677010 104222344380752858)) (.seq (.w4 326866809107582982 148977140645564750 83530175569401754 69738842184551026) (.w4 102247595674242566 58759698944691354 59885633170378074 157139919125419886)))) (.seq (.seq (.seq (.w4 87050797732694994 257480023277997211 29766874288553986 113508789443566510) (.w4 69880176758692094 272827818215410398 52572996089088694 268636634562367794)) (.seq (.w4 248055696596084033 268602128669934866 157706927818476510 157560164581841778) (.w4 258721261249171130 58624665100944754 324474941736813330 246787775093214814))) (.seq (.seq (.w4 204142306029799378 125477639345217206 346429435814290678 214698236225326894) (.w4 277467241918306258 229763959461579786 204568190840278726 157560418029999714)) (.seq (.w4 74530410976453594 105908209201778278 102249472625019278 123360263337347518) (.seq (.w4 62279755343530014 59745539950053358 59604140997019306 211037674172253862) (.w4 212590489677268738 326870360961652650 140495955682595150 195278021900048282))))))) (.seq (.seq (.seq (.seq (.seq (.w4 80293642911387983 112943649104398574 130678196114098286 236091159039740143) (.w4 212623178598389394 152490711483744973 93242608360948022 303366143908976286)) (.seq (.w4 23436818372691174 315610958072715058 144045293964558442 5846500789130602) (.w4 57632368742695594 71156906131466 38350984927183922 286199030610593710))) (.seq (.seq (.w4 19779662474186414 493206249606786 159391173698454590 128570041550313246) (.w4 62988393926987894 233980237543218634 79309567077189982 92929068266627018)) (.seq (.w4 226521641294694778 234969347978626418 153622109209559922 41871131632927626) (.w4 286194447880495618 208089114762612270 198092410897239726 38069501391210014)))) (.seq (.seq (.seq (.w4 208225978254303554 134760249135140538 234013679041318558 57070024463025541) (.w4 306316421283120714 208086722614070842 208225978254298798 289393104454881006)) (.seq (.w4 93242608491626774 243972183514746558 233980156800599546 201332521457750070) (.w4 192886773091602550 57632368736403458 212633128861706 159391173698454582))) (.seq (.seq (.w4 131666266294130462 67033370359957422 88174740216027018 172056843158229806) (.w4 169664241429582606 168116245019693898 166286683439174498 165160809300956026)) (.seq (.w4 163895116797514650 162627581752841126 161785789636744126 181485915491472402) (.seq (.w4 80437034616165942 44126766853854290 23439167726095994 243412875760832094) (.w4 84372727839000662 178529496272542170 181628263702927298 176001354040022942)))))) (.seq (.seq (.seq (.seq (.w4 192884651381691042 75367474137470318 67344879000553114 247213694130390666) (.w4 201329841324889110 160375270835818978 159812303752470602 79309592824059814)) (.seq (.w4 132231780486155886 150098852843786687 85361622478293514 254106188829891782) (.w4 199215411610060190 45395500275801474 183456193293124466 184863379194057838))) (.seq (.seq (.w4 131942368155599222 41871131563201654 156155577030615554 286334296385855430) (.w4 290838544632450734 119982168514169342 185708770314356370 201471759920207026)) (.seq (.w4 208086872845128902 189649536022811862 5846410616050970 37507272959525446) (.w4 55099892775191794 71552015205990 38350984927183922 129833689650237166)))) (.seq (.seq (.seq (.w4 233980041009111366 73116576262458306 64531009700826690 287746090776987290) (.w4 195277661171819594 69176398990480746 38069501346909854 291964783825723714)) (.seq (.w4 132649839644841758 97004459761671966 131803267253209434 62560659076355638) (.w4 136448742615616242 133772406762309114 110556377635816490 79312715192405046))) (.seq (.seq (.w4 132232845493995438 128569655013871734 193027351799993854 128426374858344234) (.w4 59464567458040806 113084395205758090 57632308582882862 212633128861706)) (.seq (.w4 159391173698454582 280282756260241514 134479426993462130 247663063799335639) (.seq (.w4 345448903398068565 99010479034402042 131944408376348942 146023332558474334) (.w4 132232927102835582 214138584858171330 329576877586322794 0))))))))
def a13 : List (Nat × Nat) := [(2260,118240050767854648465245155057234070206993924079362062),(806,593492993502094912200985101521060884971572),(1107,557134678872480012813724090432),(571,80256927458737939311020922234708705420),(1510,25914585581184308774368363350946915908083728167665011467198476),(1948,5196637179070967223009661662369164169911091339),(382,210643768452823377663081478927717453757808026153037525738764648479),(693,1575580536152940811804205571327808731120308336840720056384),(1759,703187723422814381534848622604),(2341,1210573092638082633953360613332367481595825584594831756434899025666978544706593350112880999303339905253258246358779011078)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111963026697691241 59746295874913946 134482214486740110 329573621849722614) (.w4 99015525676163013 6827969596296870 142083915625865526 8800549109434418)) (.seq (.w4 129974427229163106 52715975758652566 326866929227338026 195277661115193114) (.w4 193027351802879986 271837905524951070 353602521204254 71552015205434))) (.seq (.seq (.w4 37928759560832050 291964783825723714 247213951847044894 315571613043463958) (.w4 136446341436217138 286337522004201170 62565223683165870 320953188793650858)) (.seq (.w4 46945300579681530 148270979297908502 159391173603954246 131800989847885598) (.w4 98590014441328318 216387854941359118 242881738670544834 130819483321833945)))) (.seq (.seq (.seq (.w4 82514459765182582 319267156427736818 242706559863038882 31034001543073418) (.w4 41876509095699214 299707892685276470 208084368828074190 198091938450837166)) (.seq (.w4 493940587299398 134476428921996350 216387854964690530 144050710078756802) (.w4 38069501348746602 208225978254303554 262799182422281914 8800145459846602))) (.seq (.seq (.w4 232012855721139154 326865795466595950 144051354311923650 193027351799993774) (.w4 94084877206619946 117167496071679086 59746295874913946 352211193760910)) (.seq (.w4 159391173698454586 280282756260241514 97641389416455026 131807342985282249) (.seq (.w4 98313422842433774 156159133362889134 148270833193783634 127476998199645550) (.w4 27237039772343925 78326874187827274 117870152687224510 115340446958423690)))))) (.seq (.seq (.seq (.seq (.w4 156152231539710122 86486818069873526 98309823812013714 93241427280596646) (.w4 10911177699823038 216391909318792858 213997894465949222 144051358618818142)) (.seq (.w4 193027351802875462 124766654669591922 78464686773962474 102107678574184074) (.w4 38210243141766294 353602539159894 71156878214202 38350984927183922))) (.seq (.seq (.w4 207943687334994242 107459426911851958 111964654449919286 132231166144349850) (.w4 79307685787279346 280283477734793322 129978317244177266 69176931837222514)) (.seq (.w4 128568091699121822 105908406754019358 12041351089030818 299560905753297182) (.w4 247213951847047622 291964783825721110 31740758643414814 134760201798092362)))) (.seq (.seq (.seq (.w4 52991630969609418 46938063486917586 156298264634007494 352210994268886) (.w4 195558156995200058 112945882560267930 271843012457603058 208227460140309362)) (.seq (.w4 214138619175571118 238025256996376574 313215246948050910 208225978195316330) (.w4 105766037224885358 212728817727512326 69215204275588794 208086722391121717))) (.seq (.seq (.w4 130957180202950455 116046281940738602 79450330242682502 286190947700214171) (.w4 159391177897741998 88737822240904990 122661145796610338 86628032320572654)) (.seq (.w4 62982124211081554 130817606538693358 212871599581236910 198371914468495358) (.seq (.w4 148273298534897082 118433467714443034 113085799616810502 60028208931735202) (.w4 286475205814193094 150063987520245454 231728271122963846 127300947455710766))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132789984337921778 46799181291135906 130824229463992246 213997843010492186) (.w4 290838415723403206 159391100584793450 111959543232403230 279437510852807726)) (.seq (.w4 353602521209714 42854567375733962 129831653710693050 136454502136059439) (.w4 237503344214347426 213997894530174654 192884745867040710 88737496032843194))) (.seq (.seq (.w4 136447849024526954 129978941322628770 98590478327947926 8942927342013678) (.w4 212869486381040798 79450330252646310 83529668621303810 76776154735250034)) (.seq (.w4 352211039225506 159391177899181258 122236858883839774 86487956408963410) (.w4 105766037233017930 155875510883000070 195280809293975246 266346364827768367)))) (.seq (.seq (.seq (.w4 285067804989792810 199781320840644514 86487956408963410 59461599655169318) (.w4 279440336984409290 286476021721273786 208090351716735858 148271700781766430)) (.seq (.w4 131662899040425390 82546563465251227 130819659726651834 55662103106129514) (.w4 207243860906542070 134757805291146834 21184988645498514 198938506616576782))) (.seq (.seq (.w4 151504853257101406 286052486533683866 283660455911034542 59463528085658482) (.w4 37366475517265558 8655473766368786 208225638968140110 37402265408442366)) (.seq (.w4 242985324612622217 14011551280992198 212731257154636522 144051354322802266) (.seq (.w4 243831861535280746 6269898605264954 293234904389583286 92959720393350270) (.w4 358251187238799962 201471858731065982 283660425921632198 59322666053081970)))))) (.seq (.seq (.seq (.seq (.w4 66078078347315598 213012628984235666 67241439037161718 30894732779262189) (.w4 152462834021633698 85360139642962634 1337334727772818 131664445226156590)) (.seq (.w4 152491377250697523 150096722527848618 151503981397875138 634072746885426) (.w4 232147657615281802 298161511103929122 250449604174349810 31881729348018318))) (.seq (.seq (.w4 129971506448371366 133772410812696438 130824882116297766 131666459643809454) (.w4 65235577811044562 111677591516940066 128285907976260894 94089155151070858)) (.seq (.w4 11758020636378778 54677985283211998 14707284712161282 1768532241220606) (.seq (.w4 207949055761121858 8655473766373146 283660456022974798 97605517886163354) (.w4 155873122895730598 128321509031088126 279297658345429965 108581981101952494))))) (.seq (.seq (.seq (.w4 134478585111579886 326865241336909822 126314767220673958 33150118866388634) (.w4 53419156107757074 283660456074215434 207947183353432474 195277789986232090)) (.seq (.w4 40712234534112974 114920569899816422 11329443097284818 271557637384503622) (.w4 131942368286286138 201332521215656334 59464460138387038 144045083593082518))) (.seq (.seq (.w4 239613014134985050 15562425429600186 41870646431649390 156292260269728294) (.w4 132229216127618622 326865241336909822 111677157777020782 299988100614915722)) (.seq (.w4 40884599190920230 14707284712161282 283660456071069702 155874312661961114) (.seq (.w4 195277789931966158 130112321248595519 197531088621732562 46796995369705754) (.w4 125441386600665206 23432950 0 0))))))))
def a14 : List (Nat × Nat) := [(1725,197482744451387572023226681377513562482286739703682776882168889356),(905,54960015846449286841544541392231251721780998529543591636625294412449655441417344565633029),(693,2609493476257702884440427157170997586668617792),(491,20554641724589018322728072334614764353283894272029),(1997,17828526086154174455122046412110868076602249157229370207911966),(614,20554641724595000680344852817924288631664651337792),(289,105184663432364306996084812),(911,20554641724595000680344852817924176031776751747103),(2118,5585743754608040938393149995084873505480486730178104106959043975992331545617503469572),(178,1262775918316532328631626637438)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156433272415789201 136445104516440346 130682980882125138 16966604855642822) (.w4 54677985283211998 353473944158210 148273294285152834 142039828862668494)) (.seq (.w4 129973323425579186 156292260268934278 85502025079914978 69034583540698786) (.w4 128286676914342638 126315127772742794 118149123901164146 59745024550046822))) (.seq (.seq (.w4 58907918389675674 132648834484078238 86491843297483774 326870360937924818) (.w4 213012332721674014 133354729617952886 134765625247369942 355011918667652046)) (.seq (.w4 38600227350318698 198518368483737826 237359793557806450 156152334412094414) (.w4 148274660150676974 38774189631934462 252874856109508030 280841810727344841)))) (.seq (.seq (.seq (.w4 6548629047545638 14426020048738102 129978786527775482 208227464324523082) (.w4 129834729044906318 195278038954213406 151506322239684639 156015123242880722)) (.seq (.w4 134760021431883406 122512016114916118 97324747162323982 33145347106079138) (.w4 299981962978332166 305191058226216962 59322649068772390 283662848318443194))) (.seq (.seq (.w4 247209502201807714 201329733962507338 133353295164151718 86487904624118486) (.w4 156113092426010622 299287750460247586 46804966722437558 156008783624218474)) (.seq (.w4 7107692039578150 219088682680430 305192651665121614 252135258450107430) (.seq (.w4 208227460066123646 148273444602842798 203190017369378510 134763392981208161) (.w4 238068377265180270 134617028991583538 214138619228524206 111957941157695082)))))) (.seq (.seq (.seq (.seq (.w4 279437510852807726 114921549183946426 131801579238919614 307694698952202846) (.w4 132793218564031322 129971545193254694 156433435719178954 57640305946069066)) (.seq (.w4 124767200183779670 43137854804920106 195704005400398782 203163306995289786) (.w4 247205666732577114 132229224907744330 148273478974378318 154603109642342398))) (.seq (.seq (.w4 288828543945083290 73961602559450926 214000832288460398 108724105791608774) (.w4 142074977805571727 129982003579264674 99012377400515602 250446460123550046)) (.seq (.w4 54676791440641782 113226979442361262 79523535064582 253540399951711334) (.w4 59322678905217474 211043558346263570 207949614336778110 212729470519285530)))) (.seq (.seq (.seq (.w4 213012684951459418 97605517794023366 30473770071167030 195275904494407678) (.w4 198369492024202895 40182165867927834 286476021781037318 208084480402986638)) (.seq (.w4 144049344224892702 86487904706825934 244398827409741230 134764715741742386) (.w4 48202866914173478 129973327745064238 294918814905213262 108721507481492518))) (.seq (.seq (.w4 252141954372799470 132229224944181118 148273444602843470 154603109642342398) (.w4 156289013166836122 80547772827637390 130959739895220322 267480987707320066)) (.seq (.w4 131801579143103510 73824683297017798 192884763033798710 150063605231849906) (.seq (.w4 130958764940920946 267475623180576478 136453703152108566 110838286250610210) (.w4 237495432993776170 9220227606977698 5700235543252990 195701531354660874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 208084901475324338 286191110913983974 213997886078520350 265928064005410478) (.w4 128992997159931530 66892581396221574 142079075138341402 136446118109193950)) (.seq (.w4 131942359696349642 134760030163898710 193168737760122654 198370806244640098) (.w4 46801565125383610 23299577097787851 15841770107768458 307727172115304230))) (.seq (.seq (.w4 39196311805302598 232290606940887598 109150656085040562 156009763088699074) (.w4 12033229237460534 111960286264363190 354319829633350 105484063985174154)) (.seq (.w4 195704005400398782 132651089295250794 286476021671855870 203159334329983050) (.w4 86487904616910902 247209794286063310 132229224907744330 148273478974378318)))) (.seq (.seq (.seq (.w4 36812337700640174 2181586853007022 84798917317562578 286057168039382666) (.w4 275075452008598230 132649152379557926 217549136659939438 150101219512357073)) (.seq (.w4 260857134505460370 193584851184976006 3871404154623374 275111061430144806) (.w4 2188859216302249 288023893573437802 109994741929680362 299986412558161958))) (.seq (.seq (.w4 107174146639600678 304063345744219430 305189249974469026 133356314590908090) (.w4 129979980479795318 282814253069831974 211037674172909326 74243361075302062)) (.seq (.w4 92959819112156135 108581981150322434 353887685232757998 282816018093639746) (.seq (.w4 126313835064265030 79452752535291546 291964637729195934 107214326063112062) (.w4 86345449353190861 93241427298290082 249601957863688150 212871943210730770)))))) (.seq (.seq (.seq (.seq (.w4 54680472237971398 13970844765589802 136449021583234446 151506824861387354) (.w4 3874363415529890 134478782698688566 153615168388106647 131944395428397450)) (.seq (.w4 30753295218577646 151507980223450786 286052486533680294 133352728152181142) (.w4 79450768208758290 86381737444839722 267760903695175621 93102012609397182))) (.seq (.seq (.w4 212727632295955034 94084980471435318 58900694073804442 59885633178896006) (.w4 211037665582712662 154603882676160722 247211898993320042 133773630648392147)) (.seq (.w4 269127911153798902 142074878919771518 65095024992653582 276623559985794702) (.seq (.w4 70582695912739054 249601957863688146 127722747603914450 151506554328255714) (.w4 132226974231501266 94085190721539790 118434086231541482 120261977003330922))))) (.seq (.seq (.seq (.w4 54677010350540458 208225639049134190 40885479728681014 68611950203047610) (.w4 243977346117602726 203580833791938294 59465005675908190 214135372231673494)) (.seq (.w4 203619505586511742 271695149469468233 268745043774476626 132935944592232794) (.w4 310681405238218486 326867534790724582 107600344839687854 304063345975300094))) (.seq (.seq (.w4 59322666069723762 35959246479759214 53419190467626594 283660456074215434) (.w4 208086722577766310 133354729621885262 921748349886570 82549896468828330)) (.seq (.w4 59464138015055618 153588308749780630 131944412561080506 36807476810948354) (.seq (.w4 156292857171878822 108586954576960814 353888750384647406 74382028521672486) (.w4 243633774 0 0 0))))))))
def a15 : List (Nat × Nat) := [(691,85948386857996718342299284426669621558596949048779872616395131617232940023812),(1023,306288029619976880748119271139290468909120),(693,826982333806726773821843578894),(379,2509111538646850607085570459476125769013919802),(1858,147772480530974489935014822774694456246560402698179901795900170477087422989574876449750658995586216992905475695689739)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107600310403800329 59322666024635502 3879560206680218 132654396411675042) (.w4 146015429922066126 97356074635926795 156012271151687581 97324742966709794)) (.seq (.w4 142083627968958702 312226536690224730 132935944432199530 261570103352433430) (.w4 14708822077014282 33145347106078922 214522941735374 59463386274013518))) (.seq (.seq (.w4 146024423681630690 132648366332642950 283662848347016910 207949614336778346) (.w4 213996107843704606 195277790040496038 150062978106855014 307725518575305354)) (.seq (.w4 6547834660000014 142084289440456650 74243481263086342 130819461897193538) (.w4 79311461211770542 5701176096007242 133354824013250570 195701827849097334)))) (.seq (.seq (.seq (.w4 261600563350671794 195699559968081401 53871381998145970 93206003419126537) (.w4 205274893281070754 260154443653648082 242142845376993082 192889603534560006)) (.seq (.w4 132651437327455670 353052759492126 43417534520689866 133357512671432434) (.w4 150098852903818955 130956930876508466 130821888753738094 3733651715725078))) (.seq (.seq (.w4 270287044458357103 247774732861513078 301109052496486318 132651050811592326) (.w4 43136050972001382 195701827805320710 3731143442105502 247773035413081894)) (.seq (.w4 205274815971658474 156150844060008554 116046281982812714 132787420188712906) (.seq (.w4 309277543556255478 132226978667767734 68330471081449374 43136050972004650) (.w4 198370810539738514 159391177908228214 94085560088729374 118433944497622126)))))) (.seq (.seq (.seq (.seq (.w4 132653610530965146 286472426831027058 260161984310906574 21748015769915018) (.w4 307726540671360398 243978866478877686 192884281990646514 154602216238814578)) (.seq (.w4 128564316455633530 98626319834877646 84798311958122665 116040578223902346) (.w4 84838396777930698 281127902640283177 146018148556933482 98595344447505874))) (.seq (.seq (.w4 94086427722325258 214333955836230 43137352553660426 133357512807354042) (.w4 132229220540816242 195701445595041910 79310331558433202 195277983178237002)) (.seq (.w4 44094001631921646 95633573634707154 61752496590227162 20765881386342933) (.w4 61722779883871710 79309566985576962 93211612689014730 269024478666361510)))) (.seq (.seq (.seq (.w4 6544720680649618 292951458085279546 3739338341031306 74382028318117830) (.w4 132229220540812910 195701364081627254 336155947269687502 81139880122060358)) (.seq (.w4 59465125845994098 77913107401866 44544039987643442 55099179845746702) (.w4 353100036637602 159391173698454586 107598566717593374 336192634696699578))) (.seq (.seq (.w4 131803576493875753 306316872252590682 203718946884620634 111397834730966722) (.w4 40613024121429662 41167474157093566 351845868963358 111957833810510914)) (.seq (.w4 146016959071324786 352480486420712434 261568918098747378 247210116391569302) (.seq (.w4 132229220612645962 195277790040496066 195701445549297254 155873122807386546) (.w4 132789786876481835 209494153102174058 238064529047232430 132226978495529862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 39618056214615966 208086430329929738 41588222135178682 130960109390829387) (.w4 136454789860106186 132230414540933186 352017846706250 208084901466145994)) (.seq (.w4 261602161033024954 61471262067202833 131946083360770353 30048332111610542) (.w4 221877231204372718 23152027783864874 132226862780842430 352464371256990))) (.seq (.seq (.w4 208084901466145994 9646872504899002 29664422404752862 29633979528060921) (.w4 209630363927121546 107739316946404442 116468254037970622 9641787310543198)) (.seq (.w4 195560626593271470 43136050955225302 195701827805320710 83529668775317938) (.w4 105766037224885358 279437502262347958 247209468044447418 132795593747897611)))) (.seq (.seq (.seq (.w4 128146063833373382 134053976054376158 131942359606432014 46804958045734522) (.w4 132229220612640474 195559265017206722 134621762164430266 87616805750542062)) (.seq (.w4 156152141125455202 98732036250606466 128150221337464486 212728749001084654) (.w4 214138584858302042 213535216441290 57633481149056198 494112405258250))) (.seq (.seq (.w4 195277790025811150 208225978254432026 41451298761279230 155870838101837286) (.w4 129412065477168699 16115990799784102 56654267413237414 36803559780192598)) (.seq (.w4 307726630838666546 223143688084590930 53132312567417846 213995386291422362) (.seq (.w4 192889603461683142 5701348161426798 43136050972000722 198370814834835698) (.w4 195701827805318862 68192069978362290 195277721180244014 109144131025871946)))))) (.seq (.seq (.seq (.seq (.w4 61435824380513022 68189561582197166 120826804046204982 111960591212416314) (.w4 60026508092574022 105485983835555466 286475205814193086 195283240384794318)) (.seq (.w4 154601761032573262 134053980270661187 52988632933668922 49932974296862450) (.w4 156433031992514997 209215014557255050 266074016681498422 74382028318117830))) (.seq (.seq (.w4 195277789964209774 37788017950531658 57633167565586598 212633128861706) (.w4 195558788355392566 155873114361631154 52988632933634167 134764879040021814)) (.seq (.w4 148273547751397670 111957833775646310 107598265931604290 287748551793249978) (.seq (.w4 154604050369158942 144046449420211638 208227460017757042 214138619175571118) (.w4 136022973837512703 135884933500305478 8666121071044138 53449190940937986))))) (.seq (.seq (.seq (.w4 143904788693979121 194153273163317382 36805831819074338 48202755121546546) (.w4 6265706739831083 8663926357170186 154604544181735382 154635674009933598)) (.seq (.w4 216570575862436065 216529202193174793 31881037601119346 14003524215705254) (.w4 36805831945557374 3871558803459718 155173571516995595 35960058358863882))) (.seq (.seq (.w4 211271599718818 304072657507647490 133352818459481886 23153097307096559) (.w4 147427082457646354 352769005063832598 148130761440300814 53446691324106142)) (.seq (.w4 74944995517081418 213995386287097946 83536355966392262 59322666024634994) (.seq (.w4 272399244905359182 211037682763107266 252133007936395174 154641459405331314) (.w4 268034587569494817 352759113844588790 6609002629322 0))))))))
def a16 : List (Nat × Nat) := [(605,120901474197426188380676235),(438,176087167946904527721641718345825657095060174417557420079300591650),(1490,2942749141081828637481320637244463301226073094963673161733),(354,520013600640145220231221929695663637315615),(1023,37388675490719834075653099625577513024),(379,3688353110528453443856080178805001994984260101122344647673605249296443266840441655326592364445727),(1098,792041003224361664809866741648187315756960221212004562000014716911647),(1538,158855948060542481408555035958708113196868558768043213785749740512148863553982194157108805814240029452927275372732420)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130819423375530445 216561281236668110 14007526884582317 136308438630868778) (.w4 46801822911237894 3871558803461910 352765826970327051 283660455931355378)) (.seq (.w4 247213092784899874 59464460203265742 128464643125872278 244393734585786461) (.w4 153480607014914782 15421644865736642 19637271374266614 232431949969696554))) (.seq (.seq (.w4 130818087664946762 48202707912298190 2472712548615474 356849035099448186) (.w4 137008209068762922 216525225108639522 3871558876469014 352765606829065522)) (.seq (.w4 216528811425077998 61996824367402562 94089155151070858 299988396788090522) (.w4 304063345933098022 212860740370634 352464345309666 132651433077711426)))) (.seq (.seq (.seq (.w4 133356314525114238 313352724478987843 132227262048708394 268005971201691342) (.w4 194153273115345338 46796338102999842 71839774088230 305189249974477250)) (.seq (.w4 259978423925804750 278028538274188054 144612504501030310 128426894791345150) (.w4 129834368323494222 65240482482822182 247213092784899962 94085560216129230))) (.seq (.seq (.w4 211037674172909326 53378612815665062 260023309558022586 239608462383454958) (.w4 143351897339928286 276482697971437682 132228829720945278 65235788159457218)) (.seq (.w4 94085560091346722 60168392600389390 59322666083100486 59885633204199294) (.seq (.w4 59746296023426122 111681697639499422 133356314561545866 154639711374612058) (.w4 289290097124776685 77681067757994 155594572982199850 154604698803834906)))))) (.seq (.seq (.seq (.seq (.w4 94084971741648302 353745513174738766 283658218164260358 326864644269739154) (.w4 59604149630737982 58902047131637614 201329046804044798 13972914948739406)) (.seq (.w4 211224352850338 129836687696142670 239641726851161126 34833634585545429) (.w4 14707524947345422 135600838469298026 239611451726696426 128462104724703314))) (.seq (.seq (.w4 46806096510128545 30474078493050022 278031746575572778 57498236878790970) (.w4 3870566551716258 305198398444470278 131667657933920022 29449524552598694)) (.seq (.w4 356559300827612698 143345695300847062 6690977260441746 310686443133144626) (.seq (.w4 213992628826607170 213014845255915462 247213092784901222 152176329638221402) (.w4 23155996341905306 304918714573196938 137293781464194862 208225080493803598))))) (.seq (.seq (.seq (.w4 51554411365601438 299279783011483874 198510654904140670 53557995467509442) (.w4 129837576593806822 33144608601343422 26671267166651922 195415181821543854)) (.seq (.w4 128713330310845962 15551962890050286 240314112560667226 276482908424311210) (.w4 14708594677981822 11752763589329098 70375190233242 304072657507647734))) (.seq (.seq (.w4 128427525969743898 105915764307071274 111679051848551770 59746179865446582) (.w4 58906376315668138 59322678905865902 283662848318443194 207945598616542066)) (.seq (.w4 212729470519285530 213012684951328706 154639384946087878 135287830921288285) (.seq (.w4 74946631841555362 132793592339697262 212728749001089246 208225978292702826) (.w4 88737496018423482 318984371489936954 125612393925509306 122654832318292102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130819655228133122 94084318783152202 344318145889635846 98166947265055982) (.w4 59465203333669086 247209446563056574 198370806244639062 236797178710398394)) (.seq (.w4 129975140244461338 6967486064330830 144612122525507718 74804086040765346) (.w4 290838054929895022 14849112839095454 296044302620492706 105766037233017446))) (.seq (.seq (.w4 12040599487979270 195701531354660874 208087603009753522 155871486499299278) (.w4 32761046618150318 132226789766401797 14889343946136138 15416864810405633)) (.seq (.w4 129834492809651050 79590604071045746 279437510852806982 143595435921185650) (.w4 36803327803327122 290834473049849962 352017678275946 159391177899181258)))) (.seq (.seq (.seq (.w4 344320615590991646 59464137967340782 286475205814193086 262583964868873934) (.w4 144617357814074945 243979214408064294 129834368160047770 116470779355794246)) (.seq (.w4 296044302572914902 105766037233017446 12040599487979270 195701531354660874) (.w4 208087603009753522 195278021893496782 32766625620234238 121812073702297365))) (.seq (.seq (.w4 249461383678198618 197812572291013498 132223323727793854 39617970230464186) (.w4 195701531354660874 208087603009753522 197845794003812626 153059786118730013)) (.seq (.w4 358673511432388794 249457312213180550 197810953254932438 132228829698000974) (.seq (.w4 42854567531323466 198370806244639062 236797178710398394 127166295882012442) (.w4 133353527159750930 135882966547076599 23155699061591814 14848928169918602)))))) (.seq (.seq (.seq (.seq (.w4 208225978251812938 15559138592653418 132795215518044174 197816051315713846) (.w4 116470779281998098 118440052097223398 101544647027657838 72183379067042)) (.seq (.w4 43137348096950282 195699525749513990 159387634633217386 247209360547453514) (.w4 208227464312726602 133353166260866734 145874684039696683 145463080138379306))) (.seq (.seq (.w4 260860931155234850 70534111363206 299982065985330990 146446438473736642) (.w4 74944995457568798 253544939797284922 94085405673983674 102115851847272090)) (.seq (.w4 59746296023418542 111681697639499422 133356314561545866 352765606903125594) (.seq (.w4 214420180132368434 320111545832019906 304067490506276866 136308443185881278) (.w4 253547667108335374 247211898993315514 145885172151264139 287889220596569591))))) (.seq (.seq (.seq (.w4 59041182460353394 287916708446017390 152071475479254937 108721924078244070) (.w4 23157353502286014 3588971313700086 304072498576031746 101264671114467102)) (.seq (.w4 73115519707580222 272398407589757974 64248555454925926 353752711679641226) (.w4 283658218164260358 105906787551874194 213012628984759970 4753959943738970))) (.seq (.seq (.w4 45669403039701217 149544346756649054 194434782388097182 287880745593832470) (.w4 98026978545313502 352764551284068670 353745908304252546 283658218164260358)) (.seq (.w4 105906787551874194 213012628984759970 127864120832235098 23158752680838166) (.seq (.w4 146723270488035470 279020202379412082 2927847125356750 159108577499883229) (.w4 2885825309907154 189372050 0 0))))))))
def a17 : List (Nat × Nat) := [(1702,1806559108250407380226429236194107421515579423),(1975,34896184128961356623355764163025422333191754539039),(912,703197093815671721403430969349),(2187,47135702714072060544067339962482989298178819489804),(1098,2620643848856968121732978901376076770229878815),(2103,1440714192038943410461555216258033971383993443453990699038),(232,181848342737195309651718585673559449822363127172724437832373321758),(2274,470636048291633783214144115572427505911183723805361499188284398088394683214708752),(33,31956843004139507522868661440877237103181246541713594445347267277364686928193497570983965),(1381,181841010199650946469834432165078325159021300395924064596706697233),(1405,30625048291095985353300803356855047374493313068133661629153183720150547436105796710978221654803726353),(2045,386140061495424016260444122439378619725890958749958148),(1444,48011264393954287642918861227721628414736007855359910203749340329490117452388992558648179162656404926011170659608948731361587244420850302980)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 287887532658464401 3589289181779446 299990527041011714 253544939857322434) (.w4 67344878989676218 127864120682154166 272398407589757974 64248555454925926)) (.seq (.w4 353752711679641226 283658218164260358 105906787551874194 213012628984759970) (.w4 194468094246721114 309697226161593553 299992721764974694 194433214721106370))) (.seq (.seq (.w4 253544939974362134 113227164444462778 276488277070120618 296042305534760898) (.w4 59604149630737982 59322666053078118 58900599587018606 155872912428440574)) (.seq (.w4 154607675266768766 320152576879693822 212592490948136917 122942328873615362) (.w4 304071914289957074 146442199485714842 320111972211691834 64250711634805666)))) (.seq (.seq (.seq (.w4 86063845377640162 353745513174738766 113225119765958150 105913272952358570) (.w4 276485236233012898 326868776116363486 111679593108412354 201329046808626826)) (.seq (.w4 247211898993316174 281551309288407971 52566381761200386 146582022152855886) (.w4 143064087308734538 214419918115379950 281588267408889794 30473718530646117))) (.seq (.seq (.w4 137157682789418454 135328176889859854 213014845255916582 30477308326681458) (.w4 33148160442697174 46802672197142034 9086383668924842 101093517550223694)) (.seq (.w4 153197113397414438 131801570553696482 9085662136310730 350229883938767182) (.seq (.w4 47781805394956482 198657023099869986 72558990682299338 98032660844711614) (.w4 71040951457202 208089656089583406 65234916317796126 59463820138710906)))))) (.seq (.seq (.seq (.seq (.w4 59041182460348054 272399244905359182 211037682763107266 281554427197459558) (.w4 58900599654780466 283660455974345726 78009717787006886 147145057801144434)) (.seq (.w4 48626385248257458 56088400973201414 35677917569680918 197111487500460750) (.w4 34692686413633002 281408540009111874 30473718793838694 98032660787037654))) (.seq (.seq (.w4 145175287075508374 195419949142971806 214279369526810390 59463820138716198) (.w4 36806871343367830 134760047340232970 201332671581062946 247211898993315514)) (.seq (.w4 143492557538104755 48204258682545038 46799267247357954 98032660844716482) (.w4 143345557988642834 297590542443286498 78463204960701246 66078061166921758)))) (.seq (.seq (.seq (.w4 105913272951572114 111681637368923810 64250775984480066 132651226960430730) (.w4 297632147807870846 281406276841578589 52566381761200386 158550060188507950)) (.seq (.w4 149256519627514098 127861007012929802 296050788153233142 113226541674473286) (.w4 102107008558370310 253540399951709858 59885620269876874 211043558346262166))) (.seq (.seq (.w4 195283240384798590 213996107914483478 144051354322802266 124032607264771790) (.w4 145882376105954498 30892791499526218 356707039194716258 299141966188445890)) (.seq (.w4 351355162037912210 257902570771783814 146441490671409474 75226474665676770) (.seq (.w4 208227459956934714 213012337058977694 59465396500764010 58902274639596478) (.w4 106189551024671670 145354185332563718 135882992089891417 68760981354909498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 219666809002200866 217373695793504493 277156351805949858 150802072129836762) (.w4 68756896964614018 46803794220093858 134760047201820910 350795570718246654)) (.seq (.w4 130823267459868638 79590973315681966 22308371702682986 195701531354660874) (.w4 208087603009753522 62279209839823174 279437510852807790 247209468044447418))) (.seq (.seq (.w4 21435055453441618 200628636327546578 318985071771717258 79591501731669394) (.w4 59465078578678598 127586077564406718 152351120858057907 131801592014900018)) (.seq (.w4 151363875496336134 114352201060522814 219624787153194538 5705763300646986) (.w4 83529668675961466 279437510852807282 236516893557984954 43136050937269830)))) (.seq (.seq (.seq (.w4 208225978254431750 236794816454137626 266349693256368707 158542633939572442) (.w4 351212324385792734 97744283956746254 130816116193562690 128570226310057646)) (.seq (.w4 195701531494123734 208087603009753522 94084877206619946 59465203333662442) (.w4 286475205814193086 135284532608306894 143910694272572486 214414184265355278))) (.seq (.seq (.w4 309836451859994562 279437510852807974 247209468044447418 293544442823606851) (.w4 150802540281273457 36803817751122210 300689829464711086 62984138589275442)) (.seq (.w4 350793045277480974 207943631507367902 195561270767193774 198370806244640098) (.seq (.w4 236797178710398394 59464137953318682 286475205814193086 307837583914241742) (.w4 307909214200994622 101553013836681253 247213926052202138 141655071751579575)))))) (.seq (.seq (.seq (.seq (.w4 357687318328314674 30189104219488706 132793467722075810 214138619149225038) (.w4 64531237412083050 279437510852807790 311668005197683570 20336848661054290)) (.seq (.w4 59465203333664802 247209446563056574 633539924656370 352210945901778) (.w4 198370797654443210 286477507876951482 290840374238842574 155871164396542974))) (.seq (.seq (.w4 82930479072089518 143486256766060658 144757215145689986 134760047127233842) (.w4 359102406879547418 43136050963484294 83534049630295558 132653610530965146)) (.seq (.w4 144724028715375474 88317152909795558 65797294881048930 222015241279313626) (.w4 209632438164196962 300693072021619146 211743934379786898 221453820337654814)))) (.seq (.seq (.seq (.w4 134478563752876862 62984155684349682 143064070083385358 309838015186928466) (.w4 111960286269736798 64530687530960618 7249168216689478 5700368678978706)) (.seq (.w4 72183462953302 105767463052181522 279435599577416898 195560712345294342) (.w4 79595792250508658 128570922165932466 247209467921636350 207945598616538758))) (.seq (.seq (.w4 214418320379549466 214138589164935070 13160682955837438 52285757404021926) (.w4 242851476259278654 136308382862092114 236794859323073442 76259471466570)) (.seq (.w4 353602521203762 159391173698454586 129977416433866526 252168677605574746) (.seq (.w4 232712420149895949 150624519469469474 82824710068308082 92964419238038146) (.w4 79312985953864282 291963911909739226 86205287265536326 80317270))))))))
def a18 : List (Nat × Nat) := [(2085,85839489139789653944279045),(1098,319902813581172866422482776046884371365952),(1791,7285827278392812399060611179735590380347492157200646884280268948620403832649888817181),(51,13694722970593618951907866011666925796735272743409987619044064528582524944),(612,172712199505918650119564110265178960427285895161470550468100586943801802586443206275807046118480764739675899113381900)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105913272976870549 280285023914362530 271837905524952174 130962763611839346) (.w4 44130550740453779 79032588732797254 232713511066078850 208931186012657854)) (.seq (.w4 7248094759951754 128567730928160390 287743840379804234 118433467816416618) (.w4 59746296023420126 44544039987645582 352210976178190 159391173698454586))) (.seq (.seq (.w4 207943687245602922 75230503345131118 112943649133109022 213997886067252782) (.w4 97885687199597811 6544991283646630 314627595315515598 235526783299158122)) (.seq (.w4 304208816408432578 252132569870968658 290842800928793674 272401023014341446) (.w4 111960123048528834 78664578696858 38069501348742194 291964783825723714)))) (.seq (.seq (.seq (.w4 154608684509239070 129975827366091634 252170790729353298 320961478170185741) (.w4 135322078238286774 195283240389382138 291967146020769454 272400945727605362)) (.seq (.w4 129974521558010818 144047115184441426 112943649133109022 214139632786677294) (.w4 232015032244606914 193027351765385466 299560905753297238 49895864746874294))) (.seq (.seq (.w4 209071923426826430 320959962102829070 206962171186450350 326866783177345102) (.w4 287742190964643246 118436482974554698 78664578696858 38210243126297650)) (.seq (.w4 50033338899301990 195563881942941702 132651437450924466 207947183299043102) (.seq (.w4 199646788607381838 82799018499712274 23014575939586162 136173709920247738) (.w4 79306942674315166 137152872270465754 159389198063308578 320920968939116318)))))) (.seq (.seq (.seq (.seq (.w4 236794859411145146 150660179509022639 82830228933125046 255656135267523290) (.w4 314201147893416378 41877720310547338 158403026072569142 141234804913672606)) (.seq (.w4 76255120002694 493266261967922 38069501391209534 208225978254303554) (.w4 128009183316086458 213997954675576350 23161106270230470 344324455197249522))) (.seq (.seq (.w4 144610752213746938 132227180443537430 276485150426602058 214138619231931958) (.w4 314197720838082479 132233644363026238 135354754254409723 144612195287902101)) (.seq (.w4 141234461294661654 134760051491412630 326869132656189106 214138619153552814) (.w4 83529668656963570 272400984379951730 111960123048528834 144053115166197402)))) (.seq (.seq (.seq (.w4 299560905753298534 208230024079807926 247210116578741946 237465644195845910) (.w4 193027351748092358 299560905753297238 219909005524309430 132929871455651126)) (.seq (.w4 132795104060311002 258049432935930834 227511090179408066 74100570527436722) (.w4 213012680662781550 353602519368022 71552015205434 37928759560832050))) (.seq (.seq (.w4 207943687233806658 136312626342036559 274268324613400370 145421376842433569) (.w4 36809929474507410 274266649601314866 352901702515762257 145595498020145834)) (.seq (.w4 274236782452609062 44826314108112082 146723300660678726 127160222929850338) (.seq (.w4 38779781811605046 353327683409658 272398574830813198 77055800050262338) (.w4 111958903330114818 195557216178473286 198089829578901154 128570922165932466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112945294106627770 271843012457603058 195283240384794922 132229224907740950) (.w4 212871599582417230 154639711428876198 152356772986822157 249601957863688146)) (.seq (.w4 97893800296776978 57492503423553802 70375224706578 155313097961178418) (.w4 148130954725101882 74524458078381130 148165447607852070 308577824519030373))) (.seq (.seq (.w4 208086722473824062 305199257352048399 57493009897553922 40610381578610582) (.w4 45669317156865554 149678964156203870 310788058948767838 192600315852431210)) (.seq (.w4 57781343937036302 208081804942050914 24137253600202414 153337507238053234) (.w4 15696591742764910 9359831115825550 299982916354637830 158967707107140066)))) (.seq (.seq (.seq (.w4 3730666754740382 70583988860554838 147425463464699794 212731257225680302) (.w4 253542547500242886 66078305984778574 148130263145580178 277748850249374426)) (.seq (.w4 58759698892917362 59464687715550954 127582435368437398 107603291113459230) (.w4 310262293776502458 133356314631145542 201329373135315050 278027387413497687))) (.seq (.seq (.w4 14708822318061918 3870566560235722 239606542440136710 159113010146779470) (.w4 207945598373662874 155874505857898270 358254657647742658 65234697297005678)) (.seq (.w4 71426175918081674 211037674172910406 134760025721998898 283660455887053438) (.seq (.w4 326865091179386790 154609040992181106 299245102363906046 312233091026452926) (.w4 16255396814587490 70375190233354 299989268640761302 158686352389513698)))))) (.seq (.seq (.seq (.seq (.w4 148128223120134554 277756366333742786 94084911592834878 59463386368509934) (.w4 127160214235978790 107595620231089910 310682075314851514 247214308469970798)) (.seq (.w4 208227460017759306 129696096139940174 148165786909083718 27659063466987281) (.w4 313493526286765722 136166125008127346 127861436375050142 137293519559003894))) (.seq (.seq (.w4 308147576257061462 136307240415332246 129832607316125490 208225978252072302) (.w4 94084980302612694 277044436756506419 93241672160971058 212869443397953042)) (.seq (.w4 249883741107754918 31881368433004710 132224298677767846 142921902512312487) (.seq (.w4 150980888861282498 82969081118001977 131947504987736006 150942384629026982) (.w4 213012684886969990 150978569631109554 127165724814020813 23292533352237798))))) (.seq (.seq (.seq (.w4 320819224463606418 74524535534715926 159391092085955146 5701549881759518) (.w4 25826645521008230 83530798197702658 15696556386257522 313353141204881034)) (.seq (.w4 344319112161595194 134760047121604526 309275486246475478 94929521389275738) (.w4 195284039163251418 287740223926116426 296185332079993930 132227266278264426))) (.seq (.seq (.w4 43136050923639082 195701827887764998 83530798351716786 76775527621134962) (.w4 132653610531096226 247209918894383054 13167328332785459 39197119353790146)) (.seq (.w4 208931186026547506 130822923576872586 41591976014059426 46056496612839838) (.seq (.w4 49056581782274922 15696583152832766 344319099539619982 134340209855368754) (.w4 308147576425882198 158543763575474070 256086330 0))))))))
def a19 : List (Nat × Nat) := [(1791,212355140404939713404675655980153714221061),(1022,164569640112228006143708772531299341209820032122207247912925388816),(961,212355140404939713404675655979603824091141),(1687,25922258350212367358969181443031515141),(1016,329432215662385012476375511111873074446366),(1948,2257063597791447220929165718822034285983075141995479600491476539153053846687661909629774280296043047926841374),(1098,37388675490710766910645061022252597312),(1368,1557111262093110396222214865018584561207232011255123533838),(1052,306288029619902599509394642952540987588639),(2508,20554641724590015243663010392482521405924720459807),(1953,126241322157700379674607144207833510685798595799084460366826315837182830741840675291778808931207248918580091729166871611659230281231488053557756797241050347282330910728)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67345231411486341 59746162703534706 57632261382407818 55098900674184486) (.w4 105485979608878070 296182054981798846 41589244256919302 198378958166363834)) (.seq (.w4 326870361083289550 74524535399716270 236794786399326506 195701368285372490) (.w4 155873122895598002 79308471730472231 130959318103722714 153478880398346754))) (.seq (.seq (.w4 57073078105605526 319264360517150622 52290327226811694 234965259190604102) (.w4 155590037309165886 41167474170865458 132932774762055198 313922348678316042)) (.seq (.w4 94086427647607866 127582435266463726 299563856514715166 107595899620361882) (.w4 271843012290875066 326870360858496718 74524458090173870 195561966486360362)))) (.seq (.seq (.seq (.w4 208225634623231418 270431444383535438 320959497988149510 127861621065060774) (.w4 309275473384640246 236794786334576302 309307784314162874 221736055485435701)) (.seq (.w4 54258298249479810 135882970615061470 82832466672127767 130956939451373726) (.w4 132226862780720034 159392432043268002 52851072893556510 208225978371084090))) (.seq (.seq (.w4 277046098002028090 130956712009992498 39201766654548706 158550369195982954) (.w4 116468597728813986 209778664675675678 111960019976390790 58900462184892742)) (.seq (.w4 22308100991288986 132789108112031906 355071487052738 9641834620068066) (.seq (.w4 310258222006863006 247214179623572998 212869486453001862 236794786334578598) (.w4 195701445594783818 152172704757125554 320811811369723798 320679950463766190)))))) (.seq (.seq (.seq (.seq (.w4 57636393185907098 313922348678188738 64530318211089466 134760051491409450) (.w4 68477672280105282 280282154894429170 46373296742538798 148133432924902838)) (.seq (.w4 207945598616542066 155870803669227290 148165786909083718 145453704228180013) (.w4 132928162220148310 358254657547604018 40885909015568086 94086427672773938))) (.seq (.seq (.w4 70375281199086 58903120811724870 304072657364649626 134760025721998898) (.w4 107595620231090206 310682075314851514 291968576296263526 129696096139942770)) (.seq (.w4 131949973728495686 132224135221289658 221001698852541878 155587374347132626) (.w4 79593550296191054 62988498067820871 212870195065456534 220997786029201318)))) (.seq (.seq (.seq (.w4 155165161882066642 155590037432373314 111958903293680094 59463412121537138) (.w4 132653610530966466 286477211592624342 208084368935690226 236793098541406114)) (.seq (.w4 208230024079807930 48203957964149063 239469305486708806 73116662215281602) (.w4 46938428475246918 128004639166103554 291260714005104290 352480486402498642))) (.seq (.seq (.w4 155589363111501598 132229220612643698 195701445635672134 155626832424931762) (.w4 308151798224326705 105766037210336366 127165205129928454 291962194008543558)) (.seq (.w4 96478299288277319 290134771228805462 296186491806098318 111963782399592518) (.seq (.w4 247213926052202138 279021010764734691 82930053580787486 149819671375317106) (.w4 23161424105803398 350089074304812306 129278131224904726 216667285526748054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 31597084682553234 57078597217750694 207940903956448890 129696126216900270) (.w4 287740224017336390 48485746258018306 43136050972000722 198370810539738514)) (.seq (.w4 159391177908230730 71426244677408542 58900694086650182 59465005693602742) (.w4 247209446563056574 155594203553269214 155871164396540018 250971607104034222))) (.seq (.seq (.w4 152208519264273042 62984216011024154 146862560607016974 74527030781609314) (.w4 43136050939105606 195701827887764998 64531237423747506 105766037190805486)) (.seq (.w4 291968662122602246 155871164396540018 48526793524975022 28113170171369585) (.w4 296470178692138373 39197398526526238 4855935317249630 352200205342939910)))) (.seq (.seq (.seq (.w4 221035808261082714 41448811714383674 98025741752927998 48490823006097834) (.w4 213997843087038230 290836293992257446 16396091484476778 57633257796338298)) (.seq (.w4 494112405258250 208087603000575182 101548452400928186 66359957061568298) (.w4 111963782403918678 132653610530965146 155871289078521806 144052363746153902))) (.seq (.seq (.w4 76073209183179050 130819491914647862 250766671501624423 250726414703724853) (.w4 130823494946456678 127862819339145503 247775312600306070 314060410523943810)) (.seq (.w4 221035808347203354 62981638837838562 158684509628864526 232992168386564506) (.seq (.w4 73116812542019422 64530318184615022 58900470775352134 106188193769391770) (.w4 214333998697414 43003830350446594 79591097711789250 287746537533153906)))))) (.seq (.seq (.seq (.seq (.w4 214417598824913778 213012684963125150 236793098542585798 159391177894338634) (.w4 148130954774257770 195278021903454506 320674805263475786 127580713026659034)) (.seq (.w4 107595899620361882 280289464910417594 208086722577767982 280320246984280134) (.w4 30330322479029213 146441795608580170 344321375795350558 101544647015734858))) (.seq (.seq (.w4 355071409587866 98168278739263238 198378365510288586 133358238546206670) (.w4 159391177859342110 74525020809140810 326870360949461290 155873122951435694)) (.seq (.w4 48210048222007295 159526207472074754 132229225005647482 101230157638468774) (.seq (.w4 93663880226868734 138841829450779190 130956939565794942 268041433795730210) (.w4 301530070953821530 132229224862515446 137856589836785234 3733806326418138))))) (.seq (.seq (.seq (.w4 148162818976973990 198369655246488769 95072694019365602 139688307445796774) (.w4 3733802029879130 320780639554962454 78887882879730322 94093858128071310)) (.seq (.w4 133357066051192474 212728749001085226 201049998441256538 139544202747516502) (.w4 74102498904575598 139684244388519726 141095686609112910 97744610410664235))) (.seq (.seq (.w4 263116751253442675 111960020023977846 148134502328501914 83952795933943626) (.w4 154604424107854678 213010945425218418 326867075256358438 139684244332808250)) (.seq (.w4 115163169123930110 226949578867543762 63686885420771146 58900462197999946) (.seq (.w4 122655558014929526 201049590305721582 22134499524286038 225679999318820378) (.w4 349387482807730834 81137062667819534 198689596081899162 0))))))))
def a20 : List (Nat × Nat) := [(2508,8965444073171251684427816470929466),(2015,265665740356025022730474354959710394220717287166689285),(199,90671761026589244820512773),(1023,4564047301112154118843512507662400),(1052,129968417997668192139731086),(1098,2832500928243009041579079751175635965196107834),(821,12806832475304811117279263064689667905959533028851274140696634),(1411,270466404220153732628346802409324047298753679017440688563072044299588570065418594409200363702177908244492)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 115624142598248165 201331469165596398 199501890374932062 139545426753558134) (.w4 237746865748905726 76212994467368594 100279242293190062 277185835614407010)) (.seq (.w4 269592398092896466 271842694687693106 76775471837810178 124344124425307922) (.w4 59182431069998394 94226615399417506 121951935225596522 130823039721344934))) (.seq (.seq (.w4 213012684951459418 97748325505766950 75226448947253118 301534936258021458) (.w4 289286613836571550 44828946963175490 234690084917677154 111959977071945110)) (.seq (.w4 59464064966395626 133350194251500682 247209480696829454 213997843010492186) (.w4 214138584858302042 202316279353775654 3731839231396570 135046190753189714)))) (.seq (.seq (.seq (.w4 208225333955463250 112805617623012879 83951859626747722 354031953133636898) (.w4 74947430755798942 132232845601605690 139688045507187022 154641274731695998)) (.seq (.w4 109574457860233945 58900445011053670 198692641116064366 265228938680934693) (.w4 131804757630983998 8661418153937490 134484228627567030 132229224907740950))) (.seq (.seq (.w4 138280756511970898 137997413167075150 238060847246053070 93946076772764778) (.w4 198655266342118954 225819963722238162 59463652660415626 132230414548412246)) (.seq (.w4 201471858730669982 202316275070998434 198690407736741710 77203010039646325) (.seq (.w4 80719209563754102 76775386050398442 101262514875468106 94225545953347834) (.w4 84093542226528874 97748273900752514 218610887919826 159527418375380846)))))) (.seq (.seq (.seq (.seq (.w4 45670021759698258 133357740385174386 139545482582497050 137860940494868186) (.w4 135038743404810074 193167070305683066 45670021776087266 92965600183130178)) (.seq (.w4 263257832246283854 94085242315939138 112945276876818066 134476450653740590) (.w4 201331469058513778 201050002746840670 139544202747516502 280845963761356506))) (.seq (.seq (.w4 36809207737814862 285947655047286526 159526108460425593 138556540716787458) (.w4 263257445785734734 59183204145104922 93804402901059210 133357740576018282)) (.seq (.w4 212871599506265882 46798197920176038 138278789491134378 95072294439425822) (.w4 239016410842337154 73121159211321610 59463394958445170 293938540264623238)))) (.seq (.seq (.seq (.w4 140952488221413058 247211460968783806 97748325505765710 144049082391138174) (.w4 101935189505414574 354035982033029974 76182891951361590 353886924999166418)) (.seq (.w4 95078999092431666 126178603753347362 111677750427322502 59744869934894078) (.w4 93804411556923018 79449866376251986 199501890374930054 134618390654031442))) (.seq (.seq (.w4 350475274789654046 112943649116464534 198654845430734382 97746903950626718) (.w4 132232845601607550 202316279353774414 154641274731696002 97608837697704373)) (.seq (.w4 198686263196189718 34418345467910349 59747932254178418 118152740166502026) (.seq (.w4 208084446303426054 218470099105552158 263116231469374262 111960020023977846) (.w4 338552324073260698 257066164503908254 39478177601618950 211121275995190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 280852492081758634 137572172628295786 74944995452849918 247209364767443034) (.w4 201331469129291542 138280756522849886 226070425930895182 257628538746766454)) (.seq (.w4 58345247421964298 131664140293047138 31740510552786226 119003997402402730) (.w4 358671273761902498 58055835476887114 774419394928902 14003828929658886))) (.seq (.seq (.w4 202316227857154158 41870830984957786 15415060709179642 49715946313027406) (.w4 50174634739175138 494365821837446 43285485715783682 198378666074637506)) (.seq (.w4 159531825190606266 15419561924166030 120123142340939358 41870371356215170) (.w4 208086722476058454 214138584868787998 46799421927397322 229481615639416746)))) (.seq (.seq (.seq (.w4 240311977073548442 31599816090394054 89871209392571978 108160176692989274) (.w4 67907644220573354 225817498459506562 212871981833329522 52571626103576142)) (.seq (.w4 229439363918139302 281404884992590178 120296298180713622 198369848520017089) (.w4 120266156187786402 52574056930935234 207943940483122810 137856589843339034))) (.seq (.seq (.w4 67942145768883506 301538708181426269 208225982375592038 36804281406131886) (.w4 132789228422995823 72591659304586 9222237734770854 283099430214901110)) (.seq (.w4 138841588887257746 67909731846266186 350370098543264790 133352436092177122) (.seq (.w4 213997705642184326 200908900173813702 355014620209418074 23300363066051927) (.w4 195555704570842998 120269403170739558 52707969837502002 247209699769132778)))))) (.seq (.seq (.seq (.seq (.w4 212728748964779798 138280756511709090 132930863499906894 135038743302184258) (.w4 265327423647327974 23159956386546946 110837440140215130 36804925645462334)) (.seq (.w4 135038103380762414 98034353170880646 90005285386653290 111964714642900858) (.w4 58901754930596678 112663819129652890 247209064303889546 213997843081271066))) (.seq (.seq (.w4 214138584858302042 138280756511708754 120165464869769038 105767669498845245) (.w4 354307904742695518 212728749001084754 202316635836454490 304038972992720810)) (.seq (.w4 71569227457942 263112786792087886 58900462192233586 133358225697213738) (.seq (.w4 351776733459090998 112943649133104422 138978460978847278 96338867637387714) (.w4 276205371939294882 225824112737593062 354872692981696398 140669716038100814))))) (.seq (.seq (.seq (.w4 247209704331480406 202316674502825758 82518187805445978 130818044548556618) (.w4 91270565520903511 260867880519798638 260896325964202318 302242949659302777)) (.seq (.w4 260856936850727362 79168503009839290 159535742147955030 208227464324522694) (.w4 138280756510396078 137993221277417722 78641141225817110 5559704168374529))) (.seq (.seq (.w4 23161107422581174 3733578757117722 109849437761143830 59746875708083646) (.w4 138840480864610138 78606188769646862 138280670549445870 127159316594102094)) (.seq (.w4 74946833691381586 301498392413409094 208225982616766046 133633910204370606) (.seq (.w4 301249863108985846 71462096544598 138842400686284022 247211692780885434) (.w4 8802181261498138 137860940579799146 135038743404810074 263426448488832247))))))))
def a21 : List (Nat × Nat) := [(2031,22016377542891683246739512768805459765107800932416),(871,1563321320114874319189715352323262102886437394542127218746),(1098,37388675490710766910500935936961413178),(1630,30877389006790982637740392301841815819616367362060),(2522,1557183853144750963696789590309075347682288889931894423611),(853,745938497002218561925301768756364458410118),(558,3612585402211670211300432861652788279429419975040530839843725863121900580941261381644),(1603,13428817589279230528180206772071320960496532856844),(816,7040573317610286971641862872783246475226866623944039150060818031459131404),(2518,64182060306068137923115342117817098681121859914143128263933919236),(1853,4572779129492111899683267640823640716502945933587173049392203911291627106841863901472238996815897),(1871,116745665421741851116259034979925743516930528715571211)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19251896716959037 6123169518388233 135326484583613390 260858358466154934) (.w4 112662174106978486 36806360298884234 135041818410950446 247209364768229454)) (.seq (.w4 214417598825043734 214279326652241502 8799088890680870 137863204174106450) (.w4 353191050208775363 59746364584037490 64673112939628202 242561136402302770))) (.seq (.seq (.w4 202316025883333046 102108158659104590 110833703499799338 226668670844079982) (.w4 226697172241813326 304072567071376473 358711023748449374 291544624407842665)) (.seq (.w4 226697116299756146 304072537007925201 67631254640852994 140959291232290458) (.w4 138280756524029890 243969022406102558 8802447574892654 326873651035311954)))) (.seq (.seq (.seq (.w4 199499596808130434 112560765724463102 318284721190672681 59743985094821766) (.w4 355576981954301802 199501924735716590 84939281151102810 208225982370749206)) (.seq (.w4 154610965288390482 144049082391138638 242529432072295854 64530039262877574) (.w4 271837905524951878 199502933958528238 139686675544873750 195278021963223038))) (.seq (.seq (.w4 12040667115005002 43140277166474074 247211692755462010 138280670623503966) (.w4 137861382961430778 211887690129839546 101544067148883766 133357066051192474)) (.seq (.w4 252140927883349230 208086722577763454 137997314441287206 154610965240553674) (.seq (.w4 155873122891796354 354701101731485102 350515010729610630 59181928532741254) (.w4 225815359565924230 201473258917921206 137996987963741814 155871486705737930)))))) (.seq (.seq (.seq (.seq (.w4 195277661122143306 218362448856259351 67627590927849746 247209700032317082) (.w4 201471858729490382 202316678796875682 137993582044711654 137856491126726858)) (.seq (.w4 112776610428424026 246369269189774806 199502933932058490 320811691117553531) (.w4 355577501336541454 3730018296866538 208224621089722110 8800313013374638))) (.seq (.seq (.w4 155877602683588434 137857087995716682 291506030852378622 318277832083577858) (.w4 30194279562285494 247910573955390467 30195890272803762 256498056183484266)) (.seq (.w4 135048419775684398 132229224834992210 137993375896639014 252237685973258062) (.seq (.w4 256498309621288574 355573734632136494 354876468288759626 271838528267950870) (.w4 68048523442588806 222860928919603538 114916452141180750 98173411245228282))))) (.seq (.seq (.seq (.w4 247209605360592746 132229224907744330 202316227825307982 195277661120827266) (.w4 249634788797484879 304072537250792537 207940792280351938 91275289120315162)) (.seq (.w4 201190366504225194 304063633783556523 87047075230580738 75930552990770902) (.w4 133359234991851146 201190375152360306 94931737434199670 208225982406135658))) (.seq (.seq (.w4 123364769009926415 271837905524951666 87047075246024007 198370806570090506) (.w4 45673367281800634 238061698624199386 294080961589874514 132229220498085906)) (.seq (.w4 213997843087036750 109566099760944734 140671425370197098 357123182829836618) (.seq (.w4 133353071717452426 58902274648246382 297036715137763946 201051046414059590) (.w4 139686164243093078 119179443508285438 23296304417541985 41878965862737738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 281973646159187562 46799434809279510 137967486972530602 127864305577435390) (.w4 119136446666448458 93803333498898146 335733348272507090 213010945433470586)) (.seq (.w4 129695769720723018 83388897009930150 59183208589496222 247211533844293542) (.w4 97746392652647050 195277528152477566 130536530096918526 46661373236678262))) (.seq (.seq (.w4 33284671563697878 211121265254778 5559309036486658 159532898752331930) (.w4 3739333853642778 138560071056556478 353888651576676094 312932882917822290)) (.seq (.w4 295348513726078498 227787918035586590 83390056478611730 357123182794442622) (.w4 247209656847239818 208227464435273350 199501890321845934 74524720076887634)))) (.seq (.seq (.seq (.w4 195277661122137934 250449264953954175 71040937428498 30330709048107466) (.w4 138841825121338246 350374951927484242 138280756554828142 297030770715067862)) (.seq (.w4 34558807207282758 281972426265794046 3740425022408298 208227464169849734) (.w4 36804281335877294 23294410241386391 205128946157160754 80293823108288210))) (.seq (.seq (.w4 83671544303913206 59744895665244422 217652709799167974 200908900111158918) (.w4 98024783898021722 84094637172789074 79202437621156534 230038162871356229)) (.seq (.w4 23296282802462266 74459830230226 56656041083601794 129693815511912110) (.seq (.w4 98024783904834866 259625591295250258 138566943150641005 54687198030273958) (.w4 140809654581396826 304067245637304322 132927822865172494 58339908915762770)))))) (.seq (.seq (.seq (.seq (.w4 137994230509932454 79172295602635915 259590299538752858 247207964577177978) (.w4 129696091845103278 356562638054950358 140950375114408038 138278845133562106)) (.seq (.w4 208081499798701362 18796308062969043 30329635305226302 72515058652090218) (.w4 101544277612373790 133357066051192474 247210266643602642 200908900174993182))) (.seq (.seq (.w4 137996098831451606 141100024523073430 74529564743896958 326867573510311758) (.w4 2222574842875778 89727169005947717 350088730932742670 496672212321670)) (.seq (.w4 43278519553298294 285351311434908546 200909114930044750 46796995191049830) (.seq (.w4 356562638054949910 74529564743897002 84096621626462042 73123877718754443) (.w4 112943649123403758 247206646108331566 98029791892543050 140952900624650066))))) (.seq (.seq (.seq (.w4 200942168874098938 251012150234781925 138838457849546002 192886622815852110) (.w4 58337117034184766 74529564743896922 139551912151158698 326867573511622478)) (.seq (.w4 304028226999489966 301284978920593614 90846823997443957 265224094104360426) (.w4 54677302571769910 202316489900490754 138982283529097050 232681437223915958))) (.seq (.seq (.w4 59465203153052430 271877187493629066 342486359662596001 121387400349548554) (.w4 59749117674327374 118577306146506378 309840764057226526 138982322305699534)) (.seq (.w4 276623555688859610 132933509410265246 263815533692782318 357413655759883094) (.seq (.w4 2185723968556598 326870360946714342 201331469080532762 214138589163886174) (.w4 212906723812644810 0 0 0))))))))
def a22 : List (Nat × Nat) := [(136,14251179861048982775744142566134437788864412221451),(2548,5731588263017825097020647463459049233073807386),(2526,2843689415956653930990965801710359823275753619),(1792,110008873312221953064726651545701982346839166095032324),(979,4564047301112154163879508781367360),(1773,85740317212297626997073790504547090436),(2148,5731588263350355222283184559567990703513616395),(991,4564047301112153974718427216478266),(2533,345751311932271565840091876509833123586065),(2140,699656770428482921870956654214216908292107),(1931,42540407629095256777046310761803300976),(1512,470636048291680964355341971724981462917620710731339893460467879868951309632946204)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138280756511840161 74529564743896678 144050778727190402 39204668908343166) (.w4 249597937782301070 59182289320218302 128710341054367526 193623557611001622)) (.seq (.w4 249605398153731021 318277832093926930 14675842167936382 6552430036844550) (.w4 138560307177390974 92115492974300998 21150007158181722 87327613793141362))) (.seq (.seq (.w4 252977780951289490 242564735628152394 119276995031403638 59744878486424002) (.w4 101685934250460818 140812055523691330 213997701274207874 214279361001363034)) (.seq (.w4 98170537970832970 84935647643108190 140667405525520126 3874539578271662) (.w4 137997864202604982 127167215042893350 247211898927390922 74529564743896922)))) (.seq (.seq (.seq (.w4 144049082391138126 128711834590746030 59743117554155558 231592953908887562) (.w4 201188296395523230 135038193648867094 357407144506893222 159526061292328566)) (.seq (.w4 199499601104279326 295341500149075818 247215373556062114 74529564743896922) (.w4 144050778727190402 291825201683795795 44261959415169978 52707243844633846))) (.seq (.seq (.w4 137997176998397230 155873122906210838 138838926109377374 357407144616601506) (.w4 202316227825180874 140956139002337190 137856632668496122 221701598085060014)) (.seq (.w4 332073211314375222 96197498656720554 214138619319618638 139684231654477734) (.seq (.w4 121108308938627011 140810664072121130 54255953230499550 23014807940697790) (.w4 55099407677197962 30332809443088326 74529564743894290 57351876397862786)))))) (.seq (.seq (.seq (.seq (.w4 18936096552190578 305617509844190510 52853465965462730 159531911090086810) (.w4 357407088794600286 98168278905857954 297030770713630626 139686177126418502)) (.seq (.w4 213010584710616694 207945598616542066 338796820495275802 266918944096851778) (.w4 159391646145253038 321489906181805854 151793561251414018 338269036832165574))) (.seq (.seq (.w4 282255383235991170 108300046428086230 102249820736784026 60027994139461258) (.w4 8660219780859558 159253622800453638 81174630832738442 133772105913542005)) (.seq (.w4 83536450597624690 63553775785806958 208225978397034138 321489906181803694) (.w4 151793561251414018 201894663960989382 339396268066283114 337422928037094838)))) (.seq (.seq (.seq (.w4 8655473907009794 236654259448784714 74100583348899898 208084368935685742) (.w4 299989698198966278 83536450597621898 63545104206727794 59465443678162142)) (.seq (.w4 59041182521960122 159250822626613102 244399544794320790 31032691344344410) (.w4 278171685292417402 41871183093238878 247210211101580906 8660163888484014))) (.seq (.seq (.w4 276866089317367918 271450413772900934 265085641471626154 316873850326947822) (.w4 286755615504141854 105345426758241094 271141416448364038 211037682763107266)) (.seq (.w4 8622996406738774 159389610182122054 62706755531675422 244396624160196974) (.seq (.w4 132504347464893786 278875390022590842 136726579493145514 58337117007978174) (.w4 157565941253869954 148979786383166170 109708288907091926 108300712140539838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 271141416448363954 211037682763107266 159250822626615126 337422412792008366) (.w4 84938279349882586 127588203628138162 140393188869079286 348819679610473286)) (.seq (.w4 159248503389753778 155873268931569014 238022542699599278 111263634232121326) (.w4 338407463626145894 157276739664029106 105913234556125430 118433901536282274))) (.seq (.seq (.w4 59605425241656366 348824305459201690 159249332403904342 155870803669228402) (.w4 326865799690784906 337459272169492810 299565797764176757 35818844025070062)) (.seq (.w4 5418567247921162 208086722381814498 3735515775569582 272542237202744315) (.w4 50032376838559802 70375240311550 38070643834159114 193027347458236738)))) (.seq (.seq (.seq (.w4 132654799076955574 31034001516307291 222334030884966618 254952812830853437) (.w4 13130431397830630 247387292490736130 211042025007685809 22871643801850074)) (.seq (.w4 270296763969635986 116189192814795878 222301522434396546 317859657062093078) (.w4 315189725034119354 492583362167422 318427709277406258 247210206803726030))) (.seq (.seq (.w4 132229220612640390 192742973291827094 75230155562751338 85075925597097934) (.w4 146160054251098486 148974597896210490 93381928563680075 58903271086293862)) (.seq (.w4 153903103100782786 266071409369616050 70546996536062 38070643799293962) (.seq (.w4 237503653558158398 202032712654725574 154886010547148566 195560630797014374) (.w4 93840824348643278 238173386208650681 115054702868372898 89413113655927554)))))) (.seq (.seq (.seq (.seq (.w4 100981873146007038 152773307492010362 97742883623473330 49154890454995274) (.w4 7389261576734122 130397288043840206 303361977601557366 257905392344702234)) (.seq (.w4 49338108270674414 23855264138592990 492587662902138 42995313430560770) (.w4 43137365218231502 130821549418816090 154886152351717142 195560635092112742))) (.seq (.seq (.w4 85075925660014010 257734969255072118 25262604662146474 31177333080130318) (.w4 262132829934650010 24706616954519738 8093193752879870 18507712021857146)) (.seq (.w4 351845868962290 38070643834552334 304213223210681406 154886010562743942) (.seq (.w4 195560635092112742 155730830570360782 76078235471618503 257905392344698558) (.w4 11761199083621954 144330329623822490 136732360664487270 95072973089214414))))) (.seq (.seq (.seq (.w4 146160694206861642 89446905408159899 101262446140132210 90602522034244426) (.w4 18373138032427517 352859521614062 5699874721562638 250027743718604966)) (.seq (.w4 151788145142727306 132790517054120706 14291651883503194 14566856214913414) (.w4 304204353815511042 339820297221379890 208227464324517510 193168084856147630))) (.seq (.seq (.w4 3733887983097270 97746985367964266 309412800559779534 35827391095310990) (.w4 146158168854433930 155728326594857018 144331021234146926 213012148039787594)) (.seq (.w4 117595200810488142 284050315525822726 204708928375163970 225398387118900874) (.seq (.w4 124767548042582638 59464133700291690 213716638706501266 199361170065266550) (.w4 132226862712166194 157276739632172950 95077615993817818 6377248722670))))))))
def a23 : List (Nat × Nat) := [(1513,557134680311542233241995509824),(576,744852457457005811202930143824406951370404734723549477715118510931972),(1928,609857452720023449578017494495492276748433),(657,104913270336806230492941106020815979769931720661956405321710747744),(1967,37818652114950526678944157766616028500452104519684),(2397,37388675456048445810510288239785934852),(254,2920949267409866750567983077269509),(93,35284598879314208441484933281137483616843666880418575198638123075602139521029),(2262,309519467564867309036227502085),(1579,3345389483425494095566023480380940177459355653),(1550,2854823454005467182697940982140883328902185072),(1757,35284598879314208039725900042412759402728101497505741860196489995207236067333),(2258,12656016497195521658546730225337662184625558859859607662690309),(666,3885806560362580216761486643002665284358147205121477344206459036678970153902226415621),(2414,12756621792151256289203180555102274835649352408664637793419278),(2198,474330538948633337804148002359002411162305905223356067777929751269442703711150085),(1484,17500125327093212031416730321839742172472021415261601344702872389723816046096921794768512608486170629)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136731016193447729 74804236497258578 337422094879230042 155873268920946994) (.w4 211007056673838510 134478391972144618 82403605543423371 213575596259350682)) (.seq (.w4 208928347072566818 95071036267892430 157276739840839406 74806435511731194) (.w4 129973331866486866 155870803597138802 97746590282485898 154891903264171082))) (.seq (.seq (.w4 152737643284862382 93246804578084054 123363716685433138 59464137980841218) (.w4 247214012177913710 154884588920573574 152738935996223870 157559640538817750)) (.seq (.w4 82967440269674803 101966872349444922 83354662713757318 239475228186838674) (.w4 102811885711465078 62560341250214742 222305752890150146 352528819488358)))) (.seq (.seq (.seq (.w4 129550024150155278 133350138384949570 130823039828042586 154884588924243630) (.w4 207948987084902106 195559548479411642 84939886772293770 634488111599946)) (.seq (.w4 331789855062434114 151790043420763050 195558762394880642 205696198610620798) (.w4 83679081990792762 59464193815285166 101546760090486434 282532915296930634))) (.seq (.seq (.w4 153898125137616586 40181525735873622 253547293358493370 97746221014783494) (.w4 306324946747327794 157561968505196930 207944365795251638 91416830646584523)) (.seq (.w4 277330443046816142 69739190074805050 59463416433281650 247214012177913710) (.seq (.w4 255798839806167667 101966872333191994 91416829706342022 101263476971609802) (.w4 59181911377250926 273948040159627582 117449203088300694 236653202764008310)))))) (.seq (.seq (.seq (.seq (.w4 133351641476171506 15415099633501386 247207990418014486 144330578661412486) (.w4 133775735207299802 207944451841134650 195559548479411642 15552584567853194)) (.seq (.w4 142322102719287086 58901729363958646 356846754488584510 55100485687249202) (.w4 38069505632830078 318419935630001214 43138632284709574 207948987084902406))) (.seq (.seq (.w4 195559548479411642 313251277256724618 101689688012687689 153901075897059522) (.w4 285346483883285590 43138632284707878 207944451841131826 148976599474967994)) (.seq (.w4 277325018342268847 356846754488584510 352528821852334 97743351781851150) (.seq (.w4 284505528515662210 31879100632730962 34276341058832018 356849043686360182) (.w4 321237661796208334 213719434526392758 199361170065266554 306316421267265394))))) (.seq (.seq (.seq (.w4 127864820828276018 207947183280557598 97746470031398682 157557901171168694) (.w4 337422588695611758 326867573515948338 234439430693392714 134053976221093121)) (.seq (.w4 50041873052140426 351850174547558 318427709277275190 144327610860114250) (.w4 207948987084899962 195559548479411642 146160694206861450 59463498267919759))) (.seq (.seq (.w4 92115754977273510 140389679865336186 155727347351751386 157560430778980870) (.w4 74803501936086990 326867573525783926 213012148029034502 67628063363599619)) (.seq (.w4 281020391191284522 59186876402966849 285348352288565150 280987199721507630) (.seq (.w4 211182685297252218 9781725872196866 46804562913461646 207947183301920378) (.w4 97746470031398682 157557901171168694 337422588695611758 326867573515948338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234404246321303882 59463498267919759 150353446705505958 49047717065591350) (.w4 22448417542447034 38211381287649282 152774557436548462 361170472829207)) (.seq (.w4 70736000524798 8938056993282606 9790397402121374 318844802194018522) (.w4 155732376773135146 195701445594779786 232402509103301834 83675083498260674))) (.seq (.seq (.w4 59749147685881646 101404463798093458 84942227537077094 155870803611419850) (.w4 326865799694454678 74806701986615626 234439971842756990 302797868033573149)) (.seq (.w4 195560609363730754 11753330513453471 193027351748084826 265050956309925562) (.w4 59467750038509662 247216043569125938 235990197277625990 331228464151990449)))) (.seq (.seq (.seq (.w4 101124517534433558 82831212734129862 37788026360890910 299563813487576122) (.w4 144330578661415974 134760107332143834 157705703817548154 208086348879040030)) (.seq (.w4 84939620627452286 32266855623889226 57217625237423486 234962905404081050) (.w4 235957057330414450 283657634178076366 84936987715372186 144330578661412486))) (.seq (.seq (.w4 129834415518452442 46799117002542838 155729911514997250 157561968505198358) (.w4 348785467015370166 129833432151033498 150380808867980971 48626484032506162)) (.seq (.w4 15832982472691662 302798074179159098 155732376915484994 157561586215096326) (.seq (.w4 50315315390284822 211121315977626 49470212882236326 34278162160485974) (.w4 40186606806041850 133776851793158014 195701823657542962 82797412273035034)))))) (.seq (.seq (.seq (.seq (.w4 48631878307358378 299561111946985486 136727593333103654 144330329551997474) (.w4 129832616087325402 127864812217244166 127161133525173554 208086348879040842)) (.seq (.w4 337424096335696206 195279765664764210 69035056147761699 59181937272358946) (.w4 222301715555223882 133349936300753534 207947183391187266 213716393862565782))) (.seq (.seq (.w4 64394013152024699 133355532758746134 283664991457054386 208084368935685818) (.w4 154884588920574090 129835141405937994 36813536124309890 497170509137254)) (.seq (.w4 220466441670953326 199361170130149698 157416308887066482 134760025722261890) (.seq (.w4 97746590296905494 337424096333997130 195278073378574642 219025502831318950) (.w4 25967808240878310 352833764138114 54255970407088130 58337117285188762))))) (.seq (.seq (.seq (.w4 148976981726925186 54294294531216822 108160168172653657 72974610412930698) (.w4 292383947006708739 294781242908417802 40182208736993494 45669613750521530)) (.seq (.w4 94649974707261686 100700741940743842 207943631447336618 144330578683432622) (.w4 195559492755458778 157557901133161846 234402249161512366 201749041850190370))) (.seq (.seq (.w4 61011597526767490 132649152573933202 42863892004673030 68750265209390130) (.w4 22026097753786110 151786504591319862 130958825005715246 207949614336772738)) (.seq (.w4 155730787664598810 192322182457266314 337424100666053994 195278073378574642) (.seq (.w4 91275414591051686 117030529531021955 133355532697798978 247210211071170054) (.w4 22346111591976582 0 0 0))))))))
def a24 : List (Nat × Nat) := [(531,37388675394151141614786370837536047162),(1681,50972021882472736765438265134740299064061692264512),(306,277703645028329676492803214581987528646661),(1996,348490520512429855200300137448019122520128),(2473,184720743608583339154644644583283658566332462443211223449056886880),(1665,2810200183043687394557968596667887383998890042),(2151,212355140404939713404675651476554019741701),(1648,25922481521092098680461667324565602309),(1676,1434569992387540745548712291513822792668586951373436829830),(2474,611181362749003734555073460402294369804422),(1566,758332430790562738908998234576696157377684513767193460223905613717509),(648,2865988800025716773808139787620452435713589306),(768,564911269496347326898460880038813129474144),(672,2810200183043687389599559347518485823941509178),(158,142240197327870888452218989724522084665929805454775444007036004741004086203697622188785312165366323200005)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97746470031393401 133776954978799922 105631758212239034 72270927311734418) (.w4 220469323536075806 144330578683435890 337422881017629402 195278073378574642)) (.seq (.w4 91275414587381670 211323796447761954 120372891345819514 59182925008538990) (.w4 221595519921491678 15837032667088386 229617260295818958 18234646764657826))) (.seq (.seq (.w4 42863908917020202 774062644462642 22729780826800146 45678035922911874) (.w4 150382179009758066 130958812121598294 94652044939041286 326866809107581474)) (.seq (.w4 155873122951436054 144330578677010762 195701445595043174 195278073453159798) (.w4 15559611110234022 316880816763899694 128005030012197746 104922690523138691)))) (.seq (.seq (.seq (.w4 128005030119285526 204706268567540086 118579140232812214 59181937172089162) (.w4 287324346462309490 3730018260815538 222297751311028014 38210243126297214)) (.seq (.w4 247213135958707918 97746470015801110 85081779747493222 94758904746675766) (.w4 136736831604074190 132230260097614266 157278049589070554 136726944778853091))) (.seq (.seq (.w4 221597834885532582 222301715555223186 38210243126297214 247213135958707918) (.w4 192744274655647510 199359452063405418 204290137693329334 15555665121714862)) (.seq (.w4 213569316943897434 140393188970010146 128003342057934854 91835799476212086) (.seq (.w4 15840627646726794 316026045261611646 302800775720272958 132229216360145218) (.w4 128006713650646934 315998507019080054 247209334949880078 146160681402175382)))))) (.seq (.seq (.seq (.seq (.w4 115907644939472467 59465005586910214 118469687420723158 150378489577017293) (.w4 266345698881247798 144330840716018882 157390346980758890 55530205633775222)) (.seq (.w4 22869865515258034 236094521923928066 151791267659979938 57182476380079222) (.w4 49479335415578626 150382702908605066 92115488679203194 46943822908821454))) (.seq (.seq (.w4 41457839723971850 349532184668873218 136730084210837410 251009358525828690) (.w4 100565729498173658 130823039860673326 148974666739685142 195557723058933654)) (.seq (.w4 157278049589073338 157558403725594682 155730757790926926 195279765830439246) (.w4 312373089844895743 213575222630615974 289430598387802799 131802481058449442)))) (.seq (.seq (.seq (.w4 198379752739112130 133351194833784946 100664914208164570 101403578919750210) (.w4 221592981517175106 220469323552721106 199361170065004410 128008135286530046)) (.seq (.w4 157558403646556530 148975388294191986 326865799694454678 337424100663562570) (.w4 74808475675726130 204853273716361763 201894410489108154 79307484039419838))) (.seq (.seq (.w4 101543912563091130 101403166509697886 101684658646354250 232399030124488082) (.w4 199361298926340290 62137574724277950 101404463529002658 338441458056373650)) (.seq (.w4 217829430781092021 101967984753053057 313073341128444878 231869077394231674) (.seq (.w4 22449113517728758 496925584982542 46655853962396098 130823233088856478) (.w4 148976986022024982 193168089199872730 144336591532660150 133781310057939990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154883888795160106 150382002919902894 155728597249493346 45147508855481418) (.w4 211741404631996005 59181975779609478 84092025952871898 297872816165951534)) (.seq (.w4 140393189039868110 36806957225809242 338404607293984558 74804760465968858) (.w4 337428103516590410 213010945436487986 203865013414106542 72839469418612742))) (.seq (.seq (.w4 59181937121888586 294637026490518334 294673009722855046 102107841772981041) (.w4 157415814997283062 202881205052974134 133356009568802434 140390191087556270)) (.seq (.w4 134480642455442790 204320375476390542 239474884599023905 72271906565201886) (.w4 111819505879816358 59463815848332206 204287226986694290 45110954331803322)))) (.seq (.seq (.seq (.w4 294637928417659222 211605262832572346 146161750915487670 338407463351288854) (.w4 208084368935685850 140390401433868062 337428103484477446 91271162567657550)) (.seq (.w4 213012148037161290 212447316980573587 15557653882544906 255794557845700714) (.w4 146158302161604274 217801908528291810 132229224907742066 127582817562726734))) (.seq (.seq (.w4 102389621652785522 103092763672774290 112241250132888874 157281094736479914) (.w4 155736006017747598 269972795702056870 221597413969431534 211605262834670706)) (.seq (.w4 83671544421750710 59181937172090322 85082763209804618 127581434759680374) (.seq (.w4 192883010651098862 247210124998681974 140390397320171142 154923290921996294) (.w4 56650878745648973 31737581480648490 132229220555105054 52566381883756682)))))) (.seq (.seq (.seq (.seq (.w4 111433718959772030 128852336863805477 234860547865255386 3598604999266521) (.w4 299568314603608594 276907534665322286 129833324717743742 257479258570165342)) (.seq (.w4 127161133288857406 30476012168611930 148979786155364734 63546324023707974) (.w4 102960117863745566 105913234296866450 282255473255581346 247209433611833778))) (.seq (.seq (.w4 98172212009209750 111542605005396590 36812652487577818 146160054547316846) (.w4 133774974922852434 109708288958210382 348819679610472206 59604149630737946)) (.seq (.w4 208225978335041390 3909749761969838 134654700211604977 111396713536363993) (.seq (.w4 213853205769555698 111257024162368426 317294456354579246 102952704947330878) (.w4 273667166513204370 59181937289536910 123360263331448490 69737656813685766))))) (.seq (.seq (.seq (.w4 59041195387980846 9079382677325478 282259678169604054 247210262582862158) (.w4 140390190980470558 133775791020249094 293509189737678783 72123249262598)) (.seq (.w4 31737581622724170 41906191510214422 302093983228432661 278875922472437758) (.w4 269731670785327766 102952704729096574 59181937194371578 128847084095342250))) (.seq (.seq (.w4 59463416393696926 348824305459206706 148974666776125270 192886609873276822) (.w4 98025956481766838 157697783817769018 192920316777532958 287599267309881385)) (.seq (.w4 202175567512144914 153897408058394535 152773475161934338 353525254268126) (.seq (.w4 299561112052761658 208086722583667610 157557222566203722 39345454741096039) (.w4 11751947497439242 57640958673224858 348260801246594982 179670702))))))))
def a25 : List (Nat × Nat) := [(158,470627453767750517763716727562957573545846413982101335155310790766156003525509125),(672,916737339632734145415489122827685464438584105986881175926808911118344),(2219,1569455792011501559627938147528180746131957887307084595296),(1455,191585055279246252590575956775849984017654278454820928),(1100,4564047289324905872546908248473658),(1668,6526920406637517684834763066805665960539022279723647171039207182549884804712192065540),(956,1262776220732508729418905559215),(495,103678087145025713426680991839094396262918012743648280731961483268),(297,2832406997680571912674023360829732280619737093),(489,2509131956419876843770936484126626787768713246),(409,12368778784338582357725229100335335395096065714896807863328904206533222405),(1370,43497400681853952721638824379150667080790591905761071034702892000968994099161952559137775362324649528358591980733204814230691845)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 195701445553886569 52569354025109594 46796492767038178 69739538029678978) (.w4 155871172986737022 195279765671060554 320678298148046939 136731102099997718)) (.seq (.w4 84515453848457394 157416308872121994 207943519667032450 157560022841497370) (.seq (.w4 155730757541629658 326868776117540774 265085641479981147 271134166688932638) (.w4 273667187974151666 126313701888304526 111960020014534066 286754447202649758)))) (.seq (.seq (.w4 247214012177913710 219488567810493487 83952263372148686 252134326528704950) (.seq (.w4 202032712808604570 202208991005316722 92114367917527417 15411916896141322) (.w4 252140352268207578 157560022896417830 305619007675667894 12033057402192990))) (.seq (.w4 41596885012513102 87473011388123706 207950262740388650 195559548424361754) (.seq (.w4 109706781365048762 140389662646405202 69739885843779246 213010593259786546) (.w4 348159337062404430 157698136009671845 144330754956135142 155730757541630334))))) (.seq (.seq (.seq (.w4 326868776117540774 132366822679029415 235956069401954038 316913183839035350) (.seq (.w4 49051711323181433 193168093338605694 299528574455189146 352996930822294) (.w4 195555528220409858 100559604874511071 155729022634232622 22589670415041251))) (.seq (.w4 151795167540355222 25826121656633686 69737721464293434 132229220612645962) (.seq (.w4 157556548219244878 154888106549907462 117308263591217087 133351873386187082) (.w4 132226862718060134 117344693470695130 353044448877245 41447548961619970)))) (.seq (.seq (.w4 195558788349756534 151751462809703866 41456976512878934 46796492767038178) (.seq (.w4 127160222853697914 155732381167980278 134796137822621834 317437444644081841) (.w4 64671279123865342 101684641426115718 152773475018672962 55103530921297538))) (.seq (.w4 492592208348518 15411921093988302 46655845385965786 320678061930516174) (.seq (.w4 208086722577767462 211464520976896382 211323860798870966 84937361436776318) (.w4 144328422612993226 213010941311521102 305619007668983214 12033057402192990)))))) (.seq (.seq (.seq (.seq (.w4 41596885012513102 195736634264325818 98169210693026981 195703215020770606) (.seq (.w4 148975383950599242 195278073453154310 84972386899138470 100700741753835161) (.w4 203865013328646474 72839469279545350 59181937121888586 100560030048521022))) (.seq (.w4 98027944991202162 12282441601716282 285776427280827582 130958799298962330) (.seq (.w4 84939534614989634 213714735847116534 213575596259350394 207949614171493922) (.w4 30474418755409690 213012148027330942 40190801856139570 31738079816260762)))) (.seq (.seq (.w4 280841935066826198 339354874055300894 19212271477656294 146159229913596346) (.seq (.w4 63543253164560030 59041182516448478 136726579593289518 348819679616639650) (.w4 271140454459056462 282250851870903234 113226996847545910 58901759226218154))) (.seq (.w4 159393956754818694 159248752427079454 348547029674466162 58761863586973754) (.seq (.w4 348819679616639650 247210258200076118 140390401433868062 326865413157228190) (.w4 155728159167942198 294326793573701542 339537958891226838 136731102180477862))))) (.seq (.seq (.seq (.w4 195699607467793406 132229220612643698 85080216330506378 74099079283052086) (.seq (.w4 30473701666918458 157278049814251890 311945431211116478 195277669726228862) (.w4 339569131899262886 204704508726943501 279159544869361334 151789347691242150))) (.seq (.w4 320678061775720238 247211370684288774 144330840725067542 146158143051699995) (.seq (.w4 211323792152925978 211182685297252222 128010265478243762 30471794531699058) (.w4 155873114472124798 213012148027330890 81143306562277682 111960956338379886)))) (.seq (.seq (.w4 208225978397034138 278558091695820462 111959706472488622 353892985110996358) (.seq (.w4 129973357693573646 134479074751224690 286759073090309674 105343949269700502) (.w4 159395850694233522 146160741535651614 133076191315594970 255800098344730626))) (.seq (.w4 151793737052389910 247208471467985594 9086319117406538 83530798296539470) (.seq (.w4 132233515441653982 211037691353304210 140390504583860658 151785456622669719) (.w4 131803606339882694 278599060364660414 241147070 0)))))))
def a26 : List (Nat × Nat) := [(779,105324947685055879162706671368009355556794326172169053581597524064),(2251,105324345083289282041353339047174789574825673981314825175134421088),(934,3434592464219738307351309132156201932339765253),(183,765094096997529456493340106757),(833,3855450508736425830354426012386465742512908712866605683293064696595854222288069550085),(294,25922522093344990848635402856215846917),(1390,25922481501284150914741461290504658949),(714,2746462505580174513806910007507059410418746632767147565061),(720,570681317714695302921871641149069287883204562638470211123818118309308509414735877),(1477,5111724354799093616008602210336832),(950,852700883225444474366709000538486246628017282060419201012330448617476),(997,862822381757527210486224251348730197293760697122448374319482648248324),(1839,2202011788960534440618789544777157578522475848359702315150499496281749138411418176841879194676336833375354891)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 41).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 32 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501c85090a0207a40447468dc51aba316458d0a8d150e2a0453c8a7814e229ac52209ed123423e845588991126211841a07f20e3c1c60389870e0d9816402bc053e0a7a14f029d05390a7014dc22583cf06d404cc06b8061 else 0x28b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d1419) else (if page < 3 then 0x2930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d1459 else 0x29b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d1499)) else (if page < 6 then (if page < 5 then 0x2a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d9 else 0x2ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d1519) else (if page < 7 then 0x2b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad1559 else 0x2bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd1599))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d9 else 0x2cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d1619) else (if page < 11 then 0x2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d1659 else 0x2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a)) else (if page < 14 then (if page < 13 then 0x2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da else 0x2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a) else (if page < 15 then 0x2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a else 0x2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da else 0x30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a) else (if page < 19 then 0x31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a else 0x31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a)) else (if page < 22 then (if page < 21 then 0x32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da else 0x32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a) else (if page < 23 then 0x33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a else 0x33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da else 0x34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a) else (if page < 27 then 0x35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a else 0x35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a)) else (if page < 30 then (if page < 29 then 0x36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada else 0x36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a) else (if page < 31 then 0x37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a else 0x37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a))))) else (if page < 48 then (if page < 40 then (if page < 36 then (if page < 34 then (if page < 33 then 0x38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda else 0x38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a) else (if page < 35 then 0x39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a else 0x39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a)) else (if page < 38 then (if page < 37 then 0x3a38746ce8d1d193a30745ce8b1d153a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39ba7370e6d9cda else 0x3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f) else (if page < 39 then 0x3b42767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f else 0x3bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da2))) else (if page < 44 then (if page < 42 then (if page < 41 then 0x3c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0a9e143c267848f089e103c1e7838f069e0c3c167828f041e073c0c7814f021e033c047804eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de2 else 0x3cd279a0f339e663cca7990f319e613cc0797cf2f1e5d3cb8796cf2d1e593cae7958f2a9e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e26) else (if page < 43 then 0x3d5c7ab4f561eab3d547a9cf531ea53d487a8cf509ea03d3e7a78f4e9e9c3d367a68f4c9e973d2c7a54f4a1e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a else 0x3dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6c7ad4f5a1eb33d647ac4f581eaf)) else (if page < 46 then (if page < 45 then 0x3e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef0 else 0x3ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f30) else (if page < 47 then 0x3f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f70 else 0x3fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd89fb0)))) else (if page < 56 then (if page < 52 then (if page < 50 then (if page < 49 then 0x407080dd01b2035406880cd0192030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01b4034806100ba016402a8051009a01240228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff1ffd3ff87fecffd1ff93ff07fdcffb1ff5 else 0x40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a5034206740cc818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039) else (if page < 51 then 0x417e82f905e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c8255049a09241228241047a08e411a823104520894110821d04320854108820d0412081410081fd03ea07c else 0x420083fd07f20fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0)) else (if page < 54 then (if page < 53 then 0x4282850109f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101 else 0x430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a142) else (if page < 55 then 0x438887090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183 else 0x44128821103a2064408880d101220043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843cc87950f1a1e243c287810efa1de43ba876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c5))) else (if page < 60 then (if page < 58 then (if page < 57 then 0x44a68949128224f449c8935125a24a4492892112322454488890d1212241448088f911ea23c447488e511c2236446888cd1192231446088b9116a22c445688a9114a228444e8899112a2244446888910fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a else 0x45308a5d14b229545288a4d148a290451e8a39146a28c45168a29144a288450e8a19142a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26944d0899d133226544c8898d131226044be897912ea25c44b6896912ca25844ae895912aa254) else (if page < 59 then 0x45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b2116322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15822af455c8ab515622ab45548aa515422a7454c8a95151a2a245428a8114fa29d45388a6d14d2299 else 0x46668cc9198232d46568ca91942327464a8c91191a32246428c8118fa31d46368c6918ca318462e8c5918aa31446268c45188230f461c8c35186230b46128c21182a30446068c0918022ff45fa8bf117da2fa45f28be117ba2f645e88bcd17922f045de8bb517522e845ce8b9917222e345c48b8517022df)) else (if page < 62 then (if page < 61 then 0x5b46a8b55e525615348b691285a6065274a4ed1f124575b00b4e16a0ac9949dca1d56a627d05b1aae612c3acef5b8e8da51b4236746c88d8d1b0235f46ba8d6d1ad235946b08d5d1ab235546a68d3d1a6a34c46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf119da33a466e8cd919aa334 else 0x5a32b2c1612ad74575895916752a7949ae91e1318ac53528e984d51aacfc58609aa15872d2355a49acd4a02bd6546e97e1616ad75564eb39d60c2d12599caac96812d0154bcb3ad50fa42c55cab4a168324654d94aa5d2322b265a38b44d3f9abd74e14ae115b229d8566a9361525ac6c49e0a53965a2c69) else (if page < 63 then 0x54a8a0714bfac7b4ce091b96bd2a5c5480b0dd5ce250254c2b4f9556aca6485a93395bfa66156b098414dcab5b5858b6d561a2abd55a0b6b96e224585b4c9c955172737577e9c153f62497575eb67149427c854ce9e45567abf54ec0ae1d53b25324b0c98b5342a4f1573aaa35557a60b50469bd96522d0f else 0x2aff4f6a9e194caa6a04d34a4f927b2711490e9dd964da6db4ad296e527ca78c))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9168 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9168)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 17, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4049) : wantedMask i=outRhs i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
    · by_cases he0_8 : i<512
      · by_cases he0_4 : i<256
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
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases he4_6 : i<384
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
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
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
          · by_cases he10_11 : i<704
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
        · by_cases he12_14 : i<896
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
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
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
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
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
      · by_cases he24_28 : i<1792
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
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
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
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
      · by_cases he40_44 : i<2816
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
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
            · have h := outPg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
        · by_cases he60_62 : i<3968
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
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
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
