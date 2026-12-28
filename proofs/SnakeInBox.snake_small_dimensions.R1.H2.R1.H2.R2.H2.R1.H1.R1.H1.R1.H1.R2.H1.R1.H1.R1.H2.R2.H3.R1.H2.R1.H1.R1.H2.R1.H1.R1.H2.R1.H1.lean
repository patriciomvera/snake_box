import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x43410c0428109042010304040f503d00f103b40eb03a80e8039c0e603700d9035c0d603540d203400cf03380cc03200c603100bb02c80af02ac0a702680950250091024007101b806c01ac0670190063017805d0154054014c052013c0480114043010003b006c01a00640180058014 else 0x7181c4070c1c107001bf06f81b106a81a5068c19506501930648191064018e063418c062c186061018305f016f05b816c059015e055c151054014f053414b0524145050c141050013f04f813b04e813904e013504d013304c813104c012f04b812d04b012704981250490118045410f) else (if page < 3 then 0x9b826d09b026b09a8269099c26609902630984260097c25e097425b0968258094024e0934248090c23d08ec23a08e023408c423008bc21d086c2190860211082c20507fc1fe07f41fc07ec1f307c81f107c01ef07b81ed07b01eb07a81e4078c1e207801db07681cb07281c907201c7 else (if page < 4 then 0xc903170c583140c4c3050c0c3020c043000bf82fd0be82f90b882e10b7c2dd0b602d70b582d50b502d30b482d10b402cf0b382cd0b302cb0b1c2c60b142c10b002ba0ad82b40acc2b10ac02ab0aa82a70a902a20a842a00a7c29e0a7429c0a5c2930a4828e0a3027909e027609c026f else 0x10244080fec3fa0fe43f80fdc3f60fd43f30fc83ea0fa03e60f903e00f743d90f5c3d60f403cf0f383cb0f283c90f203c70f183c30f083c00ee03b20ec43ae0eb43ab0ea839d0e703990e5038a0e243880e1c3860dd83750db83690da03630d8835e0d083410d0033f0cf833d0cd0328))) else (if page < 8 then (if page < 6 then 0x12ec4ba12e04b512c84b012bc4aa12984a2128049b12684981258494124c48e123448b122048311f847c11ec47a11e447811d847411cc472119c463118045e11684591160452114044e113444c112c44a11244481110443110843910d843410bc42d10b042b107841b105840c102c40a else (if page < 7 then 0x15985621584560157c55d154054e1534546150454014fc53e14f453c14ec53a14e453814dc523148451f147851d14645181458513144850f143850d143050b14285091420506141450413f84fd13b84ed13b04eb13a84e913a04e413884cc132c4ca13244c213044c012fc4be12f44bc else 0x18c062f18b8629189c62518606161850612184060e183460118005ff17f85fd17f05fb17e05f517d05f217c05ee17a85e917905de175c5d5174c5d117405cd17205c517085bb16d45b416cc5b216c45ae16b45aa165859516505901614584160c582160458015f857d15f057815ac568)) else (if page < 9 then 0x1c447101c307091c207071c107011c006ff1bf46f61bd46cd1b306c01afc6be1af46b51ad06b31ac46a81a9c69f1a746991a586951a506911a386891a10668199c66519906631988661197c65e197065b19646581954654194c652194464d19286491920643190063718d863318c8631 else (if page < 10 then 0x1fbc7ee1fb47ec1fac7ea1f987e31f887d81f547d41f487cf1f387cc1f2c7c91f1c7c61f147c41f0c7bd1ef07bb1ecc7b21ea87961e547941e4478f1e3878b1e287891e207841e0c7821e047801dfc7781d787541d3074b1d207431d087401ce07351cd07271c7871b1c547141c4c712 else 0x23308cb22f88bc22ec8ba22dc8ad22b08ab22a88a922a089a2248889221c8852210883220888121d487321c887121c086f2150853214484f2120847211884520ac82a20a4828209c8262094824208c82220848202070818205c81420348071ff47fb1fe47f81fdc7f61fcc7f21fc47f0)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x27849e0277c9de27749dc276c9d8275c9d627549d426e49b626c09ad26ac9aa269499e25f497c25e097525cc97225c49702598964255c9522544950253494024f492f24b892d24b092b24a891d246891724508fa23e08f623c48f023bc8ee23a08e4236c8d623548d223408cf23388cd else 0x29d0a7329c8a7129c0a6e29b4a6c29aca6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592944a4f2938a4b2904a4028eca3828dca3428cca3228c4a3028bca2e28aca2a28a4a282848a112840a0f2838a0d2830a0a281ca0627e89f927d49f327c89ee27b49e4278c9e2) else (if page < 14 then 0x36ecdb636c4dab3684d653590d633580d5f3578d573548d4d351cd4234e0d1333d8cf533c4cf033bcce93390cd932acca32c88b212c80b1d2c70b1b2c4cb0e2c24b032bf4af12b30ac32aeca8f2a38a8d2a30a8b2a28a892a18a852a10a832a08a8029fca7e29f4a7c29eca7929e0a77 else (if page < 15 then 0x429d0a54285058415d056413d04e413504a41250484115044410d04240fd03e406501840510123fd8ff53fd0ff13fc0fef3fa4fd03f3cfcb3f24fc33ef8fa33e7cf9e3e74f963e40f703dbcf6e3dacf6a3d84f5b3d58f513be4ef83bd0ef33bc8eec3b9ceda3734dcc372cdc83718dc0 else 0x47391c5470d1c246e11b746d51b346bd1a746951a34665197465918b462518845f517c45e517545b916b4585160457515c4561152453d14d452d14944cd13144bd12744911234485117445910a44210fe43f50f343c90f043b90e643910cf43350c643110c142ed0b942e10b142ad0a8))) else (if page < 19 then (if page < 17 then 0x4a892a14a692994a5d2954a4d28d4a252874a1528349e127649d127249a126649912624961255494d251493d246490d242490524048e923948e1237488d221488121f48752194851212484520f4835208480520047fd1fe47f51fc47d91f047b91ec47ad1e2477d1dd476d1d847451cf else (if page < 18 then 0x4d0933f4ce53374cd93344cc132a4ca53284c9d3224c7d31e4c753164c513124c213074c193054c112ff4bed2fa4be52f84bd92f54bd12ef4ba52e84b9d2e64b952e34b852dd4b652d84b5d2d64b552d44b4d2d24b412cb4b212c64b112c24afd2b94ad92b44ac92b04abd2a74a912a3 else 0x506d41a5065418505d4155051413503d40e503540b5029409502140750193f84fdd3f64fd53f44f893e14f813de4f753dc4ee93b64ec53ab4e9139d4e713974e513934e4538d4df937d4df137b4ddd3714dc136f4db936a4d913624d8135e4d5d3554d513524d4134e4d253474d19344)) else (if page < 20 then 0x524d492524548f523948d523148b5225488521548351f947d51f147b51e947951e147351c947151b546b51a14675199465518d461517d45d517145a5151451513944d512d448510d44050fd43e50f543c50ed43a50e143750d543450c142f50b942c50ad42950a1425509141e507541c else (if page < 21 then 0x5521547550953b54d953354c553054ad52754955245489521547d51d5459513544550b5429507541550053ed4fa53dd4f653c94ef53b94eb53a14e653914e353854e053694d753494ce531d4c452fd4be52f54bb52d14b352c94b152c14ae52b54ac52a94a652954a4527949d5271494 else 0x5a2d68959cd67059bd66e59a9663597d65b595d64a592163c58e163158b162a588d621588161f585160558015ff57f95fc57e95f957dd5f257c15ef57b15e057495c857095ba56c95af56b95ad569d5a356895945639589561958055f957655b956b55a5567559155a555d54f553154a))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x5d6174e5d3174b5d1d7405cf973d5ced7385cd97305cb972d5cb17285c897215c697185c5d7145c257085c0d7025c016fe5be16ea5ba56e75b816de5b6d6da5b656d75b596d05b3d6cd5b316ca5b256c75b196c25b056bd5aed6b95ae16b75abd6ab5aa96a95aa16a65a956a35a7968c else 0x62e58b462ad8a9626d896624188f622d8866215883619d85f615d8566151853613d848610583d60ed83960dd825607981960618166055814604d80e60217e95f797d05f1d7c05ef97bb5ec97af5ea57a75e857a05e7179b5e5d7965e557925e3578b5e017735d8d7615d7975b5d69759) else (if page < 25 then 0x67c19ed67ad9dd676d9d967459cf672d9b866d99b466c99aa66a19a6666d993664998d65e597265b99626579954652d94364f193a64e193564c993064b9928649991d64619176459915644190563fd8fe63c18e763958e263858dd63698d9635d8d663558d4634d8d263258c463018bf else (if page < 26 then 0x6cadb1f6c79b176c21b076c19b026c01af96b95ade6b69ad66b4dad06b31aca6b25ac86b19ac56b0dac26b01abd6ad5ab16aadaa96a99aa56a91aa06a5da926a45a896a11a7f69e1a70697da4f68a9a28689da256889a20687da186859a136829a096819a0568019ff67dd9f467cd9f1 else 0x7211c8271f1c7471b9c657185c5e7171c58715dc55714dc527145c4e7129c487115c3c70bdc267095c247089c137041c0a7011bfe6fe1bf66fbdbeb6f91be26f75bc56eedbb46ec5ba76e8db9e6e0db7e6df5b7b6de9b776db5b646d79b516d31b486d15b436cfdb3b6ce5b386cd9b35))) else (if page < 30 then (if page < 28 then 0x75d1d7375c9d7175bdd6e75b1d6b7591d627585d5e7575d5c7561d577559d547539d4c751dd3c74edd3a74bdd2c74a5d277481d1c7469d18745dd167451d11743dcfc73c9cf073a1ce3735dcd37341cce732dcc8731dcc67309cb572c9cad72a5ca4728dca27275c9b725dc91721dc86 else (if page < 29 then 0x7911e427905e3f78f1e3a78d5e3478c1e2d78ade2a789de227885e20787de1e7875e1c7861e0f7805dfd77eddfa77d1df177c1dea77a1de77791de37789de17775dd7773ddcb7725dc8770ddbd76e9db776d5db376c1daf76b5da97699da27675d9a7665d977649d907631d8b7611d79 else 0x7cb9f2d7c89f207c7df167c45f0e7c31f097c01efe7bd5ef47bc1eeb7ba5ee77b95ee47b85edb7b49ece7b25ec27b05ebe7af1eb97ad9eab7aa5ea87a9dea27a75e967a51e907a3de8a7a1de8679e9e7979e1e7779d1e68799de667995e617975e5c7969e59795de557951e517939e4b)) else (if page < 31 then 0x811203d80f203580ca03080be02e80b602b8096024807201b806200d8001ff97fd9ff57fcdfee7f75fda7f5dfc57f11fb47ec5fa77e61f977e59f927e41f8f7e39f8a7e19f857e09f817df9f7c7de9f727db9f6d7db1f6b7da9f667d95f5f7d59f527d15f437d09f3d7cf1f387cddf34 else (if page < 32 then 0x87e61f687ce1f287be1e9879e1e687961e1877e1de87761d8873a1cc86ce1b086be1ab869e1a4861218285aa169852a12d84420f883d60ea839a0d683520d283460cd832e0ba82be0ad828209f827a09d826e09a8266098824a085820e07a81da06c81ae06a819605881520528146048 else 0x8d8635e8d5e3528d0a33e8cee33a8ce63388cde3368cd63348c8631b8c4230f8c2a2f98bca2e58b6a2d78b5a2d18b2a2c48aea2b68a8e29e8a6629089fa27a89c625c896224b890a23d88c222c8886218885a212884220f883a20d882e20a88262068812203880a20187fa1fd87f21fb)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x93624d593524d3934a4ca93024bd92ee4ba92be4ad929e4a5929248c920e48091f647c91ea47691a245090f241d9066417905a411903e40e90223f48fa63e48f8a3e18f463d08f3e3c48f0a3c18ede3b68eca3a28e723998e5e3968e2e38a8e263858e0237b8de236e8da23658d92362 else 0x996e65a9956628987661b986a612984260f981660097fe5fc97ea5f597ce5ee97b25e297825de97765dc97665d0973e5ce972a5c997165c496f65ba96c25af96b25a4968e592964258c962258395da570959a564954a54c9522523942a505940a50193f64fa93be4ec939a4e493824db) else (if page < 36 then 0xa04e812a046810a03680c9fe67f69fd27f19faa7e49f8e7e19f767db9f667d49f4e7d19f3a7c79e8e79a9e427889dae7489d0e7429cfe7369c7a7059bf66d49b2e6c69afa6bd9af26ae9a9a6a59a926a39a8269e9a766939a4668f9a2268599f667c99ee67899de67699d2673998265e else (if page < 37 then 0xa4028eba3aa8d4a34a8d1a32e8caa31e8c6a3168bfa2fa8bca2ee8b3a2b68aca2a28a7a28a8a1a27e89ea26e896a24a88ca22e885a212882a1ee877a1da875a1ce872a1c6870a19a865a192863a186860a166854a14e852a11683ca0ea833a0a6826a096820a072819a05e816a056814 else 0xa92ea41a8caa2ea8a6a21a856a13a8129fba7e29f7a7da9f3a7a29e1a7829dfa7769d6a74a9cea7329cba7129c3a6ee9b1a69e9a5a6929a0a67e98ea62e98aa61697fa5f697ba5ea971a5c2964a58e95ba56a958a55e956a556951a4e6938a4da92da4a2927a48291da46690da41e906))) else (if page < 41 then (if page < 39 then 0xafc6bf0afbebeeafb2bebafaabe9afa2be7af8ebe2af86be0af7ebdeaf72bdbaf6abd3af2ebc8af1abc2aebaba8ae8eba2ae7eb9dae22b76add6b74adceb72adbeb66ad8eb5aad22b42ad02b30ac62b07ac12aefabbaae5ab92adbab32ac6ab12abdaaf2aacaa86a9ca9a2a67a94ea4e else (if page < 40 then 0xb416d04b40ed01b402cfeb3f2cf7b3dacf3b3cacf1b3bace9b3a2ce7b39ace4b386cdfb36ecd9b35ecd4b34eccfb336cccb32ecaab272c99b262c72b1c2c6eb1aec6ab182c57b132c4bb0fec39b0e2c32b0bec28b076c13b042c0fb02ac08b01ec06b012c02affabf7afd6bf4afcebf2 else 0xb71adc5b712dbdb6f2dbab69ada3b68ad98b656d93b62ed84b606d7eb5f6d7cb5ead6eb5b6d67b596d64b58ed60b57ad5cb56ed59b562d57b55ad54b54ed52b53ed4cb51ad43b50ad41b502d3db4f2d38b4ded35b4d2d31b4b2d29b49ad25b48ad1fb476d10b43ed0db42ad08b41ed06)) else (if page < 42 then 0xba1ae83ba02e7fb9eee7ab9cae6bb9aae68b99ae65b992e5fb97ae5db95ee54b942e48b91ee46b916e43b90ae3db8f2e3bb8e2e37b8dae34b8c6e30b8bee2db8b2e29b89ae22b852e13b84ae0fb82ae09b81ee03b80ae01b7f6dfab7e2df5b7c2defb796de3b776dd4b746dcdb732dc9 else (if page < 43 then 0xbe96fa3be86fa0be7ef9cbe6ef98be56f94be4af90be3af8cbe26f88be1af7bbde6f78bdd6f68bd9ef62bd86f5abd66f50bd3ef4abceef36bcc6f2ebc6ef19bc62f17bc56f14bc42ef9bbceeeabb96edcbb66ed6bb52ec9bb1eebcbae6eb7badaeb0ba7ae99ba4ae91ba42e8dba32e87 else 0x3035c04f011c036feebf42fcebf36fcbbf26fc7bf1afc5bf0afc1befafbdbeeefbabee6fb8bedefb6bed6fafbeb6facbeaafa9bea2fa6))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2783 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 31, refAt (2752+i.val)<12342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2783) : refAt i<12342 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7288, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2783) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7288, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 30621276774148985 206227556964576102 8796134158172342 643598987232246) (.w4 56507830299066382 30622354669635126 117871222389539966 59465211796071586)) (.seq (.w4 389916722988002154 372755029902959770 124318338774149006 121080362677639566) (.w4 216531753496290610 60871220811474890 173046803243927230 172906074089130626))) (.seq (.seq (.w4 120267732320032487 120687750253423487 362340619011692554 117174827835266790) (.w4 60871220808715014 117871226702988990 172906074089130626 115064817776395930)) (.seq (.w4 386400055248890698 391191778487118178 230186523936598907 60730083867559706) (.w4 206291250231454142 120683034082214377 117448949827704550 492854189563674)))) (.seq (.seq (.seq (.w4 204286702840381462 44129000113767986 212276662444550 362761796407984130) (.w4 60871220808715522 117871226702988990 119700856812151970 391191782505645362)) (.seq (.w4 115064817449905018 386400055248890698 390899308394129762 355156915906652042) (.w4 251720893097253886 339532822172467794 96899713025643890 60730083888401666))) (.seq (.seq (.w4 94649558063327678 119700856812151970 391613994970711346 389916722987992190) (.w4 372755029902959770 356148143583340430 281133970267285574 117449112691745642)) (.seq (.w4 356278925499505074 355197104680011058 20907198932789957 121818318808485222) (.seq (.w4 104219406710675066 362750917151754766 81279475123159910 60730083902950066) (.w4 375982070656732110 117873154961116422 329962114608728706 356137642471265074)))))) (.seq (.seq (.seq (.seq (.w4 115064817776395930 386400055248890698 391191778487118178 341081126988131194) (.w4 329680523616921010 172906074089132854 122093067737279339 391613999574486362)) (.seq (.w4 60730083891160974 94651241888295358 386404844193516334 20767963610977074) (.w4 57073065357151822 239475296940787198 170933374321499130 306460994305854770))) (.seq (.seq (.w4 40462962057618790 1478119776004882 103375261088943298 117316170605856450) (.w4 172906074083495190 58769852356693294 329689465786411870 356288327352259382)) (.seq (.w4 233557874860206950 233557861867556318 15973732006596050 235108629635596322) (.seq (.w4 1055752667210246 50172933926093850 123920821106974794 70020209891153334) (.w4 103375260873070474 58761524303039750 115064817447535206 387951195309288314))))) (.seq (.seq (.seq (.w4 329680455201000238 172907796584534838 375982053476338438 390909242653485410) (.w4 57778921870099483 50174450049548294 128426606743590070 36950125687675374)) (.seq (.w4 272257828760656890 60871220811474826 94649558304229054 391607338023324462) (.w4 389916722987992710 372755029902959770 36990614506776462 132226682292735565))) (.seq (.seq (.w4 253966233246400543 251715554381339646 1056190483737414 36944503711270398) (.w4 117174827525286674 375982053476337718 172906074105122054 389916722987994414)) (.seq (.w4 372755029902959770 391613990731851662 20767509338818183 338132911941681154) (.seq (.w4 333623514150538578 132226884081751946 60871993922234250 117871226702988990) (.w4 118717348102343298 329689465786411870 356288327352259382 286085922967858022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 300662299705551681 215688501187646202 268738236447396506 202454538583484510) (.w4 90567754280543498 387946921898221506 1478119475053414 111960247878618306)) (.seq (.w4 117316170605856450 329962114608729366 389916722987995954 372755029902959770) (.w4 391613990731851662 108022629312595590 118014854469979814 255517957694232374))) (.seq (.seq (.w4 38774533155784262 46797029751717902 99301166702986294 117316170605856450) (.w4 238201821934456086 390622175604837166 173046803256904902 119708106903071462)) (.seq (.w4 286050738595769190 134196491735828011 286900556877106654 389780155783910142) (.w4 21604361999812250 286050639474664714 390902027141318278 389916722717993822)))) (.seq (.seq (.seq (.w4 372746813801179018 375982053476338438 172906074083495190 173048534072626478) (.w4 330111575410912075 375989831725421974 172906074105122054 117028502536785198)) (.seq (.w4 126452975068840790 372746950998567754 34527666580432782 113930963546997482) (.w4 275779040795102638 330109857282722694 298156455866993426 119980519206618762))) (.seq (.seq (.w4 31877382652635882 356280810912943770 95634493086436610 117316170605856450) (.w4 329961929975735450 30051025389032242 298691932226660234 293230424723360666)) (.seq (.w4 315754186852598666 103375261089071458 117316170605856450 172906074083495190) (.seq (.w4 173048534072626478 30050960716270846 389915017853862498 372464930822463331) (.w4 117174831873467558 94651241888295358 172907796584532754 59181086984406671)))))) (.seq (.seq (.seq (.seq (.w4 47921117253117099 330244349987062662 298158298376636046 117308272436256610) (.w4 119843248061752482 59190982288149698 356004716606499658 117164339198106594)) (.seq (.w4 330109410518540703 330247768590191818 298158298376637202 251716692516741534) (.w4 282674898274950442 117174831785510546 375982053476346210 172906074105122054))) (.seq (.seq (.w4 173048534072626478 356137131370286334 330103710169541450 179942240021191270) (.w4 274657268188255402 10204071389765302 11197463181983750 121679354840023214)) (.seq (.w4 356287820449517066 117316170896444674 118717348102343958 389918492510594202) (.seq (.w4 59330483148463971 31877412655140094 134053529524152535 196410420272234510) (.w4 95642498667456398 356136865330564358 114915644806332762 375982053476337418))))) (.seq (.seq (.seq (.w4 367791135611224970 126461526072306458 372746813801179018 172906074105122054) (.w4 173048534072626478 50005886805027658 217340424422994 252141735364991794)) (.seq (.w4 126741790057635638 96762922586410290 315753654202474574 212874344197195410) (.w4 21321774594333862 114913076480904366 372746813801179018 60730083887744778))) (.seq (.seq (.w4 94649558063327678 329681189438301346 282718329101822694 251294849309417941) (.w4 353885687927351154 31880698387300690 100418511002706011 134054255373656346)) (.seq (.w4 96900812365833478 117167818197241310 375982053476338334 172906074105122054) (.seq (.w4 117028502536785198 53551792394046798 275358576297976278 353885687927342306) (.w4 335001207456465234 173378438 0 0))))))))
def a0 : List (Nat × Nat) := [(2546,563543991436412729875516585114749496426512),(2783,5151792042677294978866302674386093460580171792),(2778,4198966403824160482114508757205020),(1934,5285603322174577398862506616261442292557496348),(1790,5285596514367182605050710232110949590800744476),(7,563547480903307913799672984186716189736988),(2756,2676259583784448303262292725899234743454769169),(2370,43299662415254138051481654200413946959503934685212),(2770,923347886317584448),(419,37388756630264187327989529471448219664),(2346,2319450382866873388384659735498884767086256144),(2008,61964827727585235612721181),(2070,1275154531330302399308060391217416942091437388907071897616),(1373,2676371211689009579171998485071911296660897808),(2514,14433756089219419857089457202874458328563961815068),(1322,76473228992697772134244490)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120404694590098961 117871226461955914 329681189438301346 31884769005769526) (.w4 386827958356450335 126034073800738386 198373326676659698 71430200329702894)) (.seq (.w4 64117730947960010 69597739877992198 126034194067950602 117446896704752990) (.w4 170793697580746126 310404628963332862 87189354446784342 106471133409643246))) (.seq (.seq (.w4 61434260922762930 118293314431944398 60872432011382014 251719832328668862) (.w4 30189619437964618 118722939862455466 193304746450953370 389924084545298274)) (.seq (.w4 172907796584533270 341642020626271379 113224269670057470 119698155160280050) (.w4 329962638593299626 173046803004330802 193304746621469282 356288327352262498)))) (.seq (.seq (.seq (.w4 295066646779112266 386676251439203730 330105965953221970 60871882253084558) (.w4 117871226702988990 118717348102343298 119843252356719770 389915017853862498)) (.seq (.w4 212872578748419219 63405406353034386 60730083887745798 94651241888295358) (.w4 329962106240046482 125161238986691378 123605047544191470 119838944417749486))) (.seq (.seq (.w4 356287377876230287 375982053476338438 100419086468195482 341687229348390050) (.w4 79315163265960097 330805796495100126 60730083894954906 82825848051796134)) (.seq (.w4 118713941943191898 386678016993699003 330807149358285250 120545212885831022) (.seq (.w4 121818795403714190 195417595491984558 283658566190175970 333483420850654374) (.w4 101827148693572486 102952477150611406 61435158570927794 180501332925548238)))))) (.seq (.seq (.seq (.seq (.w4 21466124247829782 194299478075442834 298155433813019410 329680455101125802) (.w4 172907796584534838 375982053476338438 389914111392688014 75794388563371914)) (.seq (.w4 341643708397325798 193304746401402110 293229600153610594 282676925733604134) (.w4 173046802981923658 99295574761874594 356288425833203394 115204958184580591))) (.seq (.seq (.w4 293236983132920418 298158298376637202 193303595293676714 372746813801179018) (.w4 375982053476338438 329961929975735450 389916783113605938 367928879407500622)) (.seq (.w4 118291669620959206 194686361062935886 341931827885443034 290986119622364898) (.w4 500889856181062 196408264231553830 126456445081561306 99301673364694926)))) (.seq (.seq (.seq (.w4 375982053476338334 329961929924349190 386404835351008050 21325215115055926) (.w4 368849672145802614 250723841956978357 168256806496574646 11616729164622486)) (.seq (.w4 70724434230711730 377672526884439994 330947371716515230 98448791629662346) (.w4 119841594195510962 59190982288018606 100425146598755006 117175214347591962))) (.seq (.seq (.w4 282677144609033478 173046802981923658 99295574761874594 356288425833203394) (.w4 305474234127255483 372754106388647242 96758829389647102 298155433813019410)) (.seq (.w4 117308272447924054 389921838110280982 329964322418395778 60871993974139622) (.seq (.w4 69640745423668926 35968708312115865 35114005492334606 192889607668171742) (.w4 117308272265593162 21327006160456982 53698104749556550 35291001346523158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 15844767916567225 125899778771453266 85499100321481438 192884591298678254) (.w4 119137876803396782 109570326071940530 71146302975321306 333483421096938662)) (.seq (.w4 110419935143857030 102952477150612302 61435158570927794 118717579891246798) (.w4 21325214963404030 293229600062768786 368813401092983590 193306537400405250))) (.seq (.seq (.w4 173046802981920610 99295574761874594 356288425833203394 389915335377226994) (.w4 35547925153294218 501147821605886 35117767883554822 290977061456905182)) (.seq (.w4 126737928858698058 60730084145829510 282674902635325886 100419150786658910) (.w4 368813401092983570 193306537400405250 172907796584540046 356148113554867014)))) (.seq (.seq (.seq (.w4 371057903700844387 99714634624339274 59189212831746854 193303591287072598) (.w4 117174832097201486 375982053476346210 386404843940154630 193350023944016690)) (.seq (.w4 346575164034065909 294353223661592758 27517569934626434 34697994992029010) (.w4 30047795574538242 110412135428591258 117871226457099014 104219178990243118))) (.seq (.seq (.w4 343897333765573630 96908122447488906 134202307039921026 60730083888403830) (.w4 172906074083502526 372747097300347622 57924683462453134 103797400332740066)) (.seq (.w4 227651608456532818 360789835082435446 29484987217027570 114068698892930290) (.seq (.w4 298584943274436142 96900829583838206 356140073424588518 91561111505151886) (.w4 79027039712905990 375982053476338798 329961929924349190 386404835351008050)))))) (.seq (.seq (.seq (.seq (.w4 193314839571927862 68189857948542511 331932710032182810 27093952991266622) (.w4 128996085307605766 208787214504106806 120685576876526274 95634153539702362)) (.seq (.w4 77900298000468658 60167116761271022 195557787457490222 103376961871612546) (.w4 330955677929244354 27273169338174342 103234424592476233 96900941472146694))) (.seq (.seq (.w4 27233668329049622 98871588379631642 99301673364694926 60871882209430394) (.w4 94649558304229054 343892707958787374 356137131365698850 99863347712568138)) (.seq (.w4 329680734171767970 129233030993357542 126878872357380854 27238233860803446) (.seq (.w4 60872118675377030 94649541124359870 315745596885243254 329962638815988930) (.w4 386404835351008050 117023601781183286 356137131578950242 298578521136409418))))) (.seq (.seq (.seq (.w4 126737829978514166 356137131270276042 60871903727921038 94649541124359870) (.w4 389925003482178722 335029414656316790 83389329744563598 116471492241336874)) (.seq (.w4 34701375131028882 75954577411554 387245377829276714 124353440184345690) (.w4 335027577512724286 68753679797783618 60309155620522150 60448600294753966))) (.seq (.seq (.w4 100559952753398790 103233995080404246 94649115682999186 330949484836883334) (.w4 333482755332580786 375982053476338334 120269828261447351 11893282042447671)) (.seq (.w4 335037460262227234 329964322418396038 60730083888403250 64960575160789438) (.seq (.w4 61153606522047274 329683070823106246 172906074083496758 76916106265659063) (.w4 34174898039752374 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1799,792320013149611118927693586463),(546,5285619655728189603908752858242605614501412892),(2083,43299606645695959900575418220198768153205471174684),(2614,118241238371753063472922962708336795769136180162166801),(250,436963767790802365298713765170661097316364),(1373,7564065884714994581631),(2443,61964827727585235612598288),(2237,42207776027406681850637804775107952656),(461,6155352799699129170599662056144537712217784336),(242,107204771582765588103914414646323092513695411510705795470511676872860004384784)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60871994160251849 173046803243927230 386400050954177154 389923706261017974) (.w4 11199970143479690 356287820304420442 112521608456996535 117167126798739950)) (.seq (.w4 60730083887745870 11199970216487358 339532624601622874 356139721178941110) (.w4 329681146677759234 194294001900262198 356286050752596774 172907796584541002))) (.seq (.seq (.w4 291822616247304511 76916205129114358 194291167226560830 110419432356258074) (.w4 60730083887745798 94651241888295358 389925003482178722 208224886108558710)) (.seq (.w4 100563384540794106 245942607162313738 295059775841961314 48767075336652174) (.w4 252131216990078014 251718191548146642 119698155160281718 372746813801169866)))) (.seq (.seq (.seq (.w4 375982053476338438 329961929924349190 386404835351008050 21468366220759862) (.w4 34174894076143150 221592139660073377 339536292503817818 109706858859530698)) (.seq (.w4 330947371610477982 95633268766084162 329689040534046402 99716081853207350) (.w4 88210736418464930 108445581593480837 126738130626219442 315746357084883402))) (.seq (.seq (.w4 111960247653958486 173046803004329238 356136869445700862 98167913614083750) (.w4 68611361727908590 99715613723265862 60033637765289362 329970940987778606)) (.seq (.w4 60872071154306386 180360368044836542 65101448993942246 219630460839597986) (.seq (.w4 101545201033874310 298158298376637202 34132502441690782 101825507810682766) (.w4 60730083887745798 94651241888295358 389925003482178722 125574960261830006)))))) (.seq (.seq (.seq (.seq (.w4 284504507172987174 114912539640802006 60871903727921038 117871226702988990) (.w4 118717348102343298 193308221278200986 356138149193384546 34175924825425578)) (.seq (.w4 329681674705249013 258752990270559030 34691793053746718 335029265671324538) (.w4 103234450518641882 99293345410648826 60730083864152954 118714959903009214))) (.seq (.seq (.w4 356138149193387250 100568834957051562 34131944140639122 172906074327160182) (.w4 335066056424105114 11901429898481237 101693059624406410 117174831821423562)) (.seq (.w4 375982053476338354 172906074083495174 343892707958794982 34165960512711498) (.w4 219063843020541681 375982053476338438 94649558115230874 335066052076571410)))) (.seq (.seq (.seq (.w4 99715678309914721 242143979280834663 71418888268554 341226460912619242) (.w4 15840266847587050 202741463807891194 126737830200017786 104226471841964134)) (.seq (.w4 175156460871813962 194291167445716158 117174831797313818 99293405546351146) (.w4 111959611980842958 117316170605856450 172906074083495190 173048534072626478))) (.seq (.seq (.w4 343892707958787326 389915146398665970 270858656232613770 11902048043606918) (.w4 56762123528897122 43418084292624406 125617462223510322 318844454331687206)) (.seq (.w4 60871903885985154 94649541124359870 170790162932503926 119699052999285758) (.seq (.w4 356280527678931782 63405032423893830 356148113810326114 118717348102343958) (.w4 318881245263242394 75797654066105793 237636205025627338 372746813587525006))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117316170605856450 356136869445700862 91551555205269258 99715575139870254) (.w4 389924084495098138 330140240036701346 187110497246453953 79721050610938)) (.seq (.w4 219066557238679026 318849878850086054 252136435375608566 46807110024503666) (.w4 29487297798145694 343892707837807858 372746813801179018 60730083864152838))) (.seq (.seq (.w4 94649558063327678 329681189438301346 343939136536390374 377677337250308617) (.w4 117167465897991334 368213811589483694 18085851776753094 70375186957310)) (.seq (.w4 47112932968825826 91272227624128129 34554714954342598 31323422019361462) (.w4 124912829823910726 115767594608173578 103796914972724414 61011567476804374)))) (.seq (.seq (.seq (.w4 79027254457470018 375982053476338798 118714959903003654 126453022001663230) (.w4 134196491631266602 117315191659899614 356282851240774914 329682843146987874)) (.seq (.w4 301778222509140710 114780834175713742 495598766989830 35117055278252034) (.w4 346569877112030170 59750749759676874 108017884305883994 126456728632232850))) (.seq (.seq (.w4 356280562051121514 99293766567922946 375982053476338798 329961929924349190) (.w4 386404835351008050 21327628732404534 386160383213512238 284501732538781421)) (.seq (.w4 112945427256246602 126878941126528338 291830755086109738 113929155110967790) (.seq (.w4 103800600270547438 372746813580846270 95634153531706434 94657434980648642) (.w4 193308221225372974 356146709055605934 298155412158614206 329970940987779806)))))) (.seq (.seq (.seq (.seq (.w4 190459709648087782 264093899333501214 114779296783996730 251714940127486322) (.w4 59603754496104942 134197221977555274 372746813587525362 375982053476338438)) (.seq (.w4 118714959903001862 21327628784575642 298155433871615534 329970940987779806) (.w4 320993729222742834 134334239902735921 202450879338450258 258049282585863402))) (.seq (.seq (.w4 90987140584505386 131804525534452206 118715651387231490 219623915369333342) (.w4 219061403271498642 94649004013062918 379079906117231770 172906074294265266)) (.seq (.w4 356288735291968190 343895538522073930 375982053476337458 255517627064293871) (.w4 203021010316498214 90987093343274526 199926258715403214 114912530997123538)))) (.seq (.seq (.seq (.w4 375982053476337614 30191728264675934 50315131749833171 170784944266872166) (.w4 265369156649821138 272258099534438770 117316071874173394 100416848809102638)) (.seq (.w4 99296983248345186 329680454930730262 379079961896882998 172906074294265266) (.w4 356288735291968190 64820108246592230 30199665313908418 232615783417846254))) (.seq (.seq (.w4 59605717279903385 379083552599903570 320955022718215602 60872380420532578) (.w4 173046803243927230 96767518103246198 356288735291968294 386400050954185546)) (.seq (.w4 319975873399268259 59603754629536746 134193549705151354 117174831883685618) (.seq (.w4 329962638593436002 386404835351008050 343892703663821622 389923006188820578) (.w4 35547925187897226 493678887116582 34833599962349574 34871288461460442))))))))
def a2 : List (Nat × Nat) := [(429,2832466895021123763747297932828840630516457501),(2380,4564054729962717639331386175225928),(2443,7564065884714994581520),(334,16121044060980581677196572401382839466746428476146710973915140),(2743,7564065884714994581601),(1560,9334975849183350866058),(2280,7564065884714994581562),(1705,9371869337330769969290),(247,16120896967606167034811849157717838016538471393151964298838033)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 329962638593426397 25688582755685170 111120860698447282 34841210859359570) (.w4 134056325287314298 117026638308780386 29491206200431990 379079721369544586)) (.seq (.w4 343895538252326322 219066557238675250 99716107627338406 389924084557750554) (.w4 329682843146979970 60871109211007718 320955400924890814 11611906022868787))) (.seq (.seq (.w4 16262456664228446 36389993250095138 46807109999067138 372746813480177162) (.w4 21327628733975814 356137114283353646 96767384959126718 240034471770787010)) (.seq (.w4 298155412174867206 94657860457671390 386404835401475234 60730083864154934) (.w4 64819408169150910 123216455158634595 115195938590491614 101545957100686586)))) (.seq (.seq (.seq (.w4 119980528014396502 283659914681325666 240030966913898578 100419241224768754) (.w4 21333513006287550 356287820366292526 70301405627754850 375982053476338798)) (.seq (.w4 94649558115230874 389925003482178722 121675107208172919 121112157254362671) (.w4 121956582185151199 298190442177963758 47931042655839801 325350857239760206))) (.seq (.seq (.w4 94649974892465889 350654953513454375 295062498812699838 34692952714978870) (.w4 31739368386527234 356145313279312458 99301673364694926 375982053476338354)) (.seq (.w4 329681189365419270 100709572234122038 172907796584535414 251716691561385294) (.seq (.w4 343897956248782130 251155920246351750 117174831777121406 60730083888408930) (.w4 329962638593436094 386404835351008050 119703133092778806 251193131880743770)))))) (.seq (.seq (.seq (.seq (.w4 193168574411902309 192180624610231634 171071629305906562 251718191548144638) (.w4 251154356604306738 99301673364694926 375982053476338354 118714959903001862)) (.seq (.w4 193306013466305690 119702510573397154 389924080180855642 133351813398438171) (.w4 128676914259889818 108443545597711798 251155976146589578 356287820463936914))) (.seq (.seq (.w4 103374715643563266 375982053476338354 94651241888288006 193306013412305738) (.w4 298192830180041890 134196152328852849 174059977198210434 131944352515167601)) (.seq (.w4 49648037492100466 121953141893174641 501086612196614 55662847075753010) (.seq (.w4 252138037398405122 46802896707722614 118013682122031962 21463981276731274) (.w4 356287820463936338 96337841225796866 117879120559277762 118717348102343298))))) (.seq (.seq (.seq (.w4 389918492510594202 58901702539842934 194297733396530834 49611796504323822) (.w4 356286050991280978 60871903711275362 173046803243927230 386400050954177154)) (.seq (.w4 371450516283796298 306740871417506498 362339072734865630 193162832262802134) (.w4 121678053526013722 96346186109233038 117316170605856450 329681189365419286))) (.seq (.seq (.w4 329964940680434486 356137114239838950 298164268316953934 50174227031696943) (.w4 325599656086153294 303219402204718342 120272138931346294 117174832124734294)) (.seq (.w4 117307636538354018 119843252303891758 343892708056433534 330951705359625034) (.seq (.w4 99295574761874594 193314414317733570 118993548872557607 391744751079598938) (.w4 325602108815386962 99860749240569022 117174832097207486 60730083888401158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94649558063327678 115058177699810606 386404844010408750 389914171525239602) (.w4 325289457762115866 341081244008655570 121951990804454262 117174832097207334)) (.seq (.w4 60730083888408930 173046803003025854 100701184417139990 172907796584535414) (.w4 325641858546344218 223288690426191757 325599832230004018 356277912016978530))) (.seq (.seq (.w4 329962638593428738 386404835351008050 389922310404117302 339533134831265674) (.w4 356288309872106358 375982053476338354 386404835401475234 286302785345622838)) (.seq (.w4 73901371495866 181064300313250678 12467042602650890 118715651379236098) (.w4 21471565889866950 372746178134479698 103804766439942030 98871588276610202)))) (.seq (.seq (.seq (.w4 94651860150323990 99295574709308694 330955677929244354 391042780734794470) (.w4 298164281536193575 96340091748553554 330951705331181922 60871993974138018)) (.seq (.w4 193313435358791358 237330503236528870 306738229947604154 15841877712240642) (.w4 247349612589556138 325608091582801158 99293873903180618 29488126725130910))) (.seq (.seq (.w4 343897363543302426 329964322418398582 60871903978656562 356288327342556862) (.w4 121925762785028938 356288864157240002 375982053476338354 329961929975735450)) (.seq (.w4 343897952293688114 116891772249090903 122093067770207050 235527818266875250) (.seq (.w4 113649132034135382 94649540878469894 252136431015103742 117164858962942962) (.w4 298164281216150342 193313435170701922 375982053476338354 356148113821870434)))))) (.seq (.seq (.seq (.seq (.w4 118717348102343958 193202668161934490 133773274139662945 60730083858261426) (.w4 172906074089138622 371484101786240795 114071417528853006 122093067851863734)) (.seq (.w4 389778369023641370 21474379177461042 356287820506534738 96337841225796866) (.w4 117316170605856450 172906074083495190 173048534072626478 298158268581481726))) (.seq (.seq (.w4 133351813382579759 59181924295447954 83530410718629202 372182218756656174) (.w4 333487578366544774 60026357883151114 343895714437469010 356145313279968070)) (.seq (.w4 101826942574077838 60871684665182878 173046803243927230 386400050954177154) (.seq (.w4 298193452953570558 368104894464070873 29485463832308050 117174831859044066) (.w4 60730083891161442 329962638593436094 386404835351008050 21325215031825206))))) (.seq (.seq (.seq (.w4 119849870873141530 322928083583538395 12175027847104454 272260685104218154) (.w4 99301673364694926 117316170605856450 329681189365419286 193306013412299574)) (.seq (.w4 21327006213022882 356137135665258778 276201389606415178 370923514072864150) (.w4 356282683706639230 60871903965940994 329681146677757630 329961929924350774))) (.seq (.seq (.w4 21327628983276338 187861262120853786 350658810368429717 60730083891160974) (.w4 172906074083502526 298155854626761446 133633288375149547 99301171045666466)) (.seq (.w4 329689040534046402 172906074083496758 124735070676921062 330955562137488062) (.seq (.w4 60730083891160974 172907796584540606 370957933927142774 125188948774952805) (.w4 212032814090489558 386292328919279498 0 0))))))))
def a3 : List (Nat × Nat) := [(1373,923347886317748362),(2743,5151792042677294978866303670523784240583524368),(2311,166139123054285625958288743451919909418378850986082320),(713,645215248964333146543553009200444222275642),(1784,5285603322174516521923134644429419975274987578),(1236,5151798850983332783073920334793537503894241296),(2242,42203669991726653362967766566722798514964053688336),(1385,5352505555111409005909393406210510397874118672),(2118,923347886317584400),(1334,61964827727574239825354864),(2298,76472122156510008952225850),(1506,61964827727574239556665402),(2635,76472122156510008952225820),(2744,8317999821086295938091342695915914843473500367820447969317011706025526505826068996113)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60730083904531169 193306013414140350 389918943452269902 329962638593428738) (.w4 356286050820762342 50315389580258019 344883234611599022 21321774594333118)) (.seq (.w4 56972691817434442 193865905279932857 306463631163334386 56934346321364034) (.w4 310404628963332862 119698662157263218 284185911769367386 31456475975321198))) (.seq (.seq (.w4 30189619563267666 187824991150083402 117316071874176910 118717348102343958) (.w4 21327010507990170 187861262120853786 350650233338797045 100700561406237666)) (.seq (.w4 350686731961306002 390763067564170497 133915253066374706 117448670584186458) (.w4 228215971428634318 128847144384009910 12181667891849942 104219406621541206)))) (.seq (.seq (.seq (.w4 117174831890507018 99293766296480098 60872380436646578 61435158610511550) (.w4 180358671532754638 118714959903003658 115056468156949658 386404844010408750)) (.seq (.w4 298153019874677554 61332092547835786 204283507443443785 231871405415531030) (.w4 208793536526877018 193306013524495626 60730083888401026 118995026128611774))) (.seq (.seq (.w4 48773234195895638 301256692285898758 372743888897907698 354313097330885938) (.w4 117871226461947598 356145313332405410 329681189609089866 310437446734785254)) (.seq (.w4 235102010819681129 197665804576432646 118995026306867830 171067905348932950) (.seq (.w4 265370380741312518 30189619563274610 118723446949877642 193306451552969882) (.w4 354312358900073054 117308272467576526 172907796584533270 253794749264634138)))))) (.seq (.seq (.seq (.seq (.w4 18508365011424870 228215597681942066 315751738668814998 114780529523232474) (.w4 96757068352789670 370921151812930826 99300397743286610 375982053476338798)) (.seq (.w4 173046803004328578 21325215031823150 117165829844047066 386404843940154630) (.w4 29495376797831986 370959703710442474 129130465950771925 104219406771755850))) (.seq (.seq (.w4 99301617546366678 375982053476338354 193305828782711962 354312358900073054) (.w4 117308272467576526 172907796584533270 370958707246702874 48767075464451413)) (.seq (.w4 344883234611599022 354307277623468726 301252246721727750 56513173290131827) (.w4 253969303920379018 301254626106213442 251720893070250750 29495823308227890)))) (.seq (.seq (.seq (.w4 187816048998425578 117316071874176910 118717348102343958 21327010507990170) (.w4 187861262120853786 58904632850190049 372754110673913494 114214371301075686)) (.seq (.w4 361310124262629658 79729911595190 128845654045042702 258044965975953050) (.w4 134203376463848682 99301673364694926 117316170605856450 329681189365419286))) (.seq (.seq (.w4 329964940680434486 298153019929340646 187817840032950154 83530410625173138) (.w4 103801398924610610 99293667744746262 375982053476338150 173046803054797986)) (.seq (.w4 335027805263144127 104226257077472018 29494603551411926 354308446050651378) (.seq (.w4 187817839724923522 117029120798826778 329969102519741258 60872071482379526) (.w4 356287820536415934 376018960234779442 33284908106450521 225789148436172110))))))) (.seq (.seq (.seq (.seq (.seq (.w4 24138224139995414 16115024676461350 60732158270309298 126462629880596746) (.w4 177684736319235978 172907658962470042 48204730891309878 14290281884753074)) (.seq (.w4 10345388658065978 38632451345154250 356281004182937718 73509713167198562) (.w4 73683001013250510 60308670259201910 93522902189409994 127721871371733594))) (.seq (.seq (.w4 115063765253292614 132225157502405106 60871524650559374 84515376541927754) (.w4 171498059283372338 89583068565406190 16125315249540762 30335234888935306)) (.seq (.w4 232398012294435486 127722854857385618 247631104831859206 93248337827142194) (.w4 60589354956425266 220475516925315062 129976304030127994 322365885134604150)))) (.seq (.seq (.seq (.w4 115054835991644242 58195121122648774 44262204234859654 492591946727946) (.w4 48203773061170242 258473320328926266 381893315793849110 172906873021730070)) (.seq (.w4 216105885959787318 167695986731713690 134761279890068130 375982122262795198) (.w4 132226884081617346 80546587566614882 63686443008723126 104920113585655374))) (.seq (.seq (.w4 58478906853097482 38637953157497406 292392132890134210 345019423995667594) (.w4 114920369082666286 177543998885930890 177825929124840602 375991575693954750)) (.seq (.w4 182751260121802319 329827561925970934 103515633254868266 71707616537544370) (.seq (.w4 69320203141449734 101130581023623618 97603305842214966 63545263358288998) (.w4 105205084650409482 132228146802008774 132787085253610830 356284221350809294)))))) (.seq (.seq (.seq (.seq (.w4 348088552948434686 72271279475066578 130681765390650990 308999740747353338) (.w4 58196534345014234 38491713802798658 175294101626618954 117879301132066934)) (.seq (.w4 173042018632017802 244251176020158818 168256806422516666 258511055907393270) (.w4 124915205793326813 356147259112885838 62985452855692622 356281004313881022))) (.seq (.seq (.w4 101130581262707042 97603305842214966 63545263358288998 313219168379276810) (.w4 132234344475985662 132787085253610830 356284221350809294 180643535193809607)) (.seq (.w4 118719104769658594 634703877316058 87049110824099322 383019000908287454) (.seq (.w4 69737386205717450 360643673058642418 313214993652327958 356140266750414582) (.w4 132234344420938546 372747251777867470 197112766591641486 38070833011433662))))) (.seq (.seq (.seq (.w4 113787275363024898 251322315614260558 78471502957849133 251290717584296214) (.w4 72131822023806430 350939224455059854 117169239827875786 180499408795143330)) (.seq (.w4 63826373057251974 38078489813945730 287745463606648598 124910454423234238) (.w4 334894502440013322 97745159984580282 197112905117928750 121670515826820886))) (.seq (.seq (.w4 113789835056714546 180358671294205646 350899759105643530 181201382732010330) (.w4 78468316118845874 180501109538097646 107877967096777350 361073048550083350)) (.seq (.w4 134059490787394126 131530656982312842 114212051987409250 30619583472566606) (.seq (.w4 356139721125341210 117316170658424718 350760894145694998 20759795523060170) (.w4 372754110950477390 247945543578757566 64538431499609513 9971))))))))
def a4 : List (Nat × Nat) := [(404,1471324436604872578785892831647194669509508530614120587281),(2671,112713365029002),(2568,34896719404019871292543189429571595681509698428957),(431,129968048873632234258702475),(1218,85837312099704492265783301),(747,2832539045849975077634394162113090077122977850),(2487,4158389203101877255924827399749771),(2225,4178683994220988350469236035420218),(1785,1373271661392428503813234573116504851747075076099827539984),(1400,21925022525213644537735982816017196863296721453072),(1637,5131991910030554813243885263872058),(2566,163894166054171091782886943110690804491410819728515089),(1836,163894166054171091782886945587477577426882341407793169),(1761,1256796017173439892618987118469010318557097273578402029585),(2492,2442213387104296133609861351019369715786145850)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75368685584849797 124906447289918546 70161235089497266 375991073198116506) (.w4 61155689599769779 107878332196264134 173040832982747586 89582484452608646)) (.seq (.w4 30619583462870682 247947776952172894 124907198896874577 258468256719379334) (.w4 375983776033213718 117315569601023642 117448975520537779 194430809659873210))) (.seq (.seq (.w4 356145657106337358 118715557143841414 81278873846490258 172906009661736642) (.w4 133352629255738374 134026717177522530 181344186070935606 124906447502645558)) (.seq (.w4 173047610465395290 119842040922049794 117315569601023642 329407565589058570) (.w4 103373594400982730 172906009661736642 204286856544359430 53841940058941390)))) (.seq (.seq (.seq (.w4 247909088042747026 124908612210328422 87193804318251194 97604431085897418) (.w4 329406096732522690 180357984171400370 356140228221799686 375983672731439922)) (.seq (.w4 238209574386470574 123190046318077838 197141590978143890 81841136902149721) (.w4 74813556769856691 215124662025260462 167975610785005918 121671611150438134))) (.seq (.seq (.w4 372754712031993010 12599764578314126 74532163251279782 121674123657025402) (.w4 69878123804564658 32725454143032842 308999740751023354 4575551396316766)) (.seq (.w4 44263183534981278 351845868569098 134057579563646990 38492203473765906) (.seq (.w4 134757328399696962 41456113359200570 132791238529979326 372746813801179018) (.w4 117871304012404734 61153361612931203 71435886851598662 69457002148071898)))))) (.seq (.seq (.seq (.seq (.w4 388235328943492834 117871204987119498 62982983233243786 133348910153271062) (.w4 338660373865900386 300126626060501442 61152700083280710 356287820279260450)) (.seq (.w4 94930994623220994 100699620744563394 239783783205636034 245659293925443629) (.w4 134063515171755606 100699805439302302 356138136610344458 117308293929438466))) (.seq (.seq (.w4 356288327116587138 203442492900943683 43988868576385686 359382979778249858) (.w4 32721824711256858 375983776033213962 119848844391419598 171349676685174759)) (.seq (.w4 249739195092369426 167976400962264486 170647711583244946 8516333890214915) (.w4 178111291144346090 74805735539674870 102388380420741958 170644705045455982)))) (.seq (.seq (.seq (.w4 173047614753149678 117316170896444674 356137122670121994 27796511127280571) (.w4 168398510286378410 29769485739561634 80715279942194743 67485887042361694)) (.seq (.w4 333199128326899394 117452471517521006 134763040858508506 117169239832860214) (.w4 115058405135292414 3591561175959334 8382206367957150 128852792248565762))) (.seq (.seq (.w4 29777453124102498 111678037311203210 85646258717132846 21044152446027854) (.w4 3459280770239714 70392369841462 90290720439214726 362047233902710350)) (.seq (.w4 121671138647549834 134063931723549894 363708477122619278 371758709013024046) (.seq (.w4 63130743069671454 113789835227237854 116611882159247022 100699637972929814) (.w4 249714702150469570 100699805711670150 117315487762819046 174447713939947650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132234344424089482 356284221350809294 364873364252238534 353619743254659) (.w4 292390127175796058 228068859398688078 133915304626297286 63694753870587490)) (.seq (.w4 71990594796719034 60309945913509718 329829340102067906 16397388453454986) (.w4 119843252157877550 71710980115698 32732892873563354 177686497306680410))) (.seq (.seq (.w4 124907576867226778 167693839280580738 133360244387417846 356281043059543298) (.w4 234257997162719586 217932737327343382 4718234186221154 346293577640646434)) (.seq (.w4 179229210824082026 45391772247331798 268888697746038054 216105989261559130) (.w4 167970332050132654 21885227061677442 259871774439310610 255369171549356222)))) (.seq (.seq (.seq (.w4 168257089890357938 133350035250155254 375991073072818530 39907754900169414) (.w4 271138740628820954 46937178883556178 356137213211771070 238202268561509710)) (.seq (.w4 177549900166798426 177825929124844474 375991575693954750 73255720331150647) (.w4 181766089124684938 327715237065724970 134761279898981170 357271594324825022))) (.seq (.seq (.w4 167689625767052410 177825929124844194 78750654296138367 229061899824467246) (.w4 134759802370853338 63544898113967038 332780230689130414 130677513241823586)) (.seq (.w4 215968558686342766 56507882172786154 493781693957574 134053370591511670) (.seq (.w4 310681817392291070 126454920416528418 172906872972576054 4577625659346178) (.w4 255375441977083034 177686497441551026 132791247079936686 46982611090876302)))))) (.seq (.seq (.seq (.seq (.w4 357547401057085353 73259375390033990 41452466993175830 168400198191616670) (.w4 90288233578828726 134767151073920802 383302408914015166 356288327324077758)) (.seq (.w4 123224825898903475 279581031429642234 634673812413950 271131997571973134) (.w4 227506241186628434 74530642705582070 357125188543907758 126456565413914546))) (.seq (.seq (.w4 46937105922205706 177823081530331822 172906872982934458 372747307513751998) (.w4 4583527153080946 366559492297491767 118010284850225006 334469115859637126)) (.seq (.w4 62981974125385518 117174827583867586 117308255048764578 329399714650720902) (.seq (.w4 70300284637480650 97603305837496990 126457909822563430 199612641608935778) (.w4 75371614546887498 10772677778017710 311527925885902210 130679897103211454))))) (.seq (.seq (.seq (.w4 128851340591959798 308711221927280690 103796803316814874 117308272436120350) (.w4 41729663987812998 124906447219133614 1805877328816014 332923279931936333)) (.seq (.w4 3598269915139810 6694838305751042 383309517066146498 126462823127647394) (.w4 375983672731445130 119848844391419598 329399714409811186 95634278066620414))) (.seq (.seq (.w4 97603305848900274 359413637422720102 261712460281482997 194150906401459758) (.w4 304487843326529102 356139927372629758 117316071874176910 380319078459311910)) (.seq (.w4 194438454520515810 362047233902710350 372746813801179018 114210436855041286) (.seq (.w4 3455926107439206 375983823235776534 128845804435712051 69184022778678490) (.w4 356147263202854658 113797634665293710 97744052176226950 337218158))))))))
def a5 : List (Nat × Nat) := [(2492,2676387545575030299216079164336030263347314746),(1761,189218266191515732367391885129576691769361),(2198,23203836472850941144113826659968815656289291182097),(2225,507615868744243136102270500922),(1400,25578955014972589658189450028937189452749161529352),(1836,344399987001841009624926239059679577727006),(1703,344402147139340740922370826759481697632315),(1792,70763124495587931546707459629333150429742183292611338628606558213),(2610,2442213387104438070854541403752723602741624849),(32,542279702034724129148016394304),(2592,2430913270156699700840171041569165731160031244),(2660,344186021233585870115399393342),(520,19915245852823537765660404816186800592146253078558),(2207,4421909470246794277039251325820957),(333,510093261013304242000639164480),(2723,20463498602110299641858769714976850029321011027984),(2553,2497980222857317630329940044357330153625223227),(2607,4460430827571459517160935746986320512869163024),(2572,1890758384493293623701185102702223489943365318228368960359729606385681)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 66087450247236321 180365096544569026 362092425647690546 370632422544441581) (.w4 12315438622770298 286728549675630634 227506082093794206 63122874573200310)) (.seq (.w4 366984050028645854 60870980267878374 329406096732523222 46939532389714566) (.w4 172906873150963842 132234344420936962 356284221350809294 82968290672419527))) (.seq (.seq (.w4 118863480070144494 84378380065380706 106471266534623658 93945114689735610) (.w4 112382417118496442 372893860621126762 356140305321369746 134761271299873394)) (.seq (.w4 70161673150469054 175292637120367622 182190234385585214 18371523053693542) (.w4 117876569328254990 375991575693954750 127721871406180711 116038684095089234)))) (.seq (.seq (.seq (.w4 128848016196310538 87760065665107642 290413231119206502 70929244039526) (.w4 38633610932584458 117876569536136270 238202268854588254 177825929124582046)) (.seq (.w4 134197208877305534 62990899095867054 116044322632346046 87760507940703822) (.w4 302097109981531614 71990642002298590 60870804194133846 329124681791897802))) (.seq (.seq (.w4 118712086460432386 327708424934851650 172906873131572502 177825929124844470) (.w4 121669480803535350 236274532913457506 134055737139209933 269020054983871790)) (.seq (.w4 177825929189985998 132226965644709566 134025394348428810 324618007058915638) (.seq (.w4 329820161590233086 356139837103088778 121679032853925622 377499393756440930) (.w4 293377952763548534 89727418219695086 46701217494535910 129972000381403793)))))) (.seq (.seq (.seq (.seq (.w4 218639448512075694 127723357451656770 116040561072480066 108582389214946634) (.w4 60311569367501230 329124682080257730 177684654770038666 134761284185035426)) (.seq (.w4 44264248671409086 45106375799276038 268880339450004118 62990709890160330) (.w4 89722264179641730 372754110743652798 213569566050133323 127730830672860742))) (.seq (.seq (.w4 111819475775203914 324613359884241230 181764306661344954 377812439713515946) (.w4 335875365545643010 71792650683510 128851435049518330 124906636268480222)) (.seq (.w4 378664527003983242 172899717502413158 238202268724171574 177825929124975270) (.w4 131521921259867838 126456668700741350 246613529585985890 239050528858903262)))) (.seq (.seq (.seq (.w4 11758974399749666 205269112167399494 117174827588322462 177547610916591614) (.w4 177825929124975262 131521921259867838 372747273322565350 20483426149050254)) (.seq (.w4 241016936804581774 372754110950480434 69740564564875262 375982139388790526) (.w4 124915153323333191 123226110328507658 71564933535302 236513440174906394))) (.seq (.seq (.w4 71708728933551214 60307266048562230 236237566122856014 348827977698716170) (.w4 74954092124251082 172906872972576510 177688348404944034 132791247079936686)) (.seq (.w4 132232428884527606 131525447142804678 348442311132653922 321947009907369069) (.seq (.w4 99159664765376626 174305228406721234 322370905993581378 360643746026161954) (.w4 89726413101278894 173042018631880346 238202268646050978 177825929259847398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 375991575693954750 388826003156539083 127723237164127325 225678697966144738) (.w4 116882563581025658 109711827992513842 93664176596786898 229052970342483666)) (.seq (.w4 388791123429754982 18366854271272070 355118906673942 38632941042073614) (.w4 299283824697476174 117879301163654422 132228151133153162 134767520652922598))) (.seq (.seq (.w4 236341531200394174 244531968092343622 48350317514266466 105063951706162074) (.w4 28923411550373886 325174402802843942 180636581336786058 38636063373725410)) (.seq (.w4 261991968126600270 134198471845814390 134761279899112374 372754110742467518) (.w4 14331595158268350 325180811043613289 382071028639402262 117446166573819561)))) (.seq (.seq (.seq (.w4 228069478951489502 144330260865421306 165722814234825338 146306654471917614) (.w4 164315503902003258 162909026665173098 161360081068167294 160093486621462690)) (.seq (.w4 159108358561665222 153062066809409770 155449252512338282 154604853331822290) (.w4 327852688646408926 378656134526473142 15833047013198622 152915973471545226))) (.seq (.seq (.w4 150382612801196262 176278233346805918 145315908597256294 143204781844926482) (.w4 172901139220861082 159390031104381258 161501183627039166 164597489977856514)) (.seq (.w4 166286404417163870 134761284178088526 372754110742467518 10454688220260798) (.seq (.w4 37225355615077794 155590028618433742 157841914437374338 160797466119967146) (.w4 180642104814539250 154464133112336878 152212543748509970 150945953596641818)))))) (.seq (.seq (.seq (.seq (.w4 150242279038718534 153479653481448798 173041881010737970 124907576790811806) (.w4 167834572473968770 117175433226555126 165869169666893706 132785899873702518)) (.seq (.w4 149685694204543898 147709373613674634 144752941463048270 149537951640653826) (.w4 306881990101280654 11473646520569262 143210404144292146 141375134364930006))) (.seq (.seq (.w4 306037931314319266 137997327266942834 283238372298657610 136025533548924714) (.w4 172619784491705174 111963662331222126 60308210709629866 173046786021066434)) (.seq (.w4 135885603544306618 135323229018328846 158833811568922370 115900029707945118) (.w4 124916179618824266 167693852126554242 132791247079936674 356288327342558466)))) (.seq (.seq (.seq (.w4 93808782820353930 110834532442638958 299003668116734534 118715342141990482) (.w4 166574476172005794 182471249786770050 293370350428557966 14287163737968354)) (.seq (.w4 167693852348583390 375985626957943458 172906319140162818 238202268561644922) (.w4 313217544662355646 382077969569484462 200765787607076461 331654984617109614))) (.seq (.seq (.w4 69034721059349606 44404402062434194 503333696504942 54403313541254734) (.w4 382035565350683474 124906829473579198 41596030604617094 173042018631880202)) (.seq (.w4 238202268646051074 167694140063289062 177825929124844194 375991575693954750) (.seq (.w4 351362681343284938 94930513595402178 62983498681226034 63545263146863814) (.w4 355838398 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2225,61964827727568742199984192),(2649,36391795068606293009168748155119337530),(1678,2843641773102133860691986826572978287528067088),(1890,179609236452285804365151767018088486532528728638488605),(1425,386154861385019945360691084235176363776236176804274181),(1458,510093261013304241999632138298),(2762,7058981729493116491253677392371717),(1886,298121418947041898395217616753639853350943),(101,4178683994220988485587121535320128),(2714,42373584720963262683899315213093183567)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 327710864608535661 134761279898983702 186276018388439998 44404402017605194) (.w4 40180567970350174 129971983227362842 229053760828542690 332353419211385438)) (.seq (.w4 39908559205369774 382042084827532130 115055660611733262 356139927341040022) (.w4 132226446031262514 313215375807942350 177825929124844474 375991575693954750))) (.seq (.seq (.w4 210860379132464370 337985169298361454 118994772972479626 264805489338420502) (.w4 11758974310358562 173042018417967174 167694139936937982 37791501154979574)) (.seq (.w4 353146697051737806 299283828947618582 356139811673933762 372748518732408718) (.w4 357265924902070718 333338972474510526 102529117897164854 39904620773313374)))) (.seq (.seq (.seq (.w4 356287820430255202 177551716942287666 134761279889937054 357300810048017342) (.w4 364301889931511529 331091884295390326 60309142702327798 74530673023715018)) (.seq (.w4 357125188543907758 115054857385355178 360643746037302322 134762409418621334) (.w4 172906872982934462 132234344420938550 313215375807942350 270538902621726606))) (.seq (.seq (.w4 357826762803057358 167692829972569654 30610749738393958 316030121174566014) (.w4 350931334600140490 121669480740497090 117169240049919882 180501332925557090)) (.seq (.w4 70160706809039494 223113156233472446 87893609082587330 70160376080435846) (.seq (.w4 61160086468529158 87756728443802402 247912897580174106 89729200677916386) (.w4 117169240049919882 180501332925557090 100560532815153798 235244260138720823)))))) (.seq (.seq (.seq (.seq (.w4 118994029884282022 96341831097716302 60869309486270726 172475911641173470) (.w4 349390828669045950 107315382347565714 117169240049782498 117870539326164230)) (.seq (.w4 351634455138076414 100559892865025814 230081984641568486 74481341375469) (.w4 309279811393229470 119700740692705602 118712554953155159 351918021794008290))) (.seq (.seq (.w4 75652187643647846 309274442508995354 65801796041638738 62981974134163122) (.w4 117174827583867586 117879120590998790 134201499588561706 102220478600915298)) (.seq (.w4 111122260876921918 173039935325280486 278879662524699658 272996176555869006) (.w4 20340189872988805 134758264844527306 15841297762291166 357828996205314970)))) (.seq (.seq (.seq (.w4 117174827570503826 117871226475981246 133349128971422506 191097197746006370) (.w4 185844650194702045 202312740306357678 230743078569576914 76354075339850354)) (.seq (.w4 116038701321489966 117455250363589738 224552781038426542 7389480522684206) (.w4 104075482193397302 776905972452018 310961338205798402 102392460678601878))) (.seq (.seq (.w4 173046755963644202 100559828258458786 63121676218862766 134060023359670198) (.w4 117875950939346230 133352350189691886 64539006934784626 90430100575562174)) (.seq (.w4 132232428884528718 62674683187112290 98877687061613490 64539453602859198) (.seq (.w4 100559828196331086 247912897614514102 272119947559898850 126462509674335974) (.w4 205269206744638150 117175433282784974 370819472996902794 364025156691365621))))))) (.seq (.seq (.seq (.seq (.seq (.w4 370776449997013914 114208830608051938 356144518724920302 133352805688610050) (.w4 117314255118867058 356288327110170314 211366339714615 294922487137763330)) (.seq (.w4 332636659524905134 94792202521216790 124915170324447554 118715651388935886) (.w4 134729536813212818 270571362790872202 74301085516246 247920182123500222))) (.seq (.seq (.w4 40462962319232174 124908612033511746 89726829930685734 117169240049782426) (.w4 356288327116590242 375983092969835782 61160491158408494 103374346004925146)) (.seq (.w4 172906009661736642 212271541228550 301957918691762366 29776628315919038) (.w4 118012196110664002 356139382009569194 117308766131653890 329399714650720902)))) (.seq (.seq (.seq (.w4 327850957740247710 121670515936138034 366526787402279266 127722812224636022) (.w4 29915291361941350 118149604999368418 63836054133083726 117174827583867586)) (.seq (.w4 94790278386748578 93952325958707646 97603305809316578 320816608867591270) (.w4 380248884716703462 362473213135886593 107174765104139854 132233738849427602))) (.seq (.seq (.w4 356281047244672718 118723545521138018 118157661216279726 127722855173793006) (.w4 115478650472178246 90426239377286430 113789835015554858 375983092910987262)) (.seq (.w4 81285951993220398 172906009661736642 126452992023401478 356137127295527266) (.seq (.w4 2332586340034731 20347744827670978 310959482669301862 375983776033217686) (.w4 356288327110167814 341397448050674990 305200421150982245 41307679306098866)))))) (.seq (.seq (.seq (.seq (.w4 11760533164860902 110411714567023158 327851602019550914 356140073564710034) (.w4 132226342900011826 313215375807942350 180358671529748366 272162592303417990)) (.seq (.w4 62982313426491149 340834094123518658 229475513547689077 107315382475628882) (.w4 327009950566418370 247912797858663586 69879201975176930 117308272436120854))) (.seq (.seq (.w4 375984295587810782 2712623308154766 204429158446343766 211130014040170) (.w4 301530341790515290 54395238972850178 40473124107522750 29772981856181126)) (.seq (.w4 131522599515914590 96908105218067842 118715251941903626 112248199639672206) (.seq (.w4 115054861873253854 117310200633040438 133358328791373514 117169235754815150) (.w4 238209673152506210 339112640155985806 20903440546465554 175292542567255266))))) (.seq (.seq (.seq (.w4 381902606039852702 132091502416036910 173042018631885470 238201671869598978) (.w4 94931033053931406 60316808372791742 370212434990796190 173047614701900914)) (.seq (.w4 62985581749015414 99863243780237758 78183615514347210 70160221425436834) (.w4 128426834451697050 375983097428518726 87021839013450814 225820466294623294))) (.seq (.seq (.w4 234859366740987250 307025632144074649 173042018655863962 347833348882238690) (.w4 37658146593118850 177682249427256654 50596370783079674 372744421173036310)) (.seq (.w4 134761279787830958 44269935328170942 117876569328123914 356284221112789438) (.seq (.w4 33571128973109147 113793425820427810 381892632832188950 20903058382459698) (.w4 33858234399270558 50596370783079674 332236054 0))))))))
def a7 : List (Nat × Nat) := [(283,145683973960761703435812943),(268,23295358739312321474089738348632217631862324527121),(17,42373584720963262573155793226072449083),(2538,19915245907274366665630019250388053710087146561595),(2107,2843643134564009972775784142217270753350639632),(1585,631425892674240827614398210187),(1634,20006612067159557102403196737931777888713529843743),(2197,1550076036640896879553674322981500507325194269),(2542,348491518001475297626480578258754400772222),(1939,2819495118246971052874573984014353),(1357,2821342389365479349629713254948528766293630993),(1996,104912968937837978198864284747481407832432716887517870276743520272),(2421,631411989510743349628853428363),(707,5172640912787380859817148258803838),(1489,77076658875823162796515467),(939,7564065884712981102656),(2181,42207431223967539693913056796455469120),(2513,21102715987605725286680421534094548406040330043416),(1668,2576034191018324550416191258347316155542519824),(2534,19767738177093822796359061455644688737893368284497086508946141811584603023582968954000215018845204765224903065616)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 372744421173045145 134761279787830958 44269935328170942 117876569328123914) (.w4 356284221112789438 211466268944803739 54684655366637158 182190028096350106)) (.seq (.w4 51867045282261606 37652893840637958 350367435733665066 493979268220038) (.w4 58198986903848014 170508893959164590 38632451332185366 117175433170722934))) (.seq (.seq (.w4 128398660752317042 41458063370692578 299283695804292374 245351590903359370) (.w4 120123116473354186 116752709824227262 57639086078760754 244260839910742398)) (.seq (.w4 116893369785196858 40745279019230950 45811596552897770 492591946734210) (.w4 168255208548794970 38633611090920746 134766760281572430 47792031962701078)))) (.seq (.seq (.seq (.w4 177686505774843034 173042018631881654 238209673393671426 307022428005410702) (.w4 220887494422598715 307727928046589246 33285878781906678 118432450030273106)) (.seq (.w4 61152923416996290 131239849033016414 238201671631579018 94931033093246638) (.w4 356280806790605246 212220007910166 289853962131674322 58029916592211266))) (.seq (.seq (.w4 119425321942056966 130539881129384398 210760008886192634 117173818229458706) (.w4 134730095165902202 20345700587874730 775252372161762 356708692911128578)) (.seq (.w4 226661339303316806 94508245034412482 61152279145548042 69460940629805046) (.seq (.w4 327578351844789718 117174827594484502 174448152160046242 307030304940690710) (.w4 182188533447986554 20909426889172878 46806590208157582 360088311421183882)))))) (.seq (.seq (.seq (.seq (.w4 350088507371367230 46806148019856350 121387357222937694 356287820355931654) (.w4 117871681969523970 54687940082508310 642190302577570 261984116746683474)) (.seq (.w4 307446465874042998 375991575693823674 327605723972704882 37939368396131845) (.w4 356146210989212262 375991575471269774 78290788916334254 241296796816444242))) (.seq (.seq (.w4 63686030695401178 129270924374117814 290702157940070854 122091315230218882) (.w4 492591946727442 38915365125038382 181904386998731842 261984103861785662)) (.seq (.w4 177822965796380790 133775047986451386 356139811604206650 375991575523300146) (.seq (.w4 307058050672826994 222861431429473133 238766764990863814 50596477868902006) (.w4 351845988107542 46514377723805710 374574008557175874 356145137321715358))))) (.seq (.seq (.seq (.w4 356284221350808834 47781642199569338 134761284185296558 10596057257808830) (.w4 4294277962727442 253401414875547230 346814747022395634 77453340903018)) (.seq (.w4 49891458996045042 122795848847401034 71430256189573210 100136919938442978) (.w4 124484166088205202 356419353866216050 372754106434389290 177549711253245090))) (.seq (.seq (.w4 47781642199569338 62985452855692974 131099364906570810 78366469471283646) (.w4 115195930208964001 309976158562879470 374011990874065694 132224019286531550)) (.seq (.w4 131099364906567422 78366469471283646 319125796379364897 33151811220475178) (.seq (.w4 45248646786125050 350225254984393330 373729626651296774 114914274557101562) (.w4 78331800498809210 173047610469714102 238201671869598978 41448339389882902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168397539573695822 182186600839450358 375991072970704658 54677620450035891) (.w4 374750205298157978 2615061736136709 78296647307428434 238201899325401498)) (.seq (.w4 177825929316607886 117175334399846846 354169863534389130 78362384910716446) (.w4 75930488512776085 116884874346696090 350373062016701890 81279105782319454))) (.seq (.seq (.w4 44263183534987906 60308880693593502 492591946729154 102814273773175386) (.w4 118713491009768278 347833885769663554 292390127176983650 117169239879133066)) (.seq (.w4 378665085351569762 41448339389879222 168397539573695822 78367070812573430) (.w4 252838778557762973 238767937406831086 238620413761750242 41448339389881486)))) (.seq (.seq (.seq (.w4 177825929300084046 373624790734799878 78465172208291277 50179212274275110) (.w4 116890333479763970 47781526380157106 177825929300084478 123922569105151343)) (.seq (.w4 134767022284672578 81278096462517182 329116474190140866 9226235250445614) (.w4 248895955644514306 259736753756897758 493962084418974 193025118497080438))) (.seq (.seq (.w4 118713490948163086 356284221350815626 47781642199569334 134761284185296558) (.w4 193059040150885310 222859421515977849 169808024150803922 41448339277809242)) (.seq (.w4 23574214503499086 384002518544713171 17808906881575594 52425651835340166) (.seq (.w4 116743264870276198 16677948795591250 634265779242394 45107750145294346) (.w4 268887181583785226 372754106396775790 177551214491798690 47781642199569338)))))) (.seq (.seq (.seq (.seq (.w4 168256793528438446 78367070812573430 120940123642472853 58201752594229074) (.w4 77655243689314 102814282213556234 347833881474434346 292390127176983650)) (.seq (.w4 173042018632017802 47785799858202978 375985626957943470 9640537289562303) (.w4 33153108112377470 75373585892576622 227511291871566866 350227879335365406))) (.seq (.seq (.w4 87190187665463850 63122878880483326 329821974066955954 118722948483196042) (.w4 134757410074071858 121107003257328574 255791984989742995 49758147468008018)) (.seq (.w4 44404217337414150 351863129965426 45107750256836622 268887181583785226) (.seq (.w4 120686092291614610 374156172976785586 113797634665293706 307030386788473458) (.w4 41448339389879222 167975309928760654 375985626957943470 105066515874223163))))) (.seq (.seq (.seq (.w4 63686443005577478 102390064096020162 39909693308210478 172906877485915414) (.w4 37658752487330614 222438806721177975 62990070108980930 222473179245250322)) (.seq (.w4 57359956137149369 269449903811395598 89445462156191374 177684551646643986) (.w4 168253125508793390 120404771891777270 16121706438561278 47781796817077774))) (.seq (.seq (.w4 352619775358632530 81982200512056490 207247679128279910 45106375802291590) (.w4 279578755142720986 280005185322156374 37507900040089018 290697149816572846)) (.seq (.w4 373452115838312662 372748514608090622 177686497435785842 132224328489829422) (.seq (.w4 126176585127236270 356282511718811390 382457965727951294 21184558997900782) (.w4 382500735848748046 0 0 0))))))))
def a8 : List (Nat × Nat) := [(2534,12755855459066486323136844589249669547550020146043558757130250),(2307,2297255820223718139143981923194064086581501983),(2327,34231779280658337673853137872847847488),(2181,5152274319331975060281125134925888),(2658,2832521337540462302475481556792967094214057989),(353,911196409186092210183895384109),(2662,23204014886966178486499726354720513227237219475487),(1294,23203635748448307544696917405956479630080007725072),(1580,345766766378170677733838764887165310738571),(387,39879436336447669681832283480839807021),(2653,23203635748448307544696917405956479630080007946256),(2717,422458170856665249868424214318957995103048328848960623884144632648018986585661470)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261992835760989853 173042018632017802 177686497306680410 375985626957943470) (.w4 60309581032893047 36240403922360958 255369630872700202 168257089890357938)) (.seq (.w4 49722801117925110 52010746387039634 308990914473300694 261568995470540814) (.w4 123640591719276010 81840793307521662 255379616679136754 126174833002881082))) (.seq (.seq (.w4 372746813801043002 378665085351562402 37652700696617494 168255702495069338) (.w4 375985626957943474 309977726225912891 63123158036191354 76216039640574327)) (.seq (.w4 201327822564558842 125471089454815394 50175502523762054 74210640864894) (.w4 116883469774554726 368388598728564342 373450771731912930 12597931593895318)))) (.seq (.seq (.seq (.w4 356988131898887370 637186357133422 383443120399912106 343056465085276234) (.w4 182188164062059782 167693843575542450 37648543047421686 356141632549884862)) (.seq (.w4 375986795410690870 182223898501651058 350935500718410161 58060361362019190) (.w4 313360141753982290 378941830565567446 76634034250385654 236792849291085522))) (.seq (.seq (.w4 122936513496418114 40329835505061130 132934535760257738 181766054737939598) (.w4 348965910387823654 324189150472907242 124628395430972046 350087231808673970)) (.seq (.w4 172905863618168594 307026100185273142 121388005743201962 117174827588198530) (.seq (.w4 131249182019627362 276875718829741114 11340790443878826 43981996382950742) (.w4 73579240031214 47931025690529478 131247601367974834 41732696410102386)))))) (.seq (.seq (.seq (.seq (.w4 356140069289004410 132234344662109442 356673874565080974 352452742041110034) (.w4 127444785844782810 170932012833901758 267198121188463534 272543620250412130)) (.seq (.w4 192042756265673950 124625354705408818 117174827743251834 303926637053290850) (.w4 356281012780729506 43981704245608822 10774275501917586 39242049173782550))) (.seq (.seq (.w4 95500451201623349 65937521248110258 240451195112855398 133067318955540578) (.w4 124633931896005254 41738034874493722 132084630646883234 292808049233430290)) (.seq (.w4 372746813801041414 375985760308235950 47365803587830875 256888740452438770) (.seq (.w4 318424595436868598 347699049654166363 71295033446440834 66641088435395274) (.w4 60308863532599294 172906048532711106 88738690887780630 301359634951375646))))) (.seq (.seq (.seq (.w4 335204010716105830 243268706462144041 130544764434058382 78745792585337338) (.w4 356138922353300470 375982143672616098 356280656296872038 179803138869990391)) (.seq (.w4 127438107091075890 134756791678082450 179941200598342182 132089402350177590) (.w4 43991840663609474 375983672911136146 35403116926928406 168960506883145730))) (.seq (.seq (.w4 117167994216448930 103802600524851086 29914311117081858 329827007835866418) (.w4 60589329219396906 117451865807456078 55952615697749526 321374258721390594)) (.seq (.w4 323065402102449242 41732696410098850 117174827743251834 32725501514557794) (.seq (.w4 356282511724323838 41739551254414427 389245191622034338 54824890651975237) (.w4 192188918238614206 288300747076339090 39196028324349266 126313169558635426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117174832097203258 132234344420944226 24136614747345979 4719905169675554) (.w4 57352272666762602 256643612725542930 2604659533094982 177827239098516050)) (.seq (.w4 168397556669547854 262546890750858435 186981223020693014 177823274717482742) (.w4 182188726968984670 238209673393678218 318529681552254862 62990709977320750))) (.seq (.seq (.w4 38922765427057503 134615427037200634 318563250095202374 177686497496993446) (.w4 134765265576985758 133218901493224382 123471959601647126 232720318362229074)) (.seq (.w4 29625243668645570 38352415171611486 292390127176981886 37658653517091634) (.w4 364865763322823838 117169076666045090 177825929238482674 356141632549890494)))) (.seq (.seq (.seq (.w4 232153772419557262 66077597255148426 45952647521568030 16405961416704602) (.w4 46521322699949594 177551716891690310 42011409471968186 167840589683165286)) (.seq (.w4 177825929124319918 62984070082399490 356284221128255934 61724148649791150) (.w4 123506915054127490 132515213917492714 55004046506397402 243409031893159561))) (.seq (.seq (.w4 377529010553815758 232714786404901606 118856337458276394 238769062644616334) (.w4 49754320694742766 41589077059900210 75649958430053030 125329789373057498)) (.seq (.w4 167693852165089410 177689937544023298 44269209444488118 23293430860154266) (.seq (.w4 44824892236301586 122091714660081114 356141641099845934 356281017308221102) (.w4 21182381647234587 352590060742185914 128010514642044634 356143298946734890)))))) (.seq (.seq (.seq (.seq (.w4 132224019336991538 62987295395742878 375991072971360018 241301744783629099) (.w4 331509174699101146 93381172564133570 85927136592726626 329785742816118886)) (.seq (.w4 324621245412346046 123497496324017402 244676227452307850 14145794875266022) (.w4 70375227851182 45107733006843914 81840792990457306 62981295548993114))) (.seq (.seq (.w4 88744106884794470 168256789417102826 290275177978204830 177692553219346166) (.w4 133775017927578550 356280995814906482 15840790993077419 327567786239525458)) (.seq (.w4 126880268314152694 182188722512269002 238209673378210326 370184149414651790) (.seq (.w4 381902794849457214 90992067045036894 85500564938205467 116745700188954762) (.w4 107456575131423498 124493696895485674 75229485529895738 127298941621575586))))) (.seq (.seq (.seq (.w4 110410657814351266 197386343963756974 8656599197751750 60870804154287338) (.w4 351845868968578 46516864585236494 38633610968368454 261984052501873742)) (.seq (.w4 117169239879131254 307026100185278818 41589076878234550 121247268338078382) (.w4 177825929246484366 373212108874524554 242673906087959173 320426191984468882))) (.seq (.seq (.w4 206400445225043349 71428160246320374 372754106637162386 65798574827834530) (.w4 62989485760645110 173329691246529910 16825724773831482 49891446116654138)) (.seq (.w4 115200908021662950 320392931708053622 60870872907843306 47500321840374922) (.seq (.w4 113797634887847214 121247289749476282 238905685446297782 37648547463499510) (.w4 298421934 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1857,2821364170926124906644005290547450172962594874),(2226,856080334945508590766214134416394847728353657630963370757029680635930),(2534,190077058360959055446772481255529446228698116925939722),(1778,3612894967837611079740413066124531297453408318),(2262,151398472093615659056334756115503174755801769868631436647851204639),(2381,2654067743400634193533232935702763484921028624),(2026,1138981309371547054281975898257),(2765,1557195070534367651233748051899008024684979858022573793290),(2263,190087289887230879626030987929443511321394393805471841),(2327,2832491400669123477979861334334078593228611642),(610,1569461779692365853365142408186304614182205708264002388032),(2181,628935807200749217766246973504),(2630,2843643134397856473302669768847825103837847598),(2651,89690344294461665365174623050226837477023767565891437837842595871),(1697,316941969976580762537694568453),(2276,7040516016615208020702805390207459915878471737826059755864736787366928400)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 375991073149357709 116321830049981331 100135661481697602 30789888414125386) (.w4 115197588052322909 30755180844352354 16677948795591250 45106375796523886)) (.seq (.w4 66641389320478170 124484424010368690 78472448017111686 131098892485592850) (.w4 113797132157914694 167689986573279766 177825929246479014 373204670199703998))) (.seq (.seq (.w4 365400500700784453 227926559387490678 60308395423499970 85640645293181090) (.w4 128426697011562998 177825929299961670 172907659007830462 60597274075697974)) (.seq (.w4 349805503467822098 234822640435140882 333769749147356530 172906877316704870) (.w4 375985626957947182 353784142370383754 123363773409336009 241298303433150002)))) (.seq (.seq (.seq (.w4 241016678124195230 252845581860179390 225822519432128214 68295240326252306) (.w4 127017900455298778 181768004643655066 252837575829001255 85642483579161946)) (.seq (.w4 120123125034983818 68755801534303602 60308863532600430 327717285723571906) (.w4 49754243444582214 44270815853876714 70388293895582 47500321807073290))) (.seq (.seq (.w4 38633610968370478 172904927483069518 177551214491806050 168252936526697402) (.w4 375985626957947182 377222449761560458 62287924470679950 212304500605135306)) (.seq (.w4 77057290315967262 61856993098013302 310259613514270450 302094876384234346) (.seq (.w4 329124682080389302 62983498868264398 84092592841230858 181767978905832034) (.w4 352338168351892582 302131800322937654 499472526679169 112802821407706782)))))) (.seq (.seq (.seq (.seq (.w4 329125777223255746 30477764500325890 11473848585621086 350088524564339318) (.w4 119848844325625554 356145334803043258 41593354625686150 117879202230240302)) (.seq (.w4 81841609053775686 352338168347952914 203973025570165558 124345348501342390) (.w4 342910864636872466 94234909252455966 5280136213364858 60872084114178374))) (.seq (.seq (.w4 329124630307603542 206395149539284114 5848523595122054 336997313925815786) (.w4 70383776892154 302094360973346026 177687674318038926 238912755176247970)) (.seq (.w4 37648547463499510 90425758618816174 84093172644907286 97752190957325426) (.seq (.w4 375985481131689674 84136629174473522 56366792271666081 373869148676105526) (.w4 119557872995600574 210620087582663786 180639132657845574 61153421649585254))))) (.seq (.seq (.seq (.w4 172906877238454046 168397827324973878 134763436138897710 37648547648050110) (.w4 353747274368880302 349526902063794519 172899442665924294 222129600115452426)) (.seq (.w4 127019493828133730 286478512877407826 89722998598862846 129128073724364902) (.w4 87301170963752846 95074854500109234 286473015427142518 69315135214129974))) (.seq (.seq (.w4 57915182900816318 30477764441742850 213290302979247430 177691947530389934) (.w4 373915195017989698 265367885158878777 329124621755814958 373870995453446870)) (.seq (.w4 122520726125482786 238340274422746386 167975614970139442 75649138091298070) (.seq (.w4 238905668283598770 41599401979743990 356137642479387694 356280892441431726) (.w4 116047964526978886 643603267651250 117728251227996162 87752562362884398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134766940723023298 37648547648050110 117772966210637486 232150028471176601) (.w4 16677948828752686 351863167583466 265361910873260898 40184145709833690)) (.seq (.w4 87760482071151922 128426739926501298 168257090056685910 375985626957945478) (.w4 337985113442157726 307030219282386198 84131110363535986 238313642498532345))) (.seq (.seq (.w4 270287706008387842 56646841211094118 36241554718393910 41589076878237046) (.w4 296291191211361586 121107286749151558 260016132778139879 352357220424474)) (.seq (.w4 49891454654414854 269865476139713770 120832177028669662 168257089834648418) (.w4 238905556642501298 40181981037135006 356287820464590218 120832177057995383)))) (.seq (.seq (.seq (.w4 265361915154333710 40187826496806362 63130652803138866 120686092196055562) (.w4 353747274238724438 307030206399850862 168252936526697402 375985626957947182)) (.seq (.w4 285321462571018122 232150234666862974 44269226618326338 71015252692578) (.w4 224125358619033610 38633610976363818 372752160947641726 167689986573277810))) (.seq (.seq (.w4 134765003593552550 177545764306621374 353789734394597038 127299074762016581) (.w4 329118157739198146 134767013625535382 356280651944498110 130360666015607230)) (.seq (.w4 116462868198261362 129550857365956390 116041944212637402 238762671752940866) (.seq (.w4 351845890327962 269443298035040270 122795754328366554 37654547714347826) (.w4 290275109306045090 177545764122070774 124486008623271598 117175433170723454)))))) (.seq (.seq (.seq (.seq (.w4 45918203289216906 46099733081948626 169804957283845370 177688163769195138) (.w4 177825929006875694 16403855788704070 360066677935406 44404028343517198)) (.seq (.w4 356138810812859622 177544376903870818 177825929124975278 356280652215298494) (.w4 60872380556544371 173046751660676150 210896992568122871 104359250749498650))) (.seq (.seq (.w4 173044977695918734 177825929124975546 22870621635772895 129549762142213226) (.w4 167975314432403338 78745895663604843 60316229647143798 173038943170397898)) (.seq (.w4 254279752958387499 122793808633856273 130398894647745594 16821696913803514) (.seq (.w4 269441936510617010 118853352272764266 62981295548991858 124485364325746450) (.w4 121256141728195198 134765003593551106 177545764306621374 85121869124275886))))) (.seq (.seq (.seq (.w4 177689314745057757 16858741047235250 85535817798068001 334745956543308957) (.w4 183877276107606006 270994013222666566 51158590374611490 268880339450004118)) (.seq (.w4 85079443272566086 378664526899907358 62990821549089406 172899704678583986) (.w4 307029703778700546 373174309022532766 177692553219346166 353789729891095478))) (.seq (.seq (.w4 93527768543989169 122484507961919178 129130556252037038 232154203186073026) (.w4 116038705582771522 29625252036287106 46520579745579854 265643188274922822)) (.seq (.w4 372748518843686166 41589077044566642 134765003626713758 177545764306621374) (.seq (.w4 122203032988749486 218469995059830 60876903076005718 46514845870785114) (.w4 16825704339801414 238209574565123966 168257085553190798 9243))))))))
def a10 : List (Nat × Nat) := [(1714,990413995997795408569808593038),(1668,4460492078397505286085567563793999385652953112),(1604,4460428104481614658090477917114602732965396504),(2278,4460421297670532349206715112793331147791892504),(2481,23295503694158105785428627732260907094509190594705),(2302,5172640908858298136575312345292939),(836,1544909668406078553377675950199796090234262584580871806981),(2105,1336485787034200086435868613403410399955010003291368316944),(2651,2297255820223718213420685478600975579473100831),(2027,344406965935626418761205345824858901282840),(597,153417482765823886496181209329405198301207395501039632),(1693,2157933331322939732586429656473239897771294287682550882329),(1917,347130056084776116237245857108802438742116),(1306,506391341313151497008036004346514486255621),(2378,8377266592201515232804166966829195),(1806,8356979220861965124393917821845532),(119,347130056084746404466897505459420703572047),(607,68625817295875255243667594034755543064),(2513,2297255820224123896284147699426417550509326367),(1794,1563298869165983609782116604550457175902809914111546351632),(2310,2339511389332190604006220653848883423275789620597908639012147785681742657775743337192896693984768815911895045)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 310683432538410741 90434704792161558 180648040368507158 44128476345181211) (.w4 260155104798377814 36240403921699418 118713521022507926 168262540260354402)) (.seq (.w4 375985626957946938 356140249570284474 229194763470474518 184298547828562374) (.w4 110981738386621674 95071358175608842 234828705161348354 181772389849434214))) (.seq (.seq (.w4 112107530870789134 63685579708369626 172898764289149206 356284221109637942) (.w4 168393674015051086 177686505865289786 310679927665398710 117175433296153878)) (.seq (.w4 238342674289371018 213956164519142 21188931301215770 248473141660689546) (.w4 372746860758238506 88737295109659250 117167556380265922 177825929238482518)))) (.seq (.seq (.seq (.w4 132228288576563646 206507202285348746 61724278861796170 116041703547013506) (.w4 172897527232796394 22836181240711270 128145118864933490 71990594899746954)) (.seq (.w4 329117367502179902 167834877591625206 177825929124975270 356280733583477210) (.w4 268880339450004118 25271971006491070 90148634118917694 219202033403366970))) (.seq (.seq (.w4 93803745853643358 110834132979222202 118856444705708290 37650935646848394) (.w4 100137431012148990 290275010470284738 177545764122070774 81241785568942)) (.seq (.w4 45106375802291450 128107822765252058 336011210960601842 346147767729195374) (.seq (.w4 128991562418687190 122512333869357686 216113788636824970 167971461549988466) (.w4 310681787345736370 50455740451720470 633501275717642 71762475156746)))))) (.seq (.seq (.seq (.seq (.w4 112670480769287418 177825929238482518 356140249570284474 229016601916024718) (.w4 65515149973194746 85640645094221606 116038705659845214 62985302738151306)) (.seq (.w4 172230209422174654 61718648159668037 127025970695440770 243692310557559782) (.w4 225676189723331898 173042018631881502 134761271309178878 123921667100447678))) (.seq (.seq (.w4 352400024086414 44824892202747138 268880343745102226 109952536204224958) (.w4 107175001353946802 116890719875304326 44969366309248534 331649413986063334)) (.seq (.w4 123923299222621314 310689561468667818 117169235658345750 41597297611971186) (.w4 373174309022536370 177692553219346166 353754545519006646 207949176248376331)))) (.seq (.seq (.seq (.w4 356562105623186774 116038705653550442 29766882877840002 47500322015350006) (.w4 261990941359934766 372746813801177206 167975309844349998 177825929238483630)) (.seq (.w4 132228288576563646 238346651696867210 213955984430870 21188931301215586) (.w4 248473141660689546 224267895715333418 378664526895972830 112671240837866110))) (.seq (.seq (.w4 252557105901668874 172907392820651846 356284221350808834 168257089890361878) (.w4 375985626957947182 374830505165006730 23011097129714598 127305766384239238)) (.seq (.w4 121249385750793634 167975314432399986 38922765349101782 134765016355766522) (.seq (.w4 356141637029532606 338410537783104438 124345301256315090 349277377322460999) (.w4 127158822879825309 337984516736100038 353780783512099442 116181449077105821))))))) (.seq (.seq (.seq (.seq (.seq (.w4 324614987610261170 295621209638116158 125189760549980662 219314988033183394) (.w4 120263862544049554 374865095747505546 295768952298214050 177540610265777310)) (.seq (.w4 38922838434588038 177825929238872082 238209673378206650 374893111867418510) (.w4 52858366537572405 49751387202852186 115197278682420550 232429501765059670))) (.seq (.seq (.w4 360066476610690 292390067044029142 44544619839036122 256362206294770730) (.w4 168403792967696978 37648547423392430 372754106489312190 132233743241390526)) (.seq (.w4 323770651818041878 323073588552601046 356280982707447690 382710297206392574) (.w4 325035069846792782 117449490820696662 115624374533690958 372748518903195530)))) (.seq (.seq (.seq (.w4 87893999682791870 215408983575726190 61153559065200814 237497357102548666) (.w4 127440297581676930 375983247485900522 87893999682784942 356280982669037202)) (.seq (.w4 111827473282668267 110128950857763454 105774248129432646 111822211797419706) (.w4 172906319148688786 89723522699825974 107456510562471242 70916368665535))) (.seq (.seq (.w4 381053611172105434 206403370156229962 75931102745397194 20906786603078454) (.w4 119708102384100338 89723587047918662 307029703679872658 224799253075268254)) (.seq (.w4 377388105622818010 70169481566169678 173047610510085398 107456446167591358) (.seq (.w4 167975309889178754 50315367934367991 118014459547818190 124626668944039218) (.w4 224839693582411470 238204497725423942 292808049234084434 132234344662109442)))))) (.seq (.seq (.seq (.seq (.w4 107456446167590794 132086137962040450 168261037131760798 320249415590254315) (.w4 39619284691522802 8233398619407370 87053899906616510 11340017240446458)) (.seq (.w4 349525355628136642 118011440207833230 118854228504942550 356141331892999914) (.w4 375983672731439922 119700891134007922 112663638738930114 41591958758033910))) (.seq (.seq (.w4 130505136006702990 124633717030323110 93949272207460702 105626734263469754) (.w4 112381725639379694 241718476849351786 333770633967637558 70169481672337894)) (.seq (.w4 174447713939950358 110555080384516918 112663041746995702 168509802501704686) (.seq (.w4 50173840421492054 74326564340718 41310436654258034 114777518468957094) (.w4 118996203088451710 78893186971403962 124626458400721798 378664870721562318))))) (.seq (.seq (.seq (.w4 307727927966247702 112663638828191478 132084871084970802 121390089065005650) (.w4 375991575471267970 132232239819728782 775607935149962 304629877712691098)) (.seq (.w4 115761843483514726 86486800914391258 87479887792777802 61433925947034730) (.w4 309140134589302458 20902255224884230 292808049003005234 87761298059234562))) (.seq (.seq (.w4 356139871716183510 167699590207318370 218927227583959730 84939056811837862) (.w4 14989931944808130 116466347120335366 295904458446282502 60308855183444250)) (.seq (.w4 216107539678169510 75647828087081462 375983775974231418 119846765396167102) (.seq (.w4 132086168290404234 319517970915593874 11473857033869902 210757225747390690) (.w4 380908651766682402 354789882 0 0))))))))
def a11 : List (Nat × Nat) := [(2481,23295503694158105785428627732260907094509190520971),(295,34231779280658337673853121379032367135),(2300,347122246038637895604304420225082913718318),(785,153845256427482659530801342),(751,23295503694158105785428627732260907095608769323072),(1466,344399987103270383362608955842327455678495),(617,1332100559335773368577743364235),(2022,190832472889601957699668954299128787519737382167633925),(2706,11115289696539131994427324637980908426394933584370406167531066245032706094828889460080182111398816807359267040617636267548688)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94227160886880841 61433754121996890 335590746515769018 89725472539353682) (.w4 69316917494743634 288163810682808766 132093508374039886 222121817882955410)) (.seq (.w4 132930515592348038 132084871054694494 127448664244421938 32871426106435470) (.w4 196542481616146046 222157877287125318 118012273165143278 71430050000216282))) (.seq (.seq (.w4 93099882280854538 177402479633434290 87758510686413354 288163810671527858) (.w4 323767229956296390 113791535824833014 132091502404245502 356145150075668222)) (.seq (.w4 356280987240434946 379895547439285406 111123875843475646 94930711162853594) (.w4 119841443976778590 199185562698321026 36381849811621106 8379088205065010)))) (.seq (.seq (.seq (.w4 188694133482660930 287174847175008877 130537772133457498 117169240046770890) (.w4 63686211112864930 177129684710392130 71788571830063 62285076957301978)) (.seq (.w4 21184576308977254 178254798751210058 81277808813870838 119558353987372886) (.w4 234120443580458142 337989717808453862 124623391891991050 70441967032016594))) (.seq (.seq (.w4 352338799680358090 173042018601077258 62983683425504418 117174827743251834) (.w4 116612483230673250 41591958740739058 278838299794810766 288449549666320706)) (.seq (.w4 309974865817174018 118434223836174374 110701513101349750 61433754134317694) (.seq (.w4 72130168314595018 124625354548254642 62990898905554678 115900974638901694) (.w4 356136697497190994 375385444974269278 20336590979271982 110694147188662398)))))) (.seq (.seq (.seq (.seq (.w4 117174827580328938 132085571055856062 111822360946255758 274091814168628550) (.w4 117591327980725454 17944032097934754 117169235754948646 20903174535580834)) (.seq (.w4 331553894134251970 122936053718785081 275362901104200406 119700809567505678) (.w4 183422560307448606 318140676653786134 210621414675127210 17949671232441958))) (.seq (.seq (.w4 46521885306978734 88738042586008882 167978702945847398 121388005827352574) (.w4 356288327101522050 32444026207152574 375388494639727042 187259262253600046)) (.seq (.w4 35547676963569710 70388073562626 379363966521901062 307727953736048766) (.w4 110700349151579894 70439750754697666 307026100185273138 292808048991211178)))) (.seq (.seq (.seq (.w4 132234245639841674 323778066005305230 132930000397961171 269584392014469286) (.w4 18653268562608150 330668405045012966 236935094330134118 69457002341673518)) (.seq (.w4 380774713052039270 172901328166259338 46797137097854114 81841609119040338) (.w4 93522262245050130 61153705111653110 121390114834163486 372746813801046146))) (.seq (.seq (.w4 375985481135361710 102255889481370359 65937521248110258 115760168392922374) (.w4 280425121547095510 321796269288654226 327851567839253234 62983498681092854)) (.seq (.w4 90427897187730738 61153421604489494 121390114834163486 372746813801046146) (.seq (.w4 375985481135361710 187111880314096375 376684533988398334 117456147947128718) (.w4 342345828123746834 81137633846953650 330674246015063154 88457044115263078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 309141487700740082 124625354548251418 117870543807652438 62983498681095006) (.w4 90427897187732722 72130000803399958 352338168360537026 356145150075675614)) (.seq (.w4 173047614989733122 41312604361435582 134764505264628310 118993548734537323) (.w4 331796808919230310 118717274795869702 116604481692575626 134761580713152198))) (.seq (.seq (.w4 43426054935390654 168542924277482686 354876403784029762 352923951892022) (.w4 331796486690111490 46798872148774146 356147087116796754 331835287300412362)) (.seq (.w4 35964177121743777 223703962170228750 6686256960705870 180646691846685846) (.w4 178108731151950950 108723130787892982 90434588775877338 113791540158604254)))) (.seq (.seq (.seq (.w4 292808049055572502 46806689230425346 70443173841276590 323777460707984542) (.w4 118713727381834771 71243018610814 20900507025482690 323768741716495378)) (.seq (.w4 117174832097199262 123041019554376126 8236658509679550 124770352585313562) (.w4 117879202432362190 633587169304694 89723428304784454 177692454391851450))) (.seq (.seq (.w4 298859765383107230 356147688453902070 112664012519968442 223818458813899422) (.w4 63693675714382962 128707192945576214 215295094932968246 2604126957147413)) (.seq (.w4 116607578299630162 121532243881436878 375985626957947182 356284221127206794) (.seq (.w4 84938516864607951 217797394527358674 81983343239040554 98449122549634990) (.w4 86909361222911990 117868576468445706 50180909927433614 16116751026162110)))))) (.seq (.seq (.seq (.seq (.w4 253125501876240386 48062490351050046 117167968757811702 62985448725621090) (.w4 177825929246477694 133631673620172474 356284221289604814 375878682478445726)) (.seq (.w4 117871574329402429 375843021273507990 298859765552320214 177545764122070774) (.w4 356137483736387258 132233743241390526 62990708735189526 294079844695608762))) (.seq (.seq (.w4 351845915492554 38633610976362510 372752160947635278 126041894992940790) (.w4 290457860051642254 70465725079041 47500553966650934 350088275441163638)) (.seq (.w4 177684551636027134 375985626957939758 356137642476768766 298902113721975950) (.seq (.w4 40047265334239121 50172933926093006 179229567504031818 21612071655904222) (.w4 41026204347075934 324051934599782462 113797634887847410 134761284185293870))))) (.seq (.seq (.seq (.w4 126041894944969662 115201873310361486 349250404717759046 295763699501697474) (.w4 292385729131521414 295482031147123794 290415344462667846 172906872976646294)) (.seq (.w4 37652700648776214 134763414536130222 356278221051990974 29774084734691774) (.w4 277611527041524350 63685579731176562 173038664258881814 177689937536683266))) (.seq (.seq (.w4 177551815730990838 356280785361505798 378664526799604323 179236031399922966) (.w4 93523735376767690 307024107331455498 167975309840682498 177689941983956498)) (.seq (.w4 177551815730990838 238204875691200006 93566118132656010 269867404641900801) (.seq (.w4 112135650068991106 110137149993716781 93241427212699314 125469972766594142) (.w4 112100160518822606 170888694 0 0))))))))
def a12 : List (Nat × Nat) := [(1590,381650603043532720465930904908844714199889592842281006),(1340,19914320307914410948466054848621611325349823594501),(1981,240178201048302214110452621317),(786,12806838589570259748068424182482193641793493435729883462623248),(2355,7040529501936732787899418445687405392799508541887011963547661886585954309),(1946,14433878744679307214111230231842889389360652984324),(2483,347130055273407924918111168048212142981151),(295,510093261013304258493380296735),(2063,510093261013304258493380296762),(664,510093261013304258493380296750),(796,1563334790318924761474237077223872676799572582193234231396),(1303,761640789359519663350400067339284064451050447203085389554844198868021746991633642531548868284478343211631972566771802142)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 29627549936981085 205416678733712630 261990606426546814 120407383275015474) (.w4 360641280661331062 126737546472393950 167975331550928954 177822965566214814)) (.seq (.w4 126177835002565562 356145583793049094 238209673155646258 250557284312622990) (.w4 12315189786379386 63122685641166198 128567696413238218 113797132376673974))) (.seq (.seq (.w4 375985626957947414 129382040550704174 379504781419284854 115056369295631306) (.w4 33538354933466878 350368711167124046 129271302250636834 47500051330833010)) (.seq (.w4 43805813534295318 41453643623236694 131945275995785602 322370798690571866) (.w4 218498491910916614 58202238117815146 8655572461225094 70388118652138)))) (.seq (.seq (.seq (.w4 47500321807073290 38774357046133842 117174827742862614 356284221109643618) (.w4 168397539616033990 132224019379195638 375982122245492042 7151531003152466)) (.seq (.w4 184166589377094765 81419765968734022 333338607390754650 90285596656866906) (.w4 63545263168883910 73960636391130855 327850957740247874 41026874203251522))) (.seq (.seq (.w4 74944651733568790 375985480964572926 307022342314728050 308990178966741278) (.w4 41457672514638606 294072251195001350 44262973065332342 492591989327262)) (.seq (.w4 38774357054653738 117174827742862614 356284221109643618 134761284185296070) (.seq (.w4 132224019563746238 327853492019823895 102248441818192058 69737820281046714) (.w4 71671600018164230 69179418650807398 209913758592861954 634678058362786)))))) (.seq (.seq (.seq (.seq (.w4 121106066891284554 356138969536204454 238209673207681842 37656647713367950) (.w4 71671836291305134 63127706651528294 356987045272423626 290834039055122542)) (.seq (.w4 21604662687369150 41591610863849026 298293323507633430 238209673207555978) (.w4 37656647713367950 116749152194760366 12315189589648922 383020873570518714))) (.seq (.seq (.w4 107455466862348030 131098931120513994 375983672953998918 115063769551803518) (.w4 324059725684712987 375982122300281650 329117878650837747 348686089074709366)) (.seq (.w4 242705718151285742 375982122208921358 115063769551803518 60871159740861570) (.w4 329116542876195138 115194010138250702 3871468683731062 290558014621286418)))) (.seq (.seq (.seq (.w4 324058432954499686 177825929299961738 41626550337481150 332775631708038749) (.w4 12599602552442266 38920321746275530 189511903620956270 107461939422237670)) (.seq (.w4 128423617466665410 112667736073506150 7110900498507290 172906877485911370) (.w4 134765514678539062 132224019563746238 269443027730202827 47791306188980238))) (.seq (.seq (.w4 322363243732468890 238201671854131718 168261036907112334 37652704951734962) (.w4 114217574990155438 343435763337070334 369647028403639014 358110136503305334)) (.seq (.w4 128424223219583474 114209577874820694 238201671631579018 177549711138563982) (.seq (.w4 134761284185297850 132224019563746238 346813462985244874 127864116534641998) (.w4 213713417344197074 116744385959498626 58196538652564050 351858768806406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 268881456183444742 328131715511289546 97470715980620614 383018923637672362) (.w4 356287820251203766 216105886011822898 167975309971100598 64249418821340918)) (.seq (.w4 494124472183230 47781805721329830 356140240927788706 494124256831374) (.w4 47781805721329830 317718563017002582 45813649532979610 372754106601636870))) (.seq (.seq (.w4 307022866300738162 375985626957943470 21611538050678986 62983825050501470) (.w4 131101010119952130 113797132376673862 382042083730631102 172906757195368138)) (.seq (.w4 62983537280750390 270252561169721790 55943153771686150 265361983895837602) (.w4 118159122649908070 348827556808827034 45813993211757874 114210393868011278)))) (.seq (.seq (.seq (.w4 113789835056588682 134761279899112374 184578365231928254 54152260112289102) (.w4 327857804029666413 99159664765376626 383018923637672658 78466464941675354)) (.seq (.w4 173042018365154250 284330205530623138 244118835357621166 12314751458149490) (.w4 271271528132313094 294079857515103638 46800680390693862 121108630986760258))) (.seq (.seq (.w4 238201671869605770 168397539615909774 37658752305794806 249325137885892270) (.w4 40047265352720626 211482048922706 50321930637082626 179238166025536914)) (.seq (.w4 290553972952994782 173462637452657254 184578321982499462 356136431456816462) (.seq (.w4 356284221109643618 168257085715975366 375985626957943474 191719861604779054) (.w4 73398579724881146 383864585640287470 60871160683890742 115203326117874390)))))) (.seq (.seq (.seq (.seq (.w4 353383513008802 62981965467157762 131100670568105918 238209574423301814) (.w4 177549711138563982 48072858162107054 295763428855323774 634506528359566)) (.seq (.w4 177686505865289798 356140249411561918 73960636391137567 327850957740247874) (.w4 62983537335804738 127124223423875154 279578763874867906 184613588151238998))) (.seq (.seq (.w4 229060404967573493 66222621236594606 115058173408249546 177825929124844470) (.w4 292383384150934574 63545263121171538 169805631853991039 116885230764101238)) (.seq (.w4 184581237299318438 50455908203959002 54543982314717194 238209574356455078) (.seq (.w4 37652413054396302 44551246956791126 292383384316611862 134765016355767378) (.w4 7118717332558782 169844067587657390 226941757728688553 33006628361414778))))) (.seq (.seq (.seq (.w4 119561695469048586 120552265520711126 121811966414104594 226519948993176382) (.w4 61152949186792138 246793358771031210 118864528092237002 353383636993414)) (.seq (.w4 268887194259750926 54538510549322178 169803505697623434 372746813630390558) (.w4 307022342314728050 115898470721065910 256635447863355402 5981611732042794))) (.seq (.seq (.w4 41034003839134218 290693301561532534 375985622703083254 37552593556668618) (.w4 129551394286540429 116742672236880010 61714808367684178 190210248241386710)) (.seq (.w4 173745714453350122 122803910612685638 270005238889778378 110410937236659438) (.seq (.w4 60308210694293934 181913247787452098 348828505833411646 69738704746252046) (.w4 131101009932651038 100116834 0 0))))))))
def a13 : List (Nat × Nat) := [(2181,62267243776038117491867712),(441,23112537222008987560752154604990048155934603173934),(240,344403642743959837567093291959655911907467),(2438,190836766061818800127191083810304614750525858760835118),(1724,2843689412799757720935514176658976202660896814),(1717,2843689412799757720935514065919957264237019182),(257,23020948043781945085604320564658936550330714144773),(325,2843625439548521655651183075407648590976901166),(384,190836674717966466945778978489607402316949285576851502),(1232,5172524542192189343445781824397451),(50,34231779280658336566908855471399452718),(718,345764107597630843380049177564871887249502),(266,42207167550165299953046326905047351354),(763,6019601816848746425808306778824177777977146310796308066205840473581197715887336114148896387959150253438121388384708515526383449839599626)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 356284221109636077 167694135762554054 37652417220121254 295338257161070602) (.w4 292383384316611862 134765016355767378 7118717332558782 107489401671847598)) (.seq (.w4 130815922817925541 123363763894685234 260583699595861770 74943900142736310) (.w4 295630731620817459 60872380580436530 348682476951643274 167976787339323066))) (.seq (.seq (.w4 41030404672262830 66218927507581450 115055184111011530 172897192275283222) (.w4 127164848578012855 12041587321150146 177551214512643578 38915382296646318)) (.seq (.w4 356141636950097938 332354986874412271 260579254357924206 61152459797237410) (.w4 62982313168282882 295338257338143538 292383384316611862 134765016355767378)))) (.seq (.seq (.seq (.w4 7118717332558782 107462029845270190 356278096666234054 87052933640005303) (.w4 111819351201220290 121108330423855246 37509820127585974 292385729131520214)) (.seq (.w4 360648685166068818 172906877485908170 177690448626912942 7153901704777462) (.w4 7116638510851157 115063769662040510 110270013640122902 80433744773187842))) (.seq (.seq (.w4 29769520096546258 374437652069027062 117879301138753182 132228151133153162) (.w4 177686497306680410 64252090250891950 182372074873359942 73254771143806417)) (.seq (.w4 132233743351225726 177545480726449350 177825929124844474 13023853811968446) (.seq (.w4 497758804837614 114633250759321230 134761279840783522 74383248006255550) (.w4 64248899254029778 37648543172726342 117175433067564718 347314306691835786)))))) (.seq (.seq (.seq (.seq (.w4 73679045314684005 100145321100117682 310681804507383874 172897926612191266) (.w4 132364756809092354 177825929133629498 356136431302153142 356280875283973274)) (.seq (.w4 367506331957668286 66924560580021074 346710782034384806 308990686904387014) (.w4 124493864060257894 269449903653064098 115194018629881110 289718734999854134))) (.seq (.seq (.w4 182329116298783434 41448648699873058 356287820309663302 177686497435782342) (.w4 168397539606991518 116612483273133814 182364635693252810 43845364803633521)) (.seq (.w4 182054663927268575 172898901465049702 74944634653053750 134617304190093070) (.w4 118150386462561382 13300936239547614 77655264265450 46520579664576522)))) (.seq (.seq (.seq (.w4 265643188274922822 173042018572508438 356284221350808834 168256793528437958) (.w4 177689937453714674 132228288576687862 62983511736647882 182334785705290174)) (.seq (.w4 212304904276191847 61160551523747574 81842670162479022 310689286333860358) (.w4 74944652082613526 172906877260596990 115056369320661814 134761567766782486))) (.seq (.seq (.w4 132228288761238462 381931923486081226 74526953311110365 44262346000108942) (.w4 77655176318298 46520579664576522 265643188274922822 372746813741669654)) (.seq (.w4 167692228842953330 290272218793317030 375985626957943738 292428184968172470) (.seq (.w4 74524170153828393 238807206408293578 227513057069180217 120262144510986158) (.w4 356139755503816038 115064370841593742 356147937510074287 81709727013382030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122234286370264222 81418563466498842 115063069417474182 95078577223078706) (.w4 380627442963125038 61153361521609986 380664998103557378 227505055632663865)) (.seq (.w4 380628319034476462 61153361506142918 270152401699278106 384575759315963130) (.w4 113789835056585818 168257089890356422 37652704951734962 45106375809500570))) (.seq (.seq (.w4 384601752135468486 227512292595664885 183736615775045550 12597523836898906) (.w4 385416700977024170 18232975948327590 353194535092698 248479936534086914)) (.seq (.w4 216113788751521710 167692228842953330 238762401012847282 117172881960149630) (.w4 7112807647750026 307030305017892598 172758171668942510 213009150115652934)))) (.seq (.seq (.seq (.w4 97180457738248082 225679385255152290 308991021962297362 290841791673212198) (.w4 333344324101013862 47788170573580206 64247323070636074 121953141912701446)) (.seq (.w4 310685292197514838 381900097556513934 372746813630387262 115063769662033058) (.w4 37652417220125206 177825929133629498 7111278449076670 353192363337688970))) (.seq (.seq (.w4 381050548685048606 265645632184320846 173047614974270742 375982122304737014) (.w4 223987245548873527 181621739811570182 116749952141427970 325880138991864150)) (.seq (.w4 353464042454845430 69174745510126822 117877127990545874 172899489869145910) (.seq (.w4 167975309912771842 134761567766777522 356287820351607742 353227385464752678) (.w4 97044165591239313 81419559829318122 63123819565747506 124482821909055178)))))) (.seq (.seq (.seq (.seq (.w4 12321370203694338 289719675555876042 121256450876189386 132366397439289142) (.w4 372746813630385734 307022342314728050 37652417219859102 177825929133629498)) (.seq (.w4 7111278449076670 363917524756539274 369656494333304189 356287820542051606) (.w4 177825929075297538 378692160712157630 120262144545204017 238761808384691594))) (.seq (.seq (.w4 265643458849872098 356280548895038742 290272218793054878 375985626957943738) (.w4 265612368959312822 177825929257485134 118015842457003055 81705690671943102)) (.seq (.w4 60874227356996378 327998760566068338 64256767661122858 167975614949559554) (.seq (.w4 177825929124975278 39900330007528494 115063069417474914 112665635956918798) (.w4 41068367804956690 69175183813450021 244816488132185538 45106375770833414))))) (.seq (.seq (.seq (.w4 112671266729303514 82271934875248994 333338607428371566 356139790146935426) (.w4 90568085058031350 182336521154925610 375984235548967114 62252062529360694)) (.seq (.w4 237075832062675598 71714905161007946 332359350609315506 69180058458325350) (.w4 21614966500296450 129130367271765794 102529173711955886 325884941009225418))) (.seq (.seq (.w4 363879540306809898 173042018632012862 307022342088887554 37652417219859102) (.w4 177825929133629498 7111278449076670 73682325575018378 71711099754981866)) (.seq (.w4 75653390109452886 134619133554788270 172904034002603702 117873073314270406) (.seq (.w4 73682325650251030 175290730384000690 74382818820163566 124484230507333550) (.w4 115058173221080438 181665878954518631 0 0))))))))
def a14 : List (Nat × Nat) := [(50,510093261013304241997417545786),(311,263423980613697868003230098396541881582357830795755536),(1696,272257964651122198446985196583119178924037),(2509,190832472889601961023692333397894613403356847850127419),(2690,23294979600781489403049921075625573736918253264942),(2315,36224951803772272278705667471619498013),(1295,4178683994220988350452741146411054),(1869,104499885310352519378848229885688467579432375797017302552061116432),(2585,19915257064453776384461104377353319595779914170384),(1290,27588073726895122635095933977575197211078919790620)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92679413584434217 331196841468040982 93248848916187858 207943424298159302) (.w4 332354986874410775 112666705307048302 90566861139938502 299993601353159474)) (.seq (.w4 69182618148079606 63549321923202674 115058173156460626 111677384530561550) (.w4 63122874715677926 331229400655793498 117875676277836302 261989446784320330))) (.seq (.seq (.w4 256360175011828870 360641280661324226 356137363457250366 115056932013287310) (.w4 167694139936940566 177825929124975270 129796298619824574 116742650797561462)) (.seq (.w4 69884158297447838 326443102040558870 177825929299822334 123084449150864626) (.w4 375983711563752518 297423460849097330 114920296334860554 299420456298257819)))) (.seq (.seq (.seq (.w4 13590240744767506 124764176475292022 21612290735676826 74811937555811710) (.w4 311813300996476330 177825928974763054 238209673393678218 307022342106064782)) (.seq (.w4 87049501732667595 82408725145520458 375279804822654590 89586680694377274) (.w4 178390245032012366 323071775775196162 132226445976085450 317585659538909066))) (.seq (.seq (.w4 324472218639599698 307022342105925566 173036958950959550 342037467996033682) (.w4 348821303283488862 30614464919709014 117450667642654310 178393302930495546)) (.seq (.w4 8796314246382594 168401276072690930 356141319007965858 238202247171216178) (.seq (.w4 322369076281674226 377391189348912290 63544898060100418 115056927622243334) (.w4 7111248569115158 93771796722689934 241578727101106798 129693652195544206)))))) (.seq (.seq (.seq (.seq (.w4 356136272293470306 206859796343885482 92679018456222313 45532634184882898) (.w4 132086090860661114 93629135035240134 85641598551919442 230320788862735758)) (.seq (.w4 122940507549142222 36105825368867158 117446960899884102 17945560921341970) (.w4 254805284952146314 191191880096612926 170504886644186234 118431234360019442))) (.seq (.seq (.w4 63545263358290406 173040253133595654 47925227382049986 107878881982482882) (.w4 132234816885295894 322369076397149882 131247077468473086 117175334442838462)) (.seq (.w4 20241886667417482 228348492654381493 19914945268097458 94928052473233418) (.w4 177118767020838166 133068757801833394 238202247171222390 113788181633377246)))) (.seq (.seq (.seq (.w4 178396240617742870 7118111685814626 73968246037653390 329117702509628702) (.w4 324477548759427958 307022342105925566 356277168789596606 127441380036750199)) (.seq (.w4 44833709803379622 30617539805511686 133068723354279946 329116474196564546) (.w4 391471969210279114 132656458156807118 381050235171445362 113796097258750546))) (.seq (.seq (.w4 182054809725504770 74952404494388518 69745327586346750 375989569719570090) (.w4 173047614649208466 127438605311841335 226946757082418790 179370111566555762)) (.seq (.w4 375284512076661674 167834589653966918 323066939842701194 118434172117263306) (.seq (.w4 93242183231678950 174869935251459786 73819056869418730 89589103244412602) (.w4 309132098695399862 115062798836247126 131240385868400398 132091502362438078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 7118116041199062 278311881485617591 13160116990847494 254814119692143882) (.w4 177123564554360034 47924720491499254 133218729401322714 370352953384576314)) (.seq (.w4 335600178253603410 118436152107272638 317584001922695762 74944652029141962) (.w4 173047610453985022 115056931958230274 69742694835752618 307029703563480722))) (.seq (.seq (.w4 118858501123713470 97038500457153938 33005863835085550 382315588409558730) (.w4 117870543546163794 115194791732652386 132084810745318822 63130601450833234)) (.seq (.w4 356145837168856534 121393353062157998 131247077468480518 356280527338416574) (.w4 322789214381058675 286893372160021198 209073276382152086 129691023624443922)))) (.seq (.seq (.seq (.w4 205837731566390554 332353419211385110 290834039055133298 115064272112387410) (.w4 37929412454189554 87750208503614666 63130601450835626 356145837168856534)) (.seq (.w4 121393353062157998 131247077468480518 356280527338416574 55944919042009715) (.w4 286895068857310118 129691023624439210 205837731566390554 205690027640957206))) (.seq (.seq (.w4 370353353059272370 322369076531367626 122937999330707902 315325858102575454) (.w4 324473983832622134 356140219423590334 113797634665288498 307022342106065342)) (.seq (.w4 238198416060780202 39063119595153294 130538077057385366 85641345166937510) (.seq (.w4 57915182892420334 133068530222440534 17807181628251314 115063769771868762) (.w4 259456445991586310 15552052998642602 15591803210639242 49330235599292005)))))) (.seq (.seq (.seq (.seq (.w4 255235185736356850 38774958555995618 216106302476976142 356137123000553162) (.w4 317159945527595694 38781645810634438 133211544195769350 24533410550851470)) (.seq (.w4 347417694817945198 132926684483225018 85783457079430782 116462872296491366) (.w4 248025242219910062 257484365459168490 253961908027983134 53983824248111106))) (.seq (.seq (.w4 127448398073237190 117174831785247226 29769490124180642 134761580465432458) (.w4 351362655760263614 113791540349831358 63545263121173702 375982332680934238)) (.seq (.w4 44549274825099782 290842375545757122 268006933279740870 75580727956818) (.seq (.w4 248051268722565562 321488879661814726 81031857411394162 116470874023726629) (.w4 132229465341241226 238198416060780202 375984312694679438 71736939422643))))) (.seq (.seq (.seq (.w4 46796449950017398 117455246126026438 80996265003259142 178250585621073182) (.w4 81848751651230662 117174827771431430 132648594033813858 62984031204612722)) (.seq (.w4 307020770147895378 356277168791431614 56225740370447638 191478758298424638) (.w4 170645624168456298 386685416864025902 20900000234931538 117167556393110750))) (.seq (.seq (.w4 133212068200254626 131238616608735434 118723381452580746 212308121148793966) (.w4 66219473005250102 61151866804704610 81840746017132230 356287820487133702)) (.seq (.w4 113789835056714546 74944634653445318 37055022896187150 191473973704851478) (.seq (.w4 57359436452795706 54684324865835010 118717274939524394 15833961769541978) (.w4 29775881013625426 375983672731445130 132649113887641262 9223))))))))
def a15 : List (Nat × Nat) := [(2389,135711332046087302077997201),(1477,68306280770044954662121107779108954274386273118874165534314221044764116336668),(2353,559565051101919968070850819875626719471264365968340077686841162006140721591189520),(2319,34065524299808633242810082360457429051),(2114,37222562553578561172374555630057529361),(50,62267243776038115478200384),(932,62267243776038115478077498),(110,715988331679453811593569441960551537246213),(2468,18819063917883957222595304872775436448591503228935),(1762,11249596250840235604912741638877493547769548156741196185935876),(2158,92156692486883211354292563288022276506264670704216524342941786116),(575,10912446458514196481430542676648075),(2305,190085828251787715571125837946990766083723551895412765)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133212038007170053 381021468802613450 113374292710328510 67767177345832078) (.w4 330670049729259986 229059417314235206 113516430338754374 71708892183989202)) (.seq (.w4 60308047484880718 90285596656863486 115056369372697394 63545263121173678) (.w4 175300019326388142 61152854697517570 133074238121780538 113791583057029178))) (.seq (.seq (.w4 63545263121173746 323063388053637038 105669538129317122 60317535078651581) (.w4 227513787207062390 74946223846001114 75525037533675 377532373704714298)) (.seq (.w4 20900000234933178 124625157268513758 117174827594621958 132649113724856674) (.w4 131248580822892746 375989569671595774 74107249378763783 352346160190295238)))) (.seq (.seq (.seq (.w4 376131660073445923 174447013836950322 94507136897191074 63545739872896714) (.w4 174484577906002002 47648004283110469 257479323186699470 70465399227642)) (.seq (.w4 113791364173209706 289181262598439506 129692299280845385 122941551328567326) (.w4 195703657580659030 132082388386120190 20910389952319162 256467253843928970))) (.seq (.seq (.w4 27972213853065966 7531695562491097 46523088071632198 116604520344128814) (.w4 114771904957058270 7530956734108859 42438398189966674 186696243564052486)) (.seq (.w4 195703657480917702 70916393475694 134761580547343130 238202247155228698) (.seq (.w4 336295885648366766 20903054000064346 61162020084453038 74944651811293242) (.w4 117175433221972502 356140219367887670 7111274093677898 8763325945161614)))))) (.seq (.seq (.seq (.seq (.w4 216671275362747638 168499322686999746 274121990585390522 127440297603044953) (.w4 234544996617756638 274086260737776762 44688265148961714 79169989019239546)) (.seq (.w4 20909780066963130 61162020084453038 74944651811293242 132092035029606934) (.w4 173040317843308746 356140219367892878 216674174717429963 194151254548222642))) (.seq (.seq (.w4 50319727550205194 78832018980870 133077124316202110 113797634583890122) (.w4 131244977247030470 20901537861536942 90566835113896482 172905373985474318)) (.seq (.w4 375980417160127494 132233743180696834 106892378411214730 66927318050867538) (.seq (.w4 127449355875454590 381618854622727782 133069135677032438 124625157266679014) (.w4 379502174418176202 66219331263867386 324473043283674826 114210393868011278))))) (.seq (.seq (.seq (.w4 117169239879133066 307022342106065342 116611881818721962 57914023295028882) (.w4 132893395445554422 116461064121814158 118853794672746938 95212516618997286)) (.seq (.w4 199501890286455058 73686217794718406 172758189771917926 335308932227073714) (.w4 227504351164434422 372748514359053086 21607209626700962 12599756969018422))) (.seq (.seq (.w4 12318333489055490 132226446201791234 324473984034344634 375982160916843014) (.w4 356277168791429654 322781436195278247 260442854910789014 223280027464959594)) (.seq (.w4 46796862025964582 117168024356851398 21607209869715810 324473983847835530) (.seq (.w4 238198416060780206 353050131145402254 71715983132791598 113791535795870018) (.w4 90285209815157958 57913572333553442 385416499096519166 188242271769428582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118150406918603758 35682350184996678 212830702993422 257346106202195506) (.w4 71466144040114 134761580547347686 46796127794829582 122937853555314374)) (.seq (.w4 132091502399792094 115194791732645522 356145837168856534 132656556903173378) (.w4 356286853931670130 224132457399550154 167271622520279730 32582191349700506))) (.seq (.seq (.w4 356136873892449994 93667710300687582 72270566490966306 88741929327593474) (.w4 179934332945074183 134761262710200194 253538587461360762 133077124316201810)) (.seq (.w4 115901386931505158 124624972295906270 37938376093270366 131247610051494502) (.w4 307019047866011322 375991575471269770 307058050672826994 7147704212334077)))) (.seq (.seq (.seq (.w4 240453505953898897 3448397313809046 60309529299846370 336444560177692694) (.w4 70165495877411434 307583054264995094 116038705824337442 132230139647960970)) (.seq (.w4 96901246186884358 104501207981821622 62981973928781226 307029703676602814) (.w4 116745262309351863 134761859570277702 359100997996845118 195558779833879858))) (.seq (.seq (.w4 72130872718989190 2041241196365522 243970353823811250 350938386879545366) (.w4 257488724965787370 41732262397807626 173047610634076362 180503098153831682)) (.seq (.w4 132507302477892230 131107323532216502 128575169676379926 69745764598654862) (.seq (.w4 131099365130045178 132228147008966214 303687789789776518 38638588799551093) (.w4 289995803370658774 41728834956367274 168256789233074498 44268993767903922)))))) (.seq (.seq (.seq (.seq (.w4 5847840639484130 179376111696024338 240457749366119598 38352333577723030) (.w4 267058233934413914 167834581063897778 11335962840863390 212451555902004399)) (.seq (.w4 11329601916567778 43559762649972955 7677088692641346 130254321490135398) (.w4 33151162488520710 250733321190048838 170511591309648914 27656258979961322))) (.seq (.seq (.w4 216105885959782558 17812661857360498 132233738744303134 122653066969416866) (.w4 178249464448231310 44234507408051958 233420432329606642 134763895368785418)) (.seq (.w4 117174827584789678 117308731887790526 11333394383315478 328102021402398206) (.seq (.w4 173039862315554694 241302174169467547 95492234893926354 180499481900027422) (.w4 62982983230360198 117871681951040090 303650500657227562 356284221111740862))))) (.seq (.seq (.seq (.w4 70160827312151603 113788989102950582 89475806048225926 69464690142422361) (.w4 359095496212679450 126034447472463522 117174724627859950 356284221109643618)) (.seq (.w4 63826373057251974 116047325826853310 356140249421513306 7670319838167547) (.w4 116181311419518522 116883495624576574 171212375364936722 27656258979961322))) (.seq (.seq (.w4 117174827475731094 128432327704647678 122512329397046810 134761580546434958) (.w4 53551964038474174 270574944789397670 61153103743352834 107883168563662582)) (.seq (.w4 173047610457393098 117308731887783170 62983511493252106 41738035118671638) (.seq (.w4 128425640442793562 122515816882184630 287887046155544462 128145050146118110) (.w4 113085189846665806 266243646395846226 0 0))))))))
def a16 : List (Nat × Nat) := [(2682,2821341028069858166409092995577920291710550156),(526,1366762880214335515252172636299),(2696,748663580993329743077660356763635941965870),(1239,42373584723440654178030543976139055249),(2054,7131639731718129669809374740827721329556288881761813379809285),(198,10425502717763355102992207530270727),(317,227798800655448411361327136773),(1947,10465931352383109056709902152843268),(470,42206477757573944488614883478569590789),(2382,5172640908555623847205751517061259),(1603,1918038330423033291548439956188074805385371653),(1337,702384678603142160360323734296221121478660),(513,1563334790684110580441879519568642323032782601620887699504),(2181,7600981906254652768320),(50,5152286702359219182423703892926603),(2157,345760950316022809042611807746120902721582),(2060,212282843897014966593119707370393136686880759801466563738187399173),(1835,470614787572221356830602630654826572133999256014060791071516194289064335600910341),(678,1342003475629931519873706967180),(635,36391815351013781594196807241300009006),(126,23203624591265907103479754644698653602275186319406),(196,104502245586428517599790303831473403494032687937597730289541775389),(1891,85978262300523906733352063318991570087942678843459316733794715369892627646002425893585461470376072657038867298538678471866130448)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 334473350687301005 60870829963938882 103796876312913598 329406096732523510) (.w4 172899743239316754 238201671631573814 94792206870842630 63826373057252526)) (.seq (.w4 127019124727163326 41732700750807642 303645050366135898 356277495201857858) (.w4 352619626146602383 61716002356135762 337525566026090606 75648515474269266))) (.seq (.seq (.w4 87892445068987842 62982983212274698 303650500947937046 17807168604540130) (.w4 356280987224965722 335591906151538063 266216768318412646 17807125654867546)) (.seq (.w4 180359126558254990 375982147999173806 17842018132369942 328139459426986717) (.w4 102248759623617194 65937521248110258 116038602532132814 180360372150675342)))) (.seq (.seq (.seq (.w4 63826373073376266 17847743326923198 33146133152599669 192186955392027898) (.w4 5560662286735850 5598427759185310 239465014727607529 5559133189511658)) (.seq (.w4 75931618272284406 201191345743137994 61996875888271314 356139867241776826) (.w4 117308732013088002 96901246186886154 117868189870393086 89442700499027106))) (.seq (.seq (.w4 303643628871942346 258369717308170774 65797178896491113 189645885218301714) (.w4 46806173603006566 126034447594622626 356138711813261806 356284221350808834)) (.seq (.w4 62982983212273326 303650500947937046 61996876029528559 95491229866593494) (.seq (.w4 62982983212274698 89448043671127830 27699367296567114 30336039327047417) (.w4 183172673744735482 272542082642938246 334473350687296702 61153288504023626)))))) (.seq (.seq (.seq (.seq (.w4 97752835090876082 107737714965285582 333909743799307566 65656355566715666) (.w4 117169239879133066 180358671404436642 96901246186886154 307030304911722238)) (.seq (.w4 128425640451703970 89442507118682550 113085399116916622 128283610136776274) (.w4 260438289202742670 775424455280038 17381627437580290 356141331893129906))) (.seq (.seq (.w4 304883144732380762 43989783265607734 128142408924570087 128282227155075586) (.w4 116883495584991646 10070987697232534 346007227837120514 60871882331983154)) (.seq (.w4 377109224744619546 328139725596071310 61152330684893786 107885994381743534) (.w4 356138355413289750 216113788699611958 180499408794098290 62982983230360198)))) (.seq (.seq (.seq (.w4 17812662098265878 128425640451703970 89442507118682550 236618195524724622) (.w4 282112407839768822 197955633535851762 194150966627077658 239466853235238170)) (.seq (.w4 97752835090876106 78886650117294806 333909743799307566 172896350250535930) (.w4 238201671631573814 180501332925550254 62982983230360198 17812662098265878))) (.seq (.seq (.w4 129271216351546946 337524226167081454 75648515474269266 62982708262669762) (.w4 303650500947937046 17849349442047554 327154675058287761 386960032842451390)) (.seq (.w4 125612127635177978 113789835227367918 62982918867455662 303650500947937046) (.seq (.w4 69878411612555759 65804978557094702 62989318284839190 333310850102789910) (.w4 334895150782552030 304489475297839038 303643860685490258 113791540158605198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63826373055288330 339221799060056510 238202208513237678 270535367575930622) (.w4 288589901547110402 11330602644217874 69316840238157266 337147023661796542)) (.seq (.w4 349109491283205046 90997139313462574 172906872981365286 94790733635063042) (.w4 104640270418512578 372754711997522358 328097047784400782 96196476381498202))) (.seq (.seq (.w4 352761583594838426 173039518705453578 96900653561223794 89447940339205910) (.w4 307029703904012734 360501209200495131 172899197837452686 303643078984534662)) (.seq (.w4 372754712200153582 205691774579877774 50036087720446394 65376439657109818) (.w4 122512552767199938 270575997050748950 70542737212482 322644804688084998)))) (.seq (.seq (.seq (.w4 118008729759325830 194576297242987830 93099856536871702 60307879967138926) (.w4 350932867954313410 223142593089840906 356139811411920842 117308731775062838)) (.seq (.w4 114211364628927494 119839919160888002 89447940361357814 128575071183643158) (.w4 246615655594789402 232005751704197810 30621053273056482 114775203483026558))) (.seq (.seq (.w4 129128512056140570 78886968164682458 329406242956184878 173042018631884422) (.w4 180358671288569090 96901246186886154 89723806050617086 307021560581656130)) (.seq (.w4 90990710021499326 69745824925722510 128567615026302450 356279681506019866) (.seq (.w4 89483228043225442 356139914670187045 375991575471269774 303685685079117486) (.w4 122093441241393117 356287820458954122 132234344662109442 123613659116801286)))))) (.seq (.seq (.seq (.seq (.w4 359095573563779834 372746813801179018 359136255491116718 87760117078238589) (.w4 70164671288510210 375989569672513718 292808039353655734 117174832097201662)) (.seq (.w4 117308732016109922 316177725381648918 103380024154198862 97462568316372666) (.w4 327851168227855066 172904394747880594 180365964258906934 307020800177935370))) (.seq (.seq (.w4 287601168896338366 30610405898264662 133634052889575738 336577300651509506) (.w4 312376104689795686 307445052788772222 117174827555299998 132233743241390434)) (.seq (.w4 375989569672514822 121257159641565723 117174832097201846 307022410825541986) (.seq (.w4 120261118235157855 214980029187165578 328132578745845814 113932312008008242) (.w4 117169240049919882 94792206812122798 100709357486540586 214247042608734742))))) (.seq (.seq (.seq (.w4 61162033035938362 339258425533729690 382886608699597362 113791540070648342) (.w4 115054866061267978 100708545849795670 89441450611253782 327010087997254078)) (.seq (.w4 131945091512995278 117174827555163790 117308731771922786 90996774275326486) (.w4 356284221353822702 134762061673302551 40462962068758878 122093436946423082))) (.seq (.seq (.w4 193911947622944138 356142130612085505 117308732016102658 12605627188879894) (.w4 113932913253092754 69741402205268034 132226446201923466 118723545521130758)) (.seq (.w4 115063168430705562 121116422153082303 81709599062691494 336585310760144098) (.seq (.w4 103373942273812994 61153305656755954 97604431120500418 329406096719284414) (.w4 90990297662294550 117169235754813226 356284221109643618 91027474703650478))))))))
def a17 : List (Nat × Nat) := [(438,2821357361955777375353328990169891033148670092),(2169,47135925661624545201564764645417662498366390771716),(2163,512569140833634113361024213038),(635,507615868744319697842470338606),(2157,4158389202799092322130617187442752),(1953,34065524334474883831469452700741533754),(2391,345760950316022809043017708190381195657246),(646,190086376326052087591860456604403277426628676318347310)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 307021723675724313 350896520695327166 87759807970216882 123921323509352194) (.w4 315334156084645066 128426903164100738 356138991099252298 372746813630518066)) (.seq (.w4 117308731997756018 375989569700697098 337284401388685806 337314969718688190) (.w4 121952703747137545 123609712087738250 337284402650360642 311952500690321410))) (.seq (.seq (.w4 108303435387309358 117870715317065926 117169240049919882 180499408794102114) (.w4 375982169666554358 134730481882827678 78703351242250 120267195344299710)) (.seq (.w4 117174827743251850 238209673152506210 307022410825541518 123638259623435859) (.w4 316170373469637982 174306546923414766 118715054390580042 329406096933332334)))) (.seq (.seq (.seq (.w4 356138183623123618 117169239879133070 180501332925550254 89731623117589126) (.w4 89447940326497926 120691332061110947 117174832097206946 117308732016109922)) (.seq (.w4 303052517753168406 303117375017132758 173886486494914565 78471386053839774) (.w4 124314722362526342 121111006377214302 117174832097201806 307022410825542078))) (.seq (.seq (.w4 315322718585136499 273105019718539078 90996035724322162 375983776033212910) (.w4 117308731997756018 116751179496006166 1625716055542986 168397629701565222)) (.seq (.w4 336724450406763738 180499301457929326 117175845442497306 32722739609674174) (.seq (.w4 257479237110267962 103805203174493462 132366384591866046 41732464528141118) (.w4 356140258281335578 117308731771915522 114210441126152838 7110840255711938)))))) (.seq (.seq (.seq (.seq (.w4 375991073072816662 32169681073906339 108863782371399830 181201958038474054) (.w4 115756771113110790 319690365462288535 11329554808771526 134764294973857535)) (.seq (.w4 221456603462704894 216105989037691686 11340236255071510 232853702889114202) (.w4 75931643877721826 95492234893923590 62982983184094218 95637284578724614))) (.seq (.seq (.w4 356284221010283286 326549687095986822 102363213279597298 204009003194977246) (.w4 116883465601098146 389072899154452450 189369396676201910 60589380731472130)) (.seq (.w4 11338806128609946 117169240079663278 94792206812122798 117869568585697066) (.w4 356284221289595082 29775498658392510 5949929122236910 39055544228970514)))) (.seq (.seq (.seq (.w4 125752809172441406 84656199928319482 108863782371396846 181201958038474054) (.w4 115760318756097266 85822833398287599 117165404363235913 61575775800855198)) (.seq (.w4 126567612878752366 49471944048319214 152775016959774766 151226956127211614) (.w4 149960335910835102 148693737169031318 148130825895743678 146160539686211806))) (.seq (.seq (.w4 144893949533950214 143908851538923830 142783020350640510 141938638369264054) (.w4 140953506014761422 162626752803049974 139405423782858634 357068707660818)) (.seq (.w4 75052661286014 300549873762247786 32303731368598678 77196876859647126) (.seq (.w4 149536036023371898 132226342900011826 106611888057552134 118152130422054818) (.w4 99295561625572974 126877691225905626 154321591793027350 305898370666533830))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137997327267073910 283379105492176714 135463975164776230 176137083528613638) (.w4 177263047899156250 118856341606567670 102388380440925802 122374293565416558)) (.seq (.w4 356139811401565006 65941292243691994 60589544169342762 356284221010283162) (.w4 375983092891977470 138424689436595210 43140851806211510 152071655938396574))) (.seq (.seq (.w4 154886268267336030 153197461354909958 151790150894424374 150664319705878910) (.w4 149256987770818998 176560090575344078 147145998458229238 145457200136131110)) (.seq (.w4 144331338882421322 143346193642890374 142361052698186358 222299194487017646) (.w4 166986148904374918 182470837314850726 300549873762242462 308852693971440270)))) (.seq (.seq (.seq (.w4 116884912968501810 139269079969240686 137715843699904362 136453643004481346) (.w4 135323229086093086 137012096143528422 177405039519010558 134760261991469994)) (.seq (.w4 172477346144785294 113791535841873114 117871226475976702 126885714250367822) (.w4 232853110180876126 123500880582084322 346993781603379674 64530150779455598))) (.seq (.seq (.w4 95492234924335778 118855839105746686 102388380440925802 99858528818504814) (.w4 94797571338862794 125857345801495062 32338004950062758 54682499316918433)) (.seq (.w4 54715171237986770 88598657727270389 146582537401471002 176700441515462722) (.seq (.w4 150804799494492294 153338151596658894 155026765235818534 157560009963409414) (.w4 159530300442742762 160374699604381646 161782044424081334 161922751849238426)))))) (.seq (.seq (.seq (.seq (.w4 77196876859641722 80719175263520918 157667398035116186 157278878586307786) (.w4 154041907761713502 151227063502049538 149960632263577982 148694037816742326)) (.seq (.w4 148131117953520078 146583048503890422 144894250181661222 143909126416831050) (.w4 142783243688944774 141938840232727158 140953686403388034 140109738213839498))) (.seq (.seq (.w4 91833657271456398 222299447924820526 170786473309177222 153484261947937538) (.w4 162771089648582658 139824363515617630 138278819424051702 136730664101023570)) (.seq (.w4 135745463026655094 154323575992684298 178248150150745882 177264271965098950) (.seq (.w4 287883907707899642 175013438464656278 118855654645501118 102388380440925802) (.w4 173042018439472238 132226343138036994 89439582345170182 99857472206612362))))) (.seq (.seq (.seq (.w4 62001969733503234 123500880582090658 346993781603379674 64530150779455598) (.w4 95492234924335778 62990898970558666 180507302909119170 103805203181576726)) (.seq (.w4 94789707129227454 307019047801653954 98633269301942898 118713516699490137) (.w4 36382047581443282 53980023054073858 356287820304287026 132234344420936962))) (.seq (.seq (.w4 201160363092937990 98588459683612498 123501018289867418 96900490272642058) (.w4 307019047852771070 311956117276531314 356710007126396343 252835896449116966)) (.seq (.w4 96202820168133422 119700148037945170 132226342900017034 89441566678387974) (.seq (.w4 62982983230359338 238207568519171350 123506666176980878 358959367399713583) (.w4 264139923915877182 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1632,5753935299080945931842929615275879302898778128),(2153,42373686137964552514710180397580763182),(2402,77076658875813267191734411),(1940,77076658875819865335390347),(2396,347122079783691707616510462521251736322106),(635,61964827727568737971683374),(646,3551856616981987369520198709076781391272753590493722042655398116387877453200206585872),(2216,2832473704988858859112877521071755223095574574),(1983,13885347268746831777024224338188128983282364776455),(821,1846860848945331694666328972960640074868696914594222731401674455506973),(2764,153822585245432903522658832801858022776837),(609,267422251530395442454911459333),(229,39280086816013775356723993236085692249606499819550),(388,11751666309956463271826498281814514671916873966294548915363844),(877,2832473704988514050717743486901691113558884381),(2763,190088477212348195432223897149429828026128261234032671),(1876,7816677500779899088598223543224590769617618638945285008414851862904400427172799676432)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 41738468892417361 376799245141869474 351916101898012346 75652187524107034) (.w4 356148083724455402 132226343138036994 89442232318496006 62982983230359338)) (.seq (.w4 238207568519171350 123506666176980878 125338619818978095 94093024908217646) (.w4 60309134112131738 201186251857397434 173047610709839050 94792206812122370))) (.seq (.seq (.w4 117869568585697774 356284221289595082 388967002566371774 351915938689264085) (.w4 69457002160260946 123640192419435790 7116763071982382 113797634646411006)) (.seq (.w4 116603902094678642 375989569672514030 271838043169268387 11333094058303482) (.w4 113797634665291906 132233743241390526 89439582521330950 387102135260391306)))) (.seq (.seq (.seq (.w4 356287820454497814 117308732013088002 275361049157149206 257479237132429274) (.w4 94512643292178395 72129829040883446 121959988081268658 117869766396160830)) (.seq (.w4 303646639528153910 63124489450357666 117315565231607130 132234245639840278) (.w4 199609098279266190 113091340181766986 120964749890096518 116045689440501766))) (.seq (.seq (.w4 340662278356934034 358960681581354566 114772420616461970 81279569633549238) (.w4 119702531885960258 50176473080210678 312226120104744274 333902631259671878)) (.seq (.w4 113789237951794042 60595827525356846 94791975079971538 288027424221367194) (.seq (.w4 238200168451869166 356145150076322978 372746813755297030 311955515772447166) (.w4 172906860279535503 118717575537560834 302941134466819218 235524880507929302)))))) (.seq (.seq (.seq (.seq (.w4 179941200520876798 121819151858738010 120830033645603982 120122936034142738) (.w4 212165279137073130 43981996316628306 312228825893241494 117450731986035958)) (.seq (.w4 76780638786100122 81279054268402702 61152287760779262 97604431119976130) (.w4 327851602025973950 63128917833753746 122093441228276898 117169235754819714))) (.seq (.seq (.w4 356284221109643618 180501332925550254 64530867971230342 288028536661287446) (.w4 243134024025219746 62736864376457854 260438345021724505 44826296882762962)) (.seq (.w4 253545399237805066 116745614252377598 61152640091887538 356139811382953718) (.w4 113789835056719758 307024339251957422 309664173495617282 125892013470450054)))) (.seq (.seq (.seq (.w4 29348883961552550 774603827258110 117171816988082178 375989569672514822) (.w4 132233743131673190 309730757281383242 46133899622686277 125896853852851693)) (.seq (.w4 275640519349052882 274368818042312234 352717780223594 50315191832870918) (.w4 168815873603077522 113086435505017538 88738824171881290 378939336281495638))) (.seq (.seq (.w4 273248690788700998 103374625203226758 60590338514815238 97464213288584906) (.w4 78750241950206682 329406096732523418 12599739880645906 37938376044776650)) (.seq (.w4 126878520211997286 311953909599772074 113789835056588682 117308731997756018) (.seq (.w4 116603901930968070 375989569672514030 328136375563494051 61435034049775886) (.w4 309273566360962746 117169239827882278 96900653561220358 93944426597811966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 327855596339535726 114913067895956626 113791536034424714 116610378661827590) (.w4 124455915152672510 94374499869727486 60872084065552654 96619225717475026)) (.seq (.w4 180501109756070574 327675006890740358 327677871798293798 116045740925984422) (.w4 240455812200597314 35396820501856562 310818745180946942 114211944521212550))) (.seq (.seq (.w4 327850957740246870 168682556925510962 55943153802609766 240451658897364302) (.w4 352340341557887826 118159491779725002 118714474694380250 96626338432230910)) (.seq (.w4 173042018631884794 238201671869598978 180358671305746318 311946612265388678) (.w4 375982122425060034 60590609336279035 298581618939332798 81841609323645738)))) (.seq (.seq (.seq (.w4 173039699286106662 94792207034686066 311947836597929770 107323254019826198) (.w4 100566373734091906 119841551298923798 134757375906056471 208791449178934558)) (.seq (.w4 113932303532365022 70301315602258870 116040552434175330 327858181929110230) (.w4 6122426564551826 356287820293276494 117308169134347058 64531696879604742))) (.seq (.seq (.w4 81876793464662462 299706848742147309 231029634789350682 296049186072757810) (.w4 29908144461255478 17949791639216351 229865265787503442 187111880303774854)) (.seq (.w4 120548979567821190 187156548181891506 70383952403913 22026282579198778) (.seq (.w4 330668439162520466 115201195591142762 102956239562285278 60870804182862514) (.w4 337702727992413402 108017450417202286 207801918884744518 72130997275134946)))))) (.seq (.seq (.seq (.seq (.w4 69457002136012490 173042018409974570 116603901930966178 63123956947158826) (.w4 356145150294429018 372746813755297030 224233236708921006 90426729033704890)) (.seq (.w4 276066583483091134 70916385479470 260690499554976386 223284137706984682) (.w4 41308112874577450 29914398113993410 120552029088449842 249601476874800318))) (.seq (.seq (.w4 105915012669705518 292806842158745346 117169235754952586 117308731771922786) (.w4 64530867950916614 303643890993275414 281653659451858938 268035841546454190)) (.seq (.w4 134763023656222726 98874972785806662 126737142701949778 99995899211744970) (.seq (.w4 173040339061639094 89441566678391410 21612471145008462 123639809920271414) (.w4 117174827764220254 120404956695694598 375991072935190522 251716954475896259))))) (.seq (.seq (.seq (.w4 46796127768878118 329399714617036306 120401580600794562 311953432872946186) (.w4 372746813801179018 307022410825542078 105344931976022510 129133807689598978)) (.seq (.w4 123922135555966902 113789856731965338 128566425152592498 120684344091019970) (.w4 117167539242737794 307030304975432034 311948476318287010 100143361579394958))) (.seq (.seq (.w4 175859886271565398 334470979865349430 61152287732074446 97604431119976130) (.w4 388234551744865382 172899949402457250 94792202629745826 62982983207292146)) (.seq (.w4 125617144148985622 372746813578618762 375989720268082862 45530103631684118) (.seq (.w4 127018819606613586 241019814433195842 122515550613604462 10205003573952794) (.w4 263961648413474978 11329554750704998 245861874 0))))))))
def a19 : List (Nat × Nat) := [(2550,968641205669196688946356312546348687608455506634247233564),(445,11155894803343342300851732825079947),(327,61147084234341886337772872092774629424),(1341,702384678603142160360581988713253055193133),(2414,631425893264536637973103763595),(2208,1336496264813268904795900384946971405390993759137241088045),(2216,4158389197661157588759645021274158),(2758,5152239655196268665927241667444782),(1875,86315731130505710287866823349704637148133109424276941552524778011676432918632743141571574854759640940116017009341257162181107716)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 178108696895102285 42856190969421135 128283739017907142 32160047294781690) (.w4 319693363089575162 170508679241866390 208787695615808254 60591115926441066)) (.seq (.w4 107315382239172202 389072727316302978 29766165628789334 128566425152590858) (.w4 95351656367720190 388227430709790386 292808027547961110 117167539242733042))) (.seq (.seq (.w4 356280987243456866 99399127423197858 108019039838735282 123930703717665562) (.w4 94790295536077802 62982983207292146 125617144148985622 372746813578618762)) (.seq (.w4 375989720268082862 210441005811180054 128145419567565750 61717127629833302) (.w4 8383198596766282 238202311724564482 96901684273550346 292808027517159166)))) (.seq (.seq (.seq (.w4 132234245639834886 29775348608477070 11332097270032266 269302732488613387) (.w4 251571913610042890 201891528630539770 62279871371744126 11340017447672470)) (.seq (.w4 238201671629472590 118713993508883698 63834602234389650 125617144148986562) (.w4 372746813578618762 388233881754996398 97321813941357190 95633268776437490))) (.seq (.seq (.w4 327850957740247842 307024335008762858 1624500755540763 271702433801375478) (.w4 251718483516130826 116041999825044306 197812971862560282 66079169574669762)) (.seq (.w4 327851602019550914 62981973906629778 125617144148986562 356287820476780102) (.seq (.w4 113797634665288498 94792202517155502 311982557113557526 29766165865238261) (.w4 286615410582563634 356139171426800902 64531718375286670 326871953350830526)))))) (.seq (.seq (.seq (.seq (.w4 177264302069448706 123086407773136778 117454849879418766 73995847404178) (.w4 219906438229329754 299563259465239730 216105989012527426 32724384539937414)) (.seq (.w4 63124270699840102 314622187922065334 66082029774512402 307445078724381974) (.w4 60870873048485594 173042250534030174 356288327283319954 375989569672514722))) (.seq (.seq (.w4 95214427849917347 99994984265491706 121535911551895478 132226445994693894) (.w4 311807464181795462 329399688752603682 104078291161515862 328132578745846798)) (.seq (.w4 180506701872571054 271523579522916886 1489617352335934 21606711309041978) (.w4 225109619070247495 248727246025465970 299841891222231474 279862730030255722)))) (.seq (.seq (.seq (.w4 231591751484776562 223280027458929842 133633893811684178 314624996918758618) (.w4 21612625589503926 121530405506716494 104641391624394542 99293238116158798)) (.seq (.w4 60871160665147122 329406105321671518 307444971350722346 173047610638148254) (.w4 216105886197812482 117308731997756018 375989569700697098 43140851908577774))) (.seq (.seq (.w4 156153034510766486 153056715277275466 150523354584649962 176418975130259618) (.w4 145175175403868270 143064040061472782 141234392581476306 140390474456306038)) (.seq (.w4 306179282982343086 138560960120426954 137857319922504178 137153684019810850) (.seq (.w4 283379968779948610 136168586024789122 166566960104411766 135464885617367214) (.w4 170786473309180546 356935530648318 161224802332381450 135041771293315362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 257488407098495626 177405039519011346 54682082776781738 145738769629646582) (.w4 109285981966764422 99859409398205746 117308169134347058 118995678965470214)) (.seq (.w4 64390293673289718 102388380440922886 109182387422045294 55944820216110229) (.w4 46796862217718150 122804047933542066 29772522393504970 124484325029124682))) (.seq (.seq (.w4 102114687912576690 79448753939745630 115767568856714550 338836221443772086) (.w4 356139171426804174 117169239879127194 132233743241390434 89441566678387974)) (.seq (.w4 69879760289466150 215788197133623970 78870657828030 257487260331878238) (.w4 168400554738385362 263004089906041518 21183455232331105 300552601000414434)))) (.seq (.seq (.seq (.w4 18508365087311378 178108731338981394 359939758108511990 94790175345283866) (.w4 81279625492628302 93944337376946638 67065079063186282 90285355853613086)) (.seq (.w4 100699637972804958 115056493888744258 356139790190578950 119560149559347426) (.w4 99292430578950482 180505842627315394 375989720097432086 120542305364251419))) (.seq (.seq (.w4 134765317237705062 108863065076337230 118995971024161826 117174827805772434) (.w4 89441566619537070 311947398511265574 102388380440922718 173046111572141166)) (.seq (.w4 79485029491084630 167693843667556945 46515185208827303 80433804727059779) (.seq (.w4 78733301056090 267050829650534750 309837113298850838 29769026345964314) (.w4 99292778492004846 93944337376946638 67065079063186282 60871220787349534)))))) (.seq (.seq (.seq (.seq (.w4 173042250534030174 64390908076820998 389634809910986690 311948154185125550) (.w4 117175334562630918 376589207251003274 167688719566970005 53980023282140726)) (.seq (.w4 120130937609848114 73115365088496842 328132578745845814 100699638033879862) (.w4 89439582585554882 117871681982238094 117175334562630918 336576458955106186))) (.seq (.seq (.w4 311947084735646914 334184380975319071 99856531587277138 69879055796998966) (.w4 46796862217685939 72076091788682 118715260514278550 356148105013823518)) (.seq (.w4 375991575471269774 89448043430219438 80012859455638726 121251434446227487) (.w4 259450961201958086 310964920271838442 36804234080097826 262827274536685302)))) (.seq (.seq (.seq (.w4 227362084627481410 119563456473015098 117174827563557202 89442232339467950) (.w4 67635961806392598 116887988175440494 115060011465246758 356279208870610882)) (.seq (.w4 62567415081142018 116751266445724834 60871160939618898 307024339448302430) (.w4 309133456207319862 245661329949394690 89163287282912458 102388380418902070))) (.seq (.seq (.w4 173047614974272622 180499408794094850 64390912141626610 311946775676783406) (.w4 89194614555224510 386011416540681765 245669026423180977 168543388302250698)) (.seq (.w4 235535437536758950 21604362249904894 50174621851396826 70392369841134) (.seq (.w4 78750482667080626 73115846172937114 117870719611767010 113789835227375498) (.w4 89441566619537070 80053966357073094 0 0))))))))
def a20 : List (Nat × Nat) := [(2193,1605807476879490868866271240443870967784251409),(2076,23928172927996600126696943229077618693),(2216,61964827727585234941116462),(1897,279801651923249245203902701573),(336,1434529578852107337069854995762924892481321444289649254404),(748,5132038960215044966891089573437579),(1417,4616556460071914493668466474116912121192349712),(2742,166139032569111355674221208027642686661190852865556490),(568,2832492761964744661201389505671651077067898926)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80055920581747221 162492015299072505 160800060282047810 159671437364498746) (.w4 158123398005985658 155449432970170798 153619884273897930 152353285531963894)) (.seq (.w4 151086695380095518 165016292227224130 222304898048790702 36663891840140550) (.w4 356896899406894 169382727795414354 173041520389201350 327850949149788910))) (.seq (.seq (.w4 154358549951353650 14888214380347813 143063979930488773 144049116580220846) (.w4 145174982128242578 146863814809952762 176418661596598118 149115571676319570)) (.seq (.w4 154322828681875266 166566981594193782 166848435096456990 182470283419258634) (.w4 145737790340665830 134902292265898638 217091224464329766 196686015253651110)))) (.seq (.seq (.seq (.w4 119700401747990122 103374088328516618 327850957740247710 342206808728998706) (.w4 35396025937494862 370632177772201090 118715651388934790 235775853701702802)) (.seq (.w4 356140253743482366 176137116891064206 134761288488522430 103800058902549890) (.w4 35397185584699418 116041583177433518 80290739372759714 29777289764341570))) (.seq (.seq (.w4 114773640172341270 342207706332597714 96899683014092190 117168522790243502) (.w4 356284221204932962 64390130483531438 81277916109671726 102952451348433566)) (.seq (.w4 61161985800603314 180360368000010970 329398494618127522 311956117230651618) (.seq (.w4 245104946951000219 378937729717307290 276341573827628374 356288859725304530) (.w4 356137122777862962 223569344299896138 340095805499740846 223567266353316182)))))) (.seq (.seq (.seq (.seq (.w4 390198189243436198 14850972743044422 17945109987400066 122093449795535278) (.w4 117171817061351426 356284221204932962 93382946437926574 98447971258141562)) (.seq (.w4 325740440927144454 376405382632376030 98026527884380434 336580560485156998) (.w4 61161985817120922 104500477870279386 329398494820370214 97603305823480254))) (.seq (.seq (.w4 180360367769199718 356138943762604566 193725605997087239 70624308823022) (.w4 120580569144830246 40324969064768257 29768734165893306 216105989261698954)) (.seq (.w4 118714800988688046 93953880702389474 336580560424602338 61161985817120922) (.w4 104500477870279386 329398494820370214 97603305823480254 180360367769199718)))) (.seq (.seq (.seq (.w4 260720308643275286 29914453869272050 282963331171681586 68330140326366386) (.w4 12599735739811694 120261341586984138 81708053042629842 336585310760144098)) (.seq (.w4 98448216361603226 81277933249824674 60307880011041374 97322956143789762) (.w4 118715260514274006 356138656278848614 113797634665288498 117308731997756018))) (.seq (.seq (.w4 89441566678389766 307028350702128326 69886880060123582 172898961848215542) (.w4 258158182362450566 119566871070969034 102392460680169154 117309977512060934)) (.seq (.w4 104640287646880778 339988720055421750 379920852070766977 339955026000551062) (.seq (.w4 121248385021052210 356287820293286722 132226343138036994 115055626270477574) (.w4 338124605466543910 80012455532242430 311946775500628502 102537273226013118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 74109830400641214 339963182363774154 172906877485909954 132226342900011830) (.w4 115055789559057670 342213521680041766 311947084725947190 134731336645550614)) (.seq (.w4 253546267027119346 315293908946453630 29772728441831774 372746813801179018) (.w4 307022410825542078 12602497164679311 221172633293622474 107177256073243082))) (.seq (.seq (.w4 81278156602019142 69174333156959514 117450736277720254 78750241950206682) (.w4 327858302340238638 338132259303269522 80012455532235302 173042018632017802)) (.seq (.w4 117308731771915522 89441566678389766 307028350702128326 115766893242067390) (.w4 99406162353660518 107604017116939978 64390293692156694 69879236076178114)))) (.seq (.seq (.seq (.w4 123922891462970123 360359251833984166 99434976199116286 257479237110269494) (.w4 117869779263491374 113789835227375498 311947372499898030 62989395600410850)) (.seq (.w4 13722602023397822 356287820305597042 53093890875921106 128987297523762618) (.w4 329537501225887586 169388440065740350 103234287131987519 84804419338570894))) (.seq (.seq (.w4 128284967470175514 134761558920338674 103800058902549890 180359126650391810) (.w4 64390912146609162 128573215477408278 356138943762599214 172477294857096730)) (.seq (.w4 40468772153567678 90003666237692043 115762225867066942 221032166173509354) (.seq (.w4 127022904365223138 106329743171192642 102952722229692550 62560968316487734) (.w4 53411584167315286 8374342282838678 60870804164118226 97322956143656962)))))) (.seq (.seq (.seq (.seq (.w4 118712980158483158 329407372506899558 96899682800305662 117169235754814638) (.w4 117308731771922786 89441566678389766 307028350702128326 80013207177210302)) (.seq (.w4 111678217496012686 107601143705962486 4022269420572246 257479258568458338) (.w4 356139811412058758 94790278371682190 64398746189237446 4057676854136050))) (.seq (.seq (.w4 251715885146377973 129127549700217894 71996380228423226 4021023635343042) (.w4 63122874850020654 115194018733821338 21604362249906938 356140159260888422)) (.seq (.w4 132234245639836466 89442232398187782 307028350702128326 356279393580165566) (.seq (.w4 340797960818691675 340832977460333250 340799510998360833 128567640735288770) (.w4 117174832097200354 307022410825542078 252273615472534178 16432010194387410))))) (.seq (.seq (.seq (.w4 16405587779981045 115195917105434026 300130190894507258 60871993881988110) (.w4 102390154193470286 124767865903188782 329406105547640190 173883093315954058)) (.seq (.w4 390626191198065494 80018777906815534 89442232520740038 372746813630523274) (.w4 132233743241390526 89483227861159174 11340047579687337 132513731982197682))) (.seq (.seq (.w4 238209673155651466 115900901639006094 307021788038498798 33295868852217715) (.w4 349980403172969694 196154556111197637 305335098596852205 47645623787684350)) (.seq (.w4 17381082227350678 311980465220288834 82408458938551797 86627765939142862) (.seq (.w4 290696849199005714 126878404464421290 30335956651583374 200906628175302134) (.w4 305333496598433262 27936393602729362 356284221112782582 241613812605193478))))))))
def a21 : List (Nat × Nat) := [(105,89466709212381278732861448),(2431,589326561720705003428483571851),(2400,38884117843108382756073750767823061131),(706,626468692350911040681233490059),(1570,940872817863856751915185840157),(2421,77076658875823162796417163),(635,7564065884712980709422),(2524,190084092651673450192656773864886879918269268580712477),(2486,104500788808369709903437044202657220788834139988530358767145189407),(1393,384643301465541065682200590327042826178728651403902986),(123,386137503510686865998965435161621419742011438921941021),(2216,3855446804294168218552434345743470251545674526469067085890044416610386591133938737181),(2065,818939105720490631672165764347405852031278879342187989038219117660467446031663109),(1716,1281161166234588288473806142833514528581518767774066796311974964121989184952085992422226832853713106690167457333146419204)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114219340440080045 375982147967584962 354982503500816918 241581033666056946) (.w4 87900081391076690 338688418705385330 95212443593677038 175012394839647586)) (.seq (.w4 95634299746716958 60870980282027074 117169240023698270 356284221109643618) (.w4 115900214489189638 356140249488228946 375982147967584962 131911548641419798))) (.seq (.seq (.w4 134591067075846750 356287820474556414 126742125178954403 372746813759884822) (.w4 307022411034204786 356140249488228946 375988057783993570 117166100278846115)) (.seq (.w4 292672516052716310 20910390018772646 257593660432000906 126875328963871646) (.w4 311950602477447026 70937846285538 118721561397755926 356284221112783722)))) (.seq (.seq (.seq (.w4 132225599781014790 63826373057259402 174905110974638526 191339356370436293) (.w4 134765536211311966 115900794172680618 264552747741282898 234718990134873577)) (.seq (.w4 324305751364931001 116608171308031326 115760211481273754 175012394990373522) (.w4 95634299746716958 328132578745845758 372746813630523278 115900214489189638))) (.seq (.seq (.w4 356140249488228946 63826373057252526 174869926602549694 303934058759099247) (.w4 41729681236106570 71899919484242 87759806850374806 132508371935103078)) (.seq (.w4 356287820389622206 117308731771922786 774281755042326 375323171186483846) (.seq (.w4 234682688940214281 69460584205721514 389218455547875062 117174832097208746) (.w4 117308731771922786 307021788015430278 310959504162357778 375323171186478382)))))) (.seq (.seq (.seq (.seq (.w4 278423921145881681 15833961968762962 75652265073511934 307585652828734802) (.w4 3448689134217642 310967338164486146 117872983157443886 117308169372379022)) (.seq (.w4 132225599781014750 375982148015302538 35406899876045334 33284418302705902) (.w4 287783628953953282 774114176341673 114921649281770594 236655951604262115))) (.seq (.seq (.w4 11329623396124050 320256831850386110 36381849824465594 332212102025773058) (.w4 11340017368375282 125855760627862690 254949527156758386 171498630509433794)) (.seq (.w4 87197747077517998 116611014319605442 30329347521158223 194153809901456886) (.seq (.w4 33006456567307422 169385085885287674 177123543067333330 192184820807965694) (.w4 20337256431682962 257479258568458494 66079736168260230 41310324908951982))))) (.seq (.seq (.seq (.w4 116604069521329482 114773567196962670 62561286218778346 273245465127618242) (.w4 334466242497283770 96907765949990602 118722261296285462 94789428021896338)) (.seq (.w4 132232239890240518 117175334626859634 23760324201354034 115199559315820013) (.w4 192185362005300642 8374342299092370 168573478597889198 22873576356781257))) (.seq (.seq (.w4 51440267446001910 125467494491425050 171499832991482102 117169076665651878) (.w4 125749871761098494 213820552337762190 122375075159017754 8515088561412630)) (.seq (.w4 50315191833001994 256499297514362198 125749871567245046 33006783107635058) (.seq (.w4 71045470031098 87891285218235062 119698494705569302 114920798823582962) (.w4 89439311761713506 93382946660355758 100277605870536534 97744052137561370))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175714385715602706 273247200261508286 356284221094430394 62982919006259906) (.w4 97603305806040226 180360367857542246 41351007025694486 87929772446387689)) (.seq (.w4 314339905595051461 272538277201120714 194153576787182818 252873567803876250) (.w4 11471438892826897 69317012168317970 15132782653938290 285208541355934946))) (.seq (.seq (.w4 19492659721473486 492600555274542 180220274505746046 263820429888655094) (.w4 33289632277405698 372745920155034626 89439311760395526 66079873919422126)) (.seq (.w4 334465701329701294 117174148956751562 62279841306709302 97462559923966854) (.w4 329399048912444018 62561286113659526 174876334498711234 375982148076901170)))) (.seq (.seq (.seq (.w4 134726324107026966 389217510792304282 50176816701838678 76293951521198) (.w4 283101603298221994 175714312606778266 89439311761713506 118715557125361326)) (.seq (.w4 334465559572186966 117174148956751562 273247200261508406 356284221094430394) (.w4 62982919006259906 97603305806040226 180360367857542246 97505264879470358))) (.seq (.seq (.w4 15833961752764761 316456946435558930 41309427215306170 118715050044230302) (.w4 174876519398188134 180365964258906930 132225599781014150 375982147999180682)) (.seq (.w4 253680724156457494 36522789176415442 177400194648309766 197953485872505386) (.seq (.w4 196121291353294050 115900794242537586 253718130047257934 262132305879572141) (.w4 8374411152791190 114776767023218690 113789835131823514 119841508328410374)))))) (.seq (.seq (.seq (.seq (.w4 170649408077368598 102388380444328394 173042250339001454 317825912393501890) (.w4 288160353319591670 119838609246457090 124171128450385194 219483349463538374)) (.seq (.w4 200906580810733818 11471658286654362 18655351512173770 20904621873111242) (.w4 65797617033357194 93143905744783862 260296499439275465 14568973712694294))) (.seq (.seq (.w4 52143997794721890 50035739814068858 774071219852638 17945561129484294) (.w4 19774237755375674 178104144082698242 134765536211309490 124486128907258454)) (.seq (.w4 220193445206363418 372044814235012102 180358671288569090 114209109710932614) (.seq (.w4 60309610906978046 96899708593973002 16115862062306030 87190002976752970) (.w4 60872380433763078 180499451926219614 307021560466051894 372754712136060590))))) (.seq (.seq (.seq (.w4 224936103793469326 125049048796302278 11479891571055310 783760711945418) (.w4 256353882664927234 112671816409487398 351776854853094866 116601999407786310)) (.seq (.w4 60872380527347910 16115896568712030 173040364896716074 356284221350808834) (.w4 20903054094437638 114219340338235886 95351656367720190 100567666461838218))) (.seq (.seq (.w4 96909234797220714 3036246696108566 118014291729258266 199077289820490386) (.w4 118999411487740874 102388380441581358 117308272265602158 96898398623568906)) (.seq (.w4 20336839857211134 71900189622294 349064429404494998 292672516195977410) (.seq (.w4 8943296908955298 117174832033890626 20902409790499170 62990894576896494) (.w4 8973855364943182 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1716,7710708292616458907475189489774135342623444267508356641541558293531390563602688876548),(2524,2157943807367356372180088618468228373544259561460062347293),(1387,5132031527738700138764205131137163),(1879,190078063154504149851526308484255288709842931563208735),(1667,4594299279823377750258965657561580057047597084),(2159,1557195071539161196329814401605335512112705749000330141722),(2324,542280306682195985229682024587),(2044,856077048204823128416067838856603451513213514810034844587723627667466),(1450,5753918953563084988661135210744280577659363357),(624,628933991967070643579720777756),(1796,2452214377883314568917915997429628379153242305252162732037),(1242,5152239655196268665936589596926016),(1802,7194418223460264019183905851171734987660530631772183139155288814040163857985706393631),(738,298121418947041902324927578848975049457695),(2480,631420452508052561782709035147),(63,121912558915492966140209309444754760780609702531961189941134105805121502044189)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63827519731607305 257479237379492546 117877136228549186 99857067296139710) (.w4 118854237191211666 94790274299406218 213193584550021826 60872595198252845)) (.seq (.w4 328139463617090902 100005518717719562 125195825040501239 349102275531975158) (.w4 193587711832299398 50173187527611930 95352820433879042 117870715579205298))) (.seq (.seq (.w4 372746813630523278 132225599781014150 63826373057259402 103975156305308094) (.w4 327707265267737229 56226311588782726 310115345799512354 204140257305494038)) (.seq (.w4 17416610197209682 55103874507677585 17381081993249894 114775049143518330) (.w4 97744052152902950 239468493869622374 118715544233771330 8381102828979323)))) (.seq (.seq (.seq (.w4 320256831668060482 36381849824465594 327707432769224706 115759489827542522) (.w4 283097480121617286 20905025477477498 70300284643510014 327850957740247710)) (.seq (.w4 288163514416304946 372746895157045130 348958948344925870 329399714409811106) (.w4 118159994405850370 96899708597118190 375989569700696938 32446379955225723))) (.seq (.seq (.w4 11330598335487734 132225599781014750 103944786415658890 94792034994423574) (.w4 311207003057758742 257479237134523030 124206638238309015 356280514807797462)) (.seq (.w4 276066583358179830 320676644559461362 239468351878015570 18648797438088730) (.seq (.w4 257479258568458686 238209574371402374 356140249488228946 332636659463425198) (.w4 93382293549812418 78886662986729302 118863518523919826 103380943115592998)))))) (.seq (.seq (.seq (.seq (.w4 329399272009828034 173042250522896270 172906009661867722 63826373055288326) (.w4 260259280589629886 52143993225027494 774067031582854 18791102658447642)) (.seq (.w4 30473443662692646 208511894153800454 223709408353784754 170790807214293038) (.w4 199081499014664962 117164021346928018 20903096981989730 114219340338235886))) (.seq (.seq (.w4 332636659463425358 108159420594850498 118863518523918530 168959153752712486) (.w4 125186474818343614 97603305844056494 356282288575155090 173042250522887290)) (.seq (.w4 103944640367757002 62982918867456818 171251708777662230 124201836352446829) (.w4 15418153291557638 50454396018164226 282395265981023638 35964791451619062)))) (.seq (.seq (.seq (.w4 171207156741112278 89439311761713506 118152744610893486 87188890613523694) (.w4 350932429833309186 303363476834946354 104219088743631738 316170566572385426)) (.seq (.w4 97744051987223562 94792202568934502 307030304911722238 40321769460017038) (.w4 223672279433022346 50179191878786422 375991575471260078 356140249488228946))) (.seq (.seq (.w4 205733896429702610 20907280434402841 387521677176905479 307731338169357602) (.w4 70676094586614 381193412416444118 40185777860444486 125188733948334786)) (.seq (.w4 303363455155375410 78893011194029350 117169240049912834 180499408776931682) (.seq (.w4 356140249488228946 104219732990692526 63834602234389650 375983092964592322) (.w4 97744051916703410 103374345990769246 103944640367625922 40330660052931378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 774281875065859 239503493579348630 30473199167540829 118722940089606610) (.w4 265406591497866702 360891121081437 134761580631106658 50174622033583478)) (.seq (.w4 257479258568458770 375983093148885638 118715728675668562 71990075311328146) (.w4 327850957740247930 46804584517276466 132233739056385698 207518000132431223))) (.seq (.seq (.w4 233976480266654442 211116979322942 15129746016501762 287042064182608294) (.w4 134765536211309490 168960506621271814 127157748912430454 75652436690283090)) (.seq (.w4 108160554526777258 113797634665293710 89439311761709054 62983511736651438) (.w4 174869286425928942 329399714650720902 95633139915228850 103944640367625922)))) (.seq (.seq (.seq (.w4 40330660052931378 123787324878785539 258746733720314014 194147951500787970) (.w4 45109880494424074 253828463379946510 205411795407804282 168256806459611174)) (.seq (.w4 29352697832087714 310959504162357890 114212008794197250 116602956928715458) (.w4 71710959272446 117305179758206370 132223508223042070 356288425859950474))) (.seq (.seq (.w4 124063315179635331 116742650935187294 356143977627851794 1627785324504974) (.w4 252838717131948090 217513415684853202 299993588510074762 285208559689992294)) (.seq (.w4 119559646876998674 36522591713566610 19495743485706246 49193251913403026) (.seq (.w4 217517551597849906 6686437300574242 50173604098282174 70830469874914) (.w4 108157243015110050 110411714357298298 60870804168706046 104219088777579806)))))) (.seq (.seq (.seq (.seq (.w4 329406096931753262 117169235754945418 94792202517154978 132225599781014750) (.w4 62982983230367626 119847341155878678 288867806303589226 70577076115514)) (.seq (.w4 223142889235488778 356280797980072050 94790278368529666 132225599781022142) (.w4 100560532751460234 102388380444337298 173046111572141166 42574638581843915))) (.seq (.seq (.w4 177405039392260646 289149282482197418 351778697393671498 104077513788564890) (.w4 60870980303653534 328133051229211486 46514231719568530 117169240049913134)) (.seq (.w4 115902830065428834 356140249488228946 375982147967585454 103944021964295502) (.seq (.w4 112803928537145878 125752809250163062 251568529087595606 365146928969223574) (.w4 44123704598660682 284360101781249866 168677992525537302 39618971158913042))))) (.seq (.seq (.seq (.w4 73871323890754 288585069644949238 60870829914653542 97604431139245586) (.w4 337146658791295878 293510173103302338 173042018632011262 180358671288569090)) (.seq (.w4 89439311740736522 96901246430285486 119849445399135998 307022002966958954) (.w4 211884155536642930 195700917392319594 18656627205543046 351632638278174386))) (.seq (.seq (.w4 117870715541331094 117308272265602958 132223508200756234 375982147967584962) (.w4 175150976254419478 293508940433916354 53273001919358858 125893083030031678)) (.seq (.w4 19358562320713082 274795115164407122 43982095216087986 74481430626882) (.seq (.w4 310967338433052694 132223508220415238 15838312638385326 104226978569587182) (.w4 40996126 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1514,76435052117905003499666762309498150940),(1375,275392217633396930417049476949126839237262441758638128),(2211,296761785104160601984593312161753827893274),(123,525585124688556480561341256806270906886030700734577266029704674397411700567363408977784422410),(1985,2676318114844185759902688378726030874698391557),(1701,1373279151132537210659333741990204020263705752700016910364),(14,5753782833304812093205123423891901530798899204),(738,4158389196753946656667814116982815),(1244,34065524299808331011422738746096222237),(2085,34065524299808331011422733246323441693),(2498,36391774773808825967398386089291415581),(312,34861444673018719926829653319841910536323252343365568859147285669528283842993808867679668700635709469)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 175995645875791085 95217258246245706 70307014818206590 62561286328356082) (.w4 117166877792864022 375983092860390082 327850957740247842 351643487587341318)) (.seq (.w4 103944021962460354 251534419476947478 115197497655886934 81985512103946378) (.w4 116883830668201466 266908653375658506 78333943284270 177123543067466994))) (.seq (.seq (.w4 6545656986148462 118016731295847102 62281709617351314 95634183605919598) (.w4 60870980259088334 332636234242002206 29776710069724262 175156761521095106)) (.seq (.w4 113789835056581826 180358671514409586 132225599781014150 62982983230367626) (.w4 307587117647595286 371728237564988298 340206652261737554 314480033083106386)))) (.seq (.seq (.seq (.w4 314515994930515106 351491879614877201 117870715316411542 375983092910860174) (.w4 281239070594892370 78226544205574 46796127858662386 197815243751493138)) (.seq (.w4 97603305809316510 126030904322892902 75655357255852778 103944021964557754) (.w4 96899682789954410 117169235754945710 180358671288576354 115908795951680134))) (.seq (.seq (.w4 356140249488228946 122091044931933035 117313632555440754 375991575471268374) (.w4 356138943749885614 356284693706090203 375983092910984450 356136706100232786)) (.seq (.w4 99293027609544010 180505842627315394 174877008811332406 16158996370498706) (.seq (.w4 288160499441017673 356278405943856462 117316170896444674 132225599781020182) (.w4 11364898092427146 47929896002986589 366666992307867022 223149340255390598)))))) (.seq (.seq (.seq (.seq (.w4 307030305184095878 366730367609414070 266914081947068849 15841477947887350) (.w4 119846765393684662 238201671533012670 174869058752685966 307022411034075266)) (.seq (.w4 132234344662109442 389210797750780227 89442146662681998 117167539242737794) (.w4 117871681969531234 288204561361347730 224558007995665041 288163076355201138))) (.seq (.seq (.w4 60871993902173070 328131573759937374 117169239828669586 307021723675732322) (.w4 375982126517390558 309133408937484287 72412408034037014 95915508241991346)) (.seq (.w4 50183418050579090 121949035900635610 33288043139506178 122091233623483394) (.seq (.w4 20902409849213746 288161933983156718 292815217243524442 117173328636225418) (.w4 174870364753439074 61155698204640419 99997054524922142 94792206870844214))))) (.seq (.seq (.seq (.w4 87161335151396610 327854660036266974 87752562325529746 351459371949167410) (.w4 217377453981895882 20345498577346722 69457019547090966 63124300521213206)) (.seq (.w4 15841112845517310 41731343465513882 11333038130536886 117173328636223618) (.w4 132223508275341666 356288425859950474 103797168489406099 112699196775140126))) (.seq (.seq (.w4 110411998036037001 329406096712861378 32448136471453330 41731343465513410) (.w4 292804690380136446 372746813630392206 307024334956997054 356140249488228946)) (.seq (.w4 307133320879481270 327147772870339274 170654257275149386 303641769037204782) (.seq (.w4 123639809920271414 117174827764220254 174870003911953670 47932589121937538) (.w4 293904434981179054 15840481515607230 269164292860091658 117316170659079250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 634506364002838 356280823729168458 356140249488228946 253546267076756563) (.w4 126735038249895218 227505751373587090 69319941436542122 12599740029018914)) (.seq (.w4 290834039017244418 333902420594197842 97603305814825586 126884219554702438) (.w4 315325858102316474 375983780105627530 356280626239177782 172901341224181890))) (.seq (.seq (.w4 50138919144723462 32588874280271874 307160756011336130 307022411052551702) (.w4 37939621609800274 356282288541076830 177403715547532974 254808703939848906)) (.seq (.w4 118717279119941782 115194791731989726 63124343491732226 257480959554130675) (.w4 322085930456383502 112664227090072402 327850957740248130 126035628786918546)))) (.seq (.seq (.seq (.w4 63124635551992254 315325858102316474 303650066918212662 117169235754947434) (.w4 307024334956997054 356140249488228946 102389785087087467 173046794609429294)) (.seq (.w4 262698269924103178 337428825311219382 117308169134352270 356140249424401418) (.w4 118713993531952326 106893156865346350 89442210815347394 307024167691160198))) (.seq (.seq (.w4 262698270150994366 99441732261973666 20903096985134990 106893745542467246) (.w4 115902658217446082 307030304940558830 53552303641569634 317018938711540994)) (.seq (.w4 70375352376894 257489790069056610 168256772065398022 170363247378081383) (.seq (.w4 58195039669393178 352451466821726 41174037105811206 113791364226028226) (.w4 20907872986664198 119276779252319570 210197239414721822 33004631143157366)))))) (.seq (.seq (.seq (.seq (.w4 272680260528570378 134761550482578478 103800058902549138 378803301727276706) (.w4 74954345648950814 84235413434598738 95633380414268718 60307879980762966)) (.seq (.w4 97322956143658690 356287648692898518 117308272265597746 356140249424401414) (.w4 118713993531952326 174868294319279070 375983092885032158 350545406308983318))) (.seq (.seq (.w4 291969748803849969 257479258568458818 356280548899234438 106893745230253314) (.w4 94790235372849858 356136697814133182 15833962004649275 289145369583591771)) (.seq (.w4 113092653261619794 88596854020049482 207383790928858762 15270621198884482) (.seq (.w4 178252788830896134 118008583827428266 117167612022167146 15836478743842054) (.w4 84234631717522014 60317646770341586 61152781947833038 74948637575809754))))) (.seq (.seq (.seq (.w4 97603305809317558 180360367872746598 300415041710524158 96901022870864718) (.w4 372746130677499686 76818353034822226 62285158419472401 40471857098326018)) (.seq (.w4 76780647292147306 132506632537443894 62560732097618266 327850957740246870) (.w4 114922855885903162 238201671631573810 20905021130614670 62983511736651438))) (.seq (.seq (.w4 64390358107098414 94789427966972778 350553274627860926 180499301611018637) (.w4 337455445213906726 99999352202007789 94790278368537186 124311754290301742)) (.seq (.w4 96903127410222454 251005398779733367 254524677676536478 299990312331841118) (.seq (.w4 381191019939434146 74391412872388522 124345571768600494 71990144035917478) (.w4 355043158 0 0 0))))))))
def a24 : List (Nat × Nat) := [(2085,318538693370761202698306166119104133562507),(2234,39050271342583613339932353872016801931),(2479,7012983178897526868636656129658606274510310789612447842911541983556272138),(623,77076658875823164675563659),(800,153542988070075409158906013),(1242,61964827727585234941386816),(759,42207857223894765531650946375802413198),(2134,344185718227088472941135257645),(46,7131639731718129669812096999763088837263995878621267525500933),(545,190088477234655750431930428363976441783760660864557085),(2490,5152239655196268607380446511628317),(1249,581898014827530522646556156043),(2397,2620635682578703741351963482678822357206253596),(2708,11363281536980476937828608626842798730797510123455984489506890198847125694686939276918795349107969943687647554593506067611658)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60870804164127313 327850957774195418 173042018632017270 20905021130607778) (.w4 114211983267794606 96901022870865662 89442210918237990 372752607730403974)) (.seq (.w4 362332483384747754 117870681055759850 117308272436258698 115899286698396638) (.w4 307030304940558830 54825838765255010 180079116361467415 134764153223451586))) (.seq (.seq (.w4 71900079004738 254560394529414562 257488054818774789 29916545418067970) (.w4 128004853983413554 381756263552586622 95638890902521774 327850957740246870)) (.seq (.w4 350517011947792442 114211428984884526 372746813630392206 94792202517154978) (.w4 132225599781014750 307024167403988874 363465650388445630 117450955547938186)))) (.seq (.seq (.seq (.w4 115900214542928862 375982165172093522 115056932215131534 372752607489495914) (.w4 356287648719244546 228349622451087343 78891219865901442 389635432666041646)) (.seq (.w4 117174831875295170 307022411052558690 356140249488228946 174869840524289374) (.w4 262698270159513322 121106737088105866 372746813801179898 20908886601181630))) (.seq (.seq (.w4 115063765268367854 315298972779877226 87198687457378654 329406096712861378) (.w4 356139721437423598 375983775862564750 307024334956990126 359700532643040454)) (.seq (.w4 315326042843850697 73960185292459210 60878419398825370 106893247156524054) (.seq (.w4 173047614974272622 117308732013088002 89442210843661322 100708649033598758) (.w4 375985536703210006 121114266075698199 73820177841562215 107596857195307346)))))) (.seq (.seq (.seq (.seq (.w4 344177043550047482 309834738401613842 372746813801170258 132225599781014790) (.w4 350508679803643786 69885532533368814 257479237140288362 117879120671214894)) (.seq (.w4 108440642296654155 132516077112593898 100699805538003274 174868294336194446) (.w4 180964201791955478 74017349639937 50178603594091978 216814577098098542))) (.seq (.seq (.w4 125188235895049618 115194018724516698 78886096281737238 124342728749287358) (.w4 173047614956047706 180499409018096898 115063765164690054 350518188916934438)) (.seq (.w4 97744052132849646 97603305816656302 180360367863178342 89442709016224278) (.seq (.w4 184860333989595567 212036332749314 50174450170003458 131804401110688078) (.w4 37938376197865830 115760585047083078 63122874856187182 173047614687218094))))) (.seq (.seq (.seq (.w4 117308169372372226 89439312002615942 350512051577491118 97744052132842798) (.w4 327850957740247038 307024335008764950 125328659967674799 97744051907268262)) (.seq (.w4 356287927728940134 180501332977455922 307024167403981446 173891476193257918) (.w4 122098938866502622 356280548871711554 94790278609702146 132225599781014750))) (.seq (.seq (.w4 307024167403982022 29769537494002110 315292680873912302 118719838989779294) (.w4 172906877322732690 117316170896444674 132223508398412806 356147190086837994)) (.seq (.w4 173891476026788334 97779335070682078 117446591689985369 32616907531782575) (.seq (.w4 252417820201129849 73398167403564790 132508170024330318 50180102412895134) (.w4 257479804029305986 310959504162359726 100699805460532526 372746813801172246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20903054035586210 115063765268367854 375989569775273766 180929017178302186) (.w4 257480959554128687 322085930456383502 227506258106188626 74521657636620206)) (.seq (.w4 132508071287392254 118715050224584386 180921114636657766 356287648722518466) (.w4 375991575471264562 20908886659894534 174877197819382254 223704005145831147))) (.seq (.seq (.w4 46796449709756150 349384562564342558 108301030007310410 335458448891520706) (.w4 332637054599628738 114211428943996374 94790278371682190 356140249488228946)) (.seq (.w4 350509796738139942 134731199142368106 6826620939739154 229757671329301630) (.w4 108309388198356682 372746813801172246 20908886601174178 115063765268367854)))) (.seq (.seq (.seq (.w4 335458096448998594 108344155829511914 108307549757449633 174875699065070962) (.w4 348827444051945194 62990426424413650 115203256141448998 172906872919754810)) (.seq (.w4 180358671305739522 91130605409077894 307029068023801202 174877026229365182) (.w4 328134760733903391 61153567663924526 335451804571077150 94792206864033678))) (.seq (.seq (.w4 350509796738139942 322052796143309674 99438893288980482 117869779264277806) (.w4 356279909173896430 20903054014614786 116604091091584806 300801349548048834)) (.seq (.w4 99574012950416586 121248823063022094 102398413710100162 329406105321670594) (.seq (.w4 372746813630523278 115056433804152070 100982805409761062 174877026207337714) (.w4 114916194649836014 113973049922880334 121245348458338689 356280549169503382)))))) (.seq (.seq (.seq (.seq (.w4 117316170896444674 119841482802004562 174877026209965294 114916194649836014) (.w4 191872272797207854 268323879192561222 121956045237583874 117174831878445434)) (.seq (.w4 332636710911937798 29769485751093742 113930619960239422 94797395338398986) (.w4 111968146154653478 389641741728941762 389676290522944306 356148104911594241))) (.seq (.seq (.w4 117308732016102658 115203256382235158 73961349141307166 102396832904185602) (.w4 356146266959710146 117308272265602958 64390912166269962 335457954758732222)) (.seq (.w4 307021560461731562 120228559244562094 125154512820967238 356280750762828738) (.seq (.w4 356136852435963138 217375502991461710 274794058680046254 120270163429625082) (.w4 40604296765707834 774058350805570 117870307519437974 118714036394724514))))) (.seq (.seq (.seq (.w4 121254969199627506 89448911214160706 356147087155734250 132232239890238722) (.w4 78513157155262 125189786500662158 124486038843102490 20903096985134990)) (.seq (.w4 119849445399661766 118722939857210166 184867077003840847 70375203340850) (.w4 116888971875785978 69174655290903798 71989482403335502 97606746178520770))) (.seq (.seq (.w4 87188031835153806 121254969199624550 332644944453373230 350509796700389826) (.w4 356282288375531302 180358671291716402 20910991311833734 174912382191471086)) (.seq (.w4 284083948262859317 73287455409878 102820535722904174 329406105321671518) (.seq (.w4 180499408780071734 114209934256180446 295066646696004290 313070545029367186) (.w4 3138637597998 0 0 0))))))))
def a25 : List (Nat × Nat) := [(389,172883050476393627166112016546982491635717),(1808,104501592761724790916808035338941859436240728740870427929089531946),(2201,20280643624159100405654038849425037214322620858384),(694,345766766378143442750041969766018942451851),(231,4103682864684650409906257043919305410175434799),(2363,2843626800677989287402184996747702505298157615),(1242,7564065884712980979776),(688,12756542097143465194293488598754208067177847620839039104835629),(730,31583668431240042885357161895953168745792807534720634084847092046378975266427692736815120)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 117167444481215337 33285053886958854 312931572740426603 356139351869956818) (.seq (.w4 132234344516233570 133771998727441670 174875724854270578 344141482031516894) (.w4 71530579566786 314481927096702482 344457960008650030 117167444481214566))) (.seq (.w4 307021723616880994 47930630616711762 307867338174697134 124765709803130078) (.seq (.w4 356284221166521194 387806260591045054 117877630256359446 288276580367142150) (.w4 115898492319505518 46799291911603122 253823219382690222 334044051585173194)))) (.seq (.seq (.w4 361072216492286754 94792202568928918 124767294853163454 121526892364893034) (.seq (.w4 50178779407517798 115906716937289730 47932490291809542 356282288490221274) (.w4 356140249488228946 187534122967796587 117174011536548486 193977167552646306))) (.seq (.w4 118719817690842278 36522789179561170 19774237736894486 192180177837561110) (.seq (.w4 325456612200351122 33286724654137410 375991575486727506 307022411034204786) (.w4 307874124315165266 133808896613487466 295063826122087665 215546268820377334))))) (.seq (.seq (.seq (.w4 103794445305843414 313080831440653618 329399899094715282 372746813761587646) (.seq (.w4 307022410924239294 311814773989114450 115902658444208014 18340634686196206) (.w4 134762757421467042 118861478307627802 174729244773652074 63834787135559470))) (.seq (.w4 117167667941017342 375983092910991714 117868129804550738 95635206010637098) (.seq (.w4 102388380448787122 173046111572141166 115906716907277506 313778239667898862) (.w4 356141551111838322 11056180267354803 96338296146559042 216113281891369134)))) (.seq (.seq (.w4 89442211042109886 356284221295890070 307028883327882090 181065631478090947) (.seq (.w4 63132108776610674 95634299572784602 328132578745846534 372746813630522514) (.w4 94792207034686066 89442211105546774 180540588941972330 272686947539419701))) (.seq (.w4 195700913005207678 15833605270347882 217373127790264830 292666963677351042) (.seq (.w4 777077714388658 69457002367224570 94790295536077822 71277245956606) (.w4 20900507025481122 117167539021621694 274053968265947018 46796127761144818)))))) (.seq (.seq (.seq (.seq (.w4 60872333220450006 124766676392807126 266908648830075726 15833957598039342) (.seq (.w4 307867338435923606 115897959626121886 307022410870360558 356287820408098478) (.w4 375991575471264562 126461629217938035 302665806619680938 121678843768407826))) (.seq (.w4 117174827752292706 132791247079935138 375982594932680590 130682018694865303) (.seq (.w4 116047295712138990 356280883923068810 130684557024730147 75227947991368446) (.w4 253404051972753390 62282319500612410 329116474150554538 60309610856646646)))) (.seq (.seq (.w4 17953498309405110 121667561053816594 11903581559792614 69323050755359626) (.seq (.w4 78470381906626306 216105886182346318 177544437033405694 375984252608515830) (.w4 117069278996401818 69737364977822293 126454555401456078 369228514056277730))) (.seq (.w4 20626612680860722 238201774933347582 132791247079935718 356288327114893758) (.seq (.w4 358669852116028671 40182475127989194 21332709683043102 128854682021593590) (.w4 238201671631579018 41452612882205986 177825929124975278 44263660466146970))))) (.seq (.seq (.seq (.w4 58196392413430234 494168241668106 132797294518797574 317540400484132750) (.seq (.w4 126456148776650510 280852926204284290 34975041873708350 45247113244246030) (.w4 377817993066906890 131522754296614190 238203479864715146 132791247079935718))) (.seq (.w4 131565841592428430 381585788862802165 302659682000504898 356287820294324830) (.seq (.w4 375982311176481122 130641762992195406 40187259734006982 71717078636104906) (.w4 60872058306500282 118299924525024946 51159135836373830 298015563694802486)))) (.seq (.seq (.w4 69180406183821822 117174827814555146 255379599710293470 177686218133672886) (.seq (.w4 134760240380839066 238209673170195390 55989711546027674 60309529257776037) (.w4 377819247468025534 69174182939396286 128856442848741154 34695602940610306))) (.seq (.seq (.w4 374432090245890558 131520143031082202 41451302908531378 134198613413532606) (.w4 172906877485911742 113797634665288502 343297392247384510 50178706408408546)) (.seq (.w4 5982436338369810 633320886568034 290841950667482086 11892972793037706) (.w4 165385142 0 0 0)))))))
def a26 : List (Nat × Nat) := [(2565,1342621008315691523107946115583494648355668107125533671441),(272,699662751974778551245393245372317484556319),(1332,48964341767360848764083468298230605435507214491690),(211,702361582820386010130562709837977001123869),(673,190835122073202566624069522464212329106210050036588575),(1692,923347886317502528),(2149,318538527217279064673491696697510757670941),(1800,796740045357496298001746692826735205744097993059250090281727587933038716393881631),(2624,345749982704206445702552979196021527912479),(509,89727048104678575404611183423575826481),(808,628935807200749217764233576545),(1261,7012983143926939224908798426581315493135762671776117320827914336573030405)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 57 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b8428482c0ff61fa03dc077c8d6519ec2c8853e8a7714e6298c52c87d20e701c7038987090d7a1a3831706270b7e15f42b405600aba14f029c047b089210d020403fa07940e741b40303059207f809d81300164006800c8014 else (if page < 2 then 0x285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed else 0x28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d)) else (if page < 5 then (if page < 4 then 0x295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d else 0x29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad) else (if page < 6 then 0x2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed else 0x2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d))) else (if page < 10 then (if page < 8 then 0x2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604abf957d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d else (if page < 9 then 0x2bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af else 0x2c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f0)) else (if page < 12 then (if page < 11 then 0x2cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b189630 else 0x2d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b389670) else (if page < 13 then 0x2de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d52da85b4cb6916d12da05b3cb6716cd2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b0 else 0x2e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f2)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b999732 else (if page < 16 then 0x2f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4c5e94bd217a32f445e84bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb99772 else 0x2fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b4)) else (if page < 19 then (if page < 18 then 0x306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d1819302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f4 else 0x30ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307060dcc1b1835) else (if page < 20 then 0x316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b9876 else 0x31f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6a98d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7))) else (if page < 24 then (if page < 22 then 0x327464e4c9c1937326c64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b99163228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f9 else (if page < 23 then 0x32f865eccbd197932f065dccbb197532e865cccb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993b else 0x337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d)) else (if page < 26 then (if page < 25 then 0x33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd else 0x347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe) else (if page < 27 then 0x34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e else 0x357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a20d439a86350a6a10d419a8235026a00d3f9a7e))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf else (if page < 30 then 0x367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff else 0x36fe6df8dbe9b7c36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f)) else (if page < 33 then (if page < 32 then 0x377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b80 else 0x38006ffcdff1bfd37f86fecdfd1bf937ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0) else (if page < 34 then 0x38827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c093810701ce031c053808700ce011c01 else 0x39047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c42))) else (if page < 38 then (if page < 36 then 0x39847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c83 else (if page < 37 then 0x3a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398c7314e621cc3 else 0x3a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d04)) else (if page < 40 then (if page < 39 then 0x3b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a752cea51d493a90751cea31d45 else 0x3b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d86) else (if page < 41 then 0x3c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e4efc1df73bec77d4efa1df33be477c4ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc6 else 0x3c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e08)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d0e7a18f429e843d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e48 else (if page < 44 then 0x3d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e88 else 0x3e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec8)) else (if page < 47 then (if page < 46 then 0x3e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f09 else 0x3f147e24fc41f873f0c7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f49) else (if page < 48 then 0x3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b else 0x40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc))) else (if page < 53 then (if page < 51 then (if page < 50 then 0x409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407880ed01d2039407080dd01b2035406880cd0192031405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c else 0x411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e) else (if page < 52 then 0x41a28341067a0ce4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04c2097412c825504a209341248245048208f else 0x42228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d2)) else (if page < 55 then (if page < 54 then 0x42a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a112 else 0x432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a152) else (if page < 56 then 0x43a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192 else 0x442a8851109a21244228841107a20e441a883110522094410881d10322054408880d1012201440087fd0fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87750ee21db43b487650ec21d743ac87550ea21d3)))))) else (if page < 85 then (if page < 71 then (if page < 64 then (if page < 60 then (if page < 58 then 0x44ac895512a225344a48945128224f449c8935126224a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216 else (if page < 59 then 0x452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca257 else 0x45ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298)) else (if page < 62 then (if page < 61 then 0x462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d8 else 0x46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e2339466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a32446468c89190a320463e8c7918ea31c46368c6918ca318) else (if page < 63 then 0x47368e691cca398472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36346c48d851b0235f46bc8d751ae235b else 0x47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b447668ec91d8a3b0475e8eb91d6a3ac47568ea91d4a3a8474e8e991d2a3a447468e891d0a3a0473e8e791cea39c))) else (if page < 67 then (if page < 65 then 0x4836906920ca418482e905920aa41448269049208a410481e9039206a40c48169029204a408480e9019202a40448069009200a40047fe8ff91fea3fc47f68fe91fca3f847ee8fd91faa3f447e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc else (if page < 66 then 0x48b8916d22d245948b0915d22b245548a8914d229245148a0913d227244d4898912d22524494890911d22324454888910d2212441488090fd21f243d487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a9214a428484e9099212a42448469089210a420483e907920ea41c else 0x4938926d24d24994930925d24b24954928924d24924914920923d247248d4918922d24524894910921d24324854908920d2412481490091fd23f247d48f891ed23d247948f091dd23b247548e891cd239247148e091bd237246d48d891ad235246948d0919d233246548c8918d231246148c0917d22f245d)) else (if page < 69 then (if page < 68 then 0x49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930525fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a125324a54948928d25124a14940927d24f249d else 0x4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df) else (if page < 70 then 0x4abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a449485290251f else 0x4b40967d2cf259d4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b925714ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a560)))) else (if page < 78 then (if page < 74 then (if page < 72 then 0x4bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a1 else (if page < 73 then 0x4c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e1 else 0x4cc2998132fa65e4cba997132da65a4cb2996132ba6564caa9951329a6524ca29941327a64e4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a622)) else (if page < 76 then (if page < 75 then 0x4d4c9a91351a6a24d429a8134fa69e4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d34326844d069a09340a6804cfe99f933ea67c4cf499e533c26774cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a6664cca9991331a662 else 0x4dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826cf4d9c9b3536626cb4d949b2536426c74d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b34d649ac535826af4d5c9ab535626ab4d549aa535426a7) else (if page < 77 then 0x4e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937e26fb4df49be537c26f74dec9bd537a26f34de49bc537826ef4ddc9bb537626eb4dd49ba537426e7 else 0x4ece9d993b2a7644ec69d893b0a7604ebe9d793aea75c4eb69d693aca7584eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a728))) else (if page < 81 then (if page < 79 then 0x4f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f0e9e193c2a7844f069e093c0a7804efe9df93bea77c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a7704ede9db93b6a76c4ed69da93b4a768 else (if page < 80 then 0x4fd29fa13f3a7e64fca9f913f1a7e24fc29f813efa7de4fba9f713eda7da4fb29f613eba7d64faa9f513e9a7d24fa09f3d3e727cd4f989f2d3e527c94f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a9 else 0x505aa0b1415a82a5052a0a1413a826504aa091411a8225042a08140fa81e503aa06d40d28195030a05d40b28145026a049407a80e501aa031405a80a5012a021403a806500aa011401a8025002a0013ffa7fe4ffa9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea)) else (if page < 83 then (if page < 82 then 0x50dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a85f50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541da83a5072a0e141ba836506aa0d1419a8325062a0c1417a82e else 0x5162a2c1457a8ae515aa2b1455a8aa5152a2a1453a8a6514aa291451a8a25142a28144f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44328855108a20d44128815100a1fd43f287d50f8a1e943ca87850eea1d943aa87450e6a1c9438a870) else (if page < 84 then 0x51e2a3c1477a8ee51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de51baa37146da8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8ca5192a321463a8c6518aa311461a8c25182a30145fa8be517aa2f145da8ba5172a2e145ba8b6516aa2d1459a8b2 else 0x5262a4c1497a92e525aa4b1495a92a5252a4a1493a926524aa491491a9225242a48148fa91e523aa47148da91a5232a46148ba916522aa451489a9125222a441487a90e521aa431485a90a5212a421483a906520aa411481a9025202a40147fa8fe51faa3f147da8fa51f2a3e147ba8f651eaa3d1479a8f2))))) else (if page < 99 then (if page < 92 then (if page < 88 then (if page < 86 then 0x52e4a5c54b8296f52dca5b54b6296b52d4a5a54b4296752cca5954b2296352c4a5854b0295f52bca5754ae295b52b4a5654aba95652aaa5514a9a95252a2a5414a7a94e529aa5314a5a94a5292a5214a3a946528aa5114a1a9425282a50149fa93e527aa4f149da93a5272a4e149ba936526aa4d1499a932 else (if page < 87 then 0x5366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d229a35344a6854d0299f533ca6754ce299b5334a6654cc2997532ca6554ca29935324a6454c8298f531ca6354c6298b5314a6254c42987530ca6154c229835304a6054c0297f52fca5f54be297b52f4a5e54bc297752eca5d54ba2973 else 0x53eca7d54fa29f353e4a7c54f829ef53dca7b54f629eb53d4a7a54f429e753cca7954f229e353c4a7854f029df53bca7754ee29db53b4a7654ec29d753aca7554ea29d353a2a7414e7a9ce539aa7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b4)) else (if page < 90 then (if page < 89 then 0x5470a8dd51b2a355468a8cd5192a315460a8bd5172a2d5458a8ad5152a295450a89d5132a255448a88d5112a215440a87d50f2a1d5438a86d50d2a195430a85d50b2a155428a84d5092a115420a83d5072a0d5418a82d5052a095410a81d5032a055406a809500aa0053fea7f94fea9fc53f6a7e94fca9f7 else 0x54f2a9e153baa7654eaa9d1539aa7254e2a9c1537aa6e54daa9b1535aa6a54d2a9a1533aa6654caa991531aa6254c2a98152faa5e54baa97152daa5a54b2a96152baa5654aaa951529aa5254a2a941527aa4e549aa931525aa4a5492a921523aa46548aa911521aa425480a8fd51f2a3d5478a8ed51d2a39) else (if page < 91 then 0x5572aae155baab6556aaad1559aab25562aac1557aaae555aaab1555aaaa5552aaa1553aaa6554aaa91551aaa25542aa8154faa9e553aaa7154daa9a5532aa6154baa96552aaa51549aa925522aa41547aa8e551aaa31545aa8a5512aa21543aa86550aaa11541aa825502aa0153faa7e54faa9f153daa7a else 0x55f8abed57d2af955f0abdd57b2af555e8abcd5792af155e0abb9576aaec55d6aba9574aae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad855aeab5956aaad455a6ab49568aad0559eab39566aacc5596ab29564aac8558eab19562aac35584ab055602abf557caaf555daaba))) else (if page < 95 then (if page < 93 then 0x567aacf159dab3a5672ace159bab36566aacd1599ab325662acc1597ab2e565aacb1595ab2a5652aca1593ab26564aac91591ab225642ac8158fab1e563aac7158dab1a5632ac5d58b2b155628ac4d5892b115620ac3d5872b0d5618ac2d5852b095610ac1d5832b055608ac0d5812b015600abfd57f2afd else (if page < 94 then 0x56fcadf55be2b7b56f4ade55bc2b7756ecadd55ba2b7256e2adc15b7ab6e56daadb15b5ab6a56d2ada15b3ab6656caad915b1ab6256c2ad815afab5e56baad715adab5a56b2ad615abab5656aaad515a9ab5256a2ad415a7ab4e569aad315a5ab4a5692ad215a3ab46568aad115a1ab425682ad0159fab3e else 0x577eaef95deabbc5776aee95dcabb8576eaed95daabb45766aec95d8abb0575eaeb95d6abac5756aea95d4aba8574eae995d2aba45744ae855d02b9f573cae755ce2b9b5734ae655cc2b97572cae555ca2b935724ae455c82b8f571cae355c62b8b5714ae255c42b87570cae155c22b835704ae055c02b7f)) else (if page < 97 then (if page < 96 then 0x580ab011601ac025802b0015ffabfe57faaff15fdabfa57f2afe15fb2bf557e8afc55f82bef57dcafb55f62beb57d4af9d5f32be557c8af8d5f12be157c0af795eeabdc57b6af695ecabd857aeaf595eaabd457a6af495e8abd0579eaf395e6abcc5796af295e4abc8578eaf195e2abc45786af095e0abc0 else 0x588eb119622ac445886b109620ac40587eb0f961eac3c5876b0e961cac38586eb0d961aac345866b0c9618ac30585cb0b56162c2b5854b0a56142c27584cb0956122c235844b0856102c1f583cb07560e2c1b5834b06560c2c17582cb05560a2c135824b0456082c0f581cb0356062c0b5814b025603ac06) else (if page < 98 then 0x5910b21d6432c855908b20d6412c815900b1fd63f2c7d58f8b1ed63d2c7958f0b1dd63b2c7558e8b1cd6392c7158e0b1bd6372c6d58d8b1ad6352c6958d0b19d6332c6558c8b18d6312c6158c0b17d62f2c5d58b8b16d62d2c5958b0b15d62b2c5558a8b14d6292c5158a0b13d6272c4d5896b129624ac48 else 0x5990b31d6632cc55988b30d6612cc15980b2fd65f2cbd5978b2ed65d2cb95970b2dd65b2cb55968b2cd6592cb15960b2bd6572cad5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9d5938b26d64d2c995930b25d64b2c955928b24d6492c915920b23d6472c8d5918b22d6452c89)))) else (if page < 106 then (if page < 102 then (if page < 100 then 0x5a20b43d6872d0c5a16b429684ad085a0eb419682ad045a06b409680ad0059feb3f967eacfc59f6b3e967cacf859ecb3d567a2cf359e4b3c1677acee59dab3b1675acea59d2b39d672ace459c6b3896702cde59bab37166d2cd959b0b35d66b2cd559a8b34d6692cd159a0b33d6672ccd5998b32d6652cc9 else (if page < 101 then 0x5aacb5556aa2d515aa0b53d6a72d4d5a98b52d6a52d495a90b51d6a32d455a88b50d6a12d415a7eb4f969ead3b5a74b4e569bad365a6ab4d1699ad325a62b4c1697ad2e5a5ab4b1695ad2a5a52b4a1693ad265a4ab491691ad225a42b48168fad1e5a38b46d68d2d195a30b45d68b2d155a28b44d6892d11 else 0x5b34b6656cc2d975b2cb6556ca2d935b24b6456c82d8f5b1cb6356c62d8b5b14b6256c42d875b0cb6156c22d835b04b6016bfad7e5af8b5ed6bd2d795af0b5dd6bb2d755ae8b5cd6b92d715ae0b5bd6b72d6d5ad8b5ad6b52d695ad0b59d6b32d645ac6b5896b0ad605abeb5796aead5b5ab4b5656ac2d57)) else (if page < 104 then (if page < 103 then 0x5bb8b76d6ed2dd95bb0b75d6eb2dd55ba8b74d6e92dd15ba0b73d6e72dcd5b98b72d6e52dc95b90b71d6e32dc55b86b7096e0adc05b7eb6f96deadbc5b76b6e96dcadb85b6eb6d96daadb45b66b6c96d8adb05b5eb6b96d6adac5b56b6a96d4ada85b4eb6996d2ada45b44b6856d02d9f5b3cb6756ce2d9b else 0x5c40b87d70f2e1d5c38b86d70d2e195c30b85d70b2e155c24b8457082e0e5c1ab831705ae0a5c10b81d7032e055c08b80d7012e015c00b7fd6ff2dfd5bf8b7ed6fd2df95bf0b7dd6fb2df55be8b7cd6f92df15be0b7bd6f72ded5bd8b7ad6f52de95bd0b79d6f32de55bc8b78d6f12de15bc0b77d6ef2ddd) else (if page < 105 then 0x5cceb999732ae645cc6b989730ae605cbeb97972eae5c5cb6b96972cae585caeb95972aae545ca6b949728ae505c9eb939726ae4c5c96b929724ae485c8eb919722ae445c86b909720ae405c7eb8f971eae3c5c76b8e971cae385c6ab8d1719ae325c62b8b9715ae2a5c50b89d7132e255c48b88d7112e21 else 0x5d50ba9d7532ea55d48ba8d7512ea15d40ba7d74f2e9d5d38ba6d74d2e995d30ba5d74b2e955d28ba4d7492e915d20ba3d7472e8d5d18ba2d7452e895d10ba1d7432e855d08ba0d7412e815d00b9fd73f2e7d5cf8b9e973cae785ceeb9d973aae745ce6b9c9738ae705cdeb9b9736ae6c5cd6b9a9734ae68))) else (if page < 110 then (if page < 108 then (if page < 107 then 0x5dd0bb9d7732ee55dc8bb8d7712ee15dc0bb7d76f2edd5db8bb6d76d2ed95db0bb5d76b2ed55da8bb4d7692ed15da0bb3d7672ecd5d98bb2d7652ec95d90bb1d7632ec55d88bb0d7612ec15d80bafd75f2ebd5d78baed75d2eb95d70badd75b2eb55d68bacd7592eb15d60babd7572ead5d58baad7552ea9 else 0x5e54bca57942f275e4cbc957922f235e44bc857902f1f5e3cbc7578e2f1a5e32bc5d78b2f155e28bc4d7892f115e20bc3d7872f0d5e18bc2d7852f095e10bc1d7832f055e08bc0d7812f015e00bbfd77f2efd5df8bbed77d2ef95df0bbdd77b2ef55de8bbcd7792ef15de0bbbd7772eed5dd8bbad7752ee9) else (if page < 109 then 0x5edebdb97b6af6c5ed6bda97b4af665ecabd917b1af625ec0bd7d7af2f5d5eb8bd6d7ad2f585eaebd597aaaf545ea6bd497a8af4f5e9cbd357a62f4b5e94bd257a42f475e8cbd157a22f435e84bd057a02f3f5e7cbcf579e2f3b5e74bce579c2f375e6cbcd579a2f335e64bcc57982f2f5e5cbcb57962f2b else 0x5f72bedd7db2fb45f66bec97d8afb05f5ebeb97d6afac5f56bea97d42fa75f4abe917d1afa25f3ebe797ceaf9a5f32be617cbaf965f2abe517c9af925f22be417c7af8e5f1abe317c5af8a5f12be1d7c2af845f06be097c0af805efebdf97beaf7c5ef6bde97bcaf785eeebdd97baaf745ee6bdc97b8af70)) else (if page < 112 then (if page < 111 then 0x75b2e355d4d3a5674d0db75bb135ae7198dc5dcf93a3c6d36dcbdcf6b32169f0c795d1f3aa56394d67dc7c350a6e5ccbfdc9ebaed6308e6098f1b20371e6e9b1c2cb2586e7ae821c26396072f0ebe981eb7346f88ec41d8aba286026bf3d7e6afcc5f94bf217e3afc65f88bf0d7e0afc05f7ebef97de2fbb else 0x66a4e7a5be839696690dfcdab9366c653ecd1d94ab0ad6e88e601aa837b36516e085c37b37a7268e471b3d36e86daee9f194c394d721aec0dc10390c6e50e871c7437776372d989d4e31977530e4e5b03b2f97004d60dbe4ba247196da61b33b8717440c11d8a1315175a0de51d8035c76f30db11d47ba65) else (if page < 113 then 0x6b7ecc898c3379f70a4e31dc6b39a46ae6c5f58f9ba2c6374c46d94bbb0266d6dfd5be53998713ee2a5c57b1ec65b8e10983432376aded9e5cc2320c6fa2c5cd87e383c6a1aeaf99223ab064eadc61ced30a470f0e515cb3b5fb7316e93dca0bab87406c5b59823506636cc5ed89bb6eb6de4e6f189331ef else 0xd48d9af323374ecdcf9c4db6d265aec425ab531467476cb99cb8b11d65d8e33dba331bb6a2ec95d832388c665acd59952b9e571e0e16d82236db6162e365acab62073ccca99af0394a714adae5bc6b5a17424d69dcd5b65865f0e659cdab09f)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12342 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-12342)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 64, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg112 : ∀ i : Fin 64, wantedMask (7168+i.val)=outRhs (7168+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg113 : ∀ i : Fin 51, wantedMask (7232+i.val)=outRhs (7232+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7283) : wantedMask i=outRhs i := by
  by_cases he0_57 : i<3648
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
        · by_cases he49_53 : i<3392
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
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
  · by_cases he57_85 : i<5440
    · by_cases he57_71 : i<4544
      · by_cases he57_64 : i<4096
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
        · by_cases he64_67 : i<4288
          · by_cases he64_65 : i<4160
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · by_cases he65_66 : i<4224
              · have h := outPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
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
      · by_cases he71_78 : i<4992
        · by_cases he71_74 : i<4736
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
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
        · by_cases he78_81 : i<5184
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
          · by_cases he81_83 : i<5312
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
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
    · by_cases he85_99 : i<6336
      · by_cases he85_92 : i<5888
        · by_cases he85_88 : i<5632
          · by_cases he85_86 : i<5504
            · have h := outPg85 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
            · by_cases he86_87 : i<5568
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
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
        · by_cases he92_95 : i<6080
          · by_cases he92_93 : i<5952
            · have h := outPg92 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases he93_94 : i<6016
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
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
      · by_cases he99_106 : i<6784
        · by_cases he99_102 : i<6528
          · by_cases he99_100 : i<6400
            · have h := outPg99 ⟨i-6336,by omega⟩
              rw [show 6336+(i-6336)=i by omega] at h
              exact h
            · by_cases he100_101 : i<6464
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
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
        · by_cases he106_110 : i<7040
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
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
            · by_cases he112_113 : i<7232
              · have h := outPg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := outPg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1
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
