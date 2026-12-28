import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x41010104000ff03a00e703980dd036c0da03640d8035c0d603540d403440cb03000b102bc0a702880a10268095025009302440900234089022008301e806f01b806c01880610170057012c04a01240470118044010403f00f803d00f003b00bc02e00ac024006c01a00640180058014 else 0x7281c907201c707181c006fc1be06f41af0668199065c1960654194064c192064418e063018b0620186061418205f017205b816c05ac164058415f0578157054414c0514144050814104fc13d04ec13904dc13404c413004bc12e04b412c04a41270490123043410c042c10a0424108) else (if page < 3 then 0xb102bd0ac82b10ac02af0ab82ad0a982a50a902a30a882a00a7c29e0a7429a0a602970a4428e0a2028409e027009bc26e09a826909a0264098825b096425808d422d087021b0860211082820108001fe07f41fa07e01f707d01f107bc1ee07b41ec07ac1ea079c1e507901e207801cb else 0xe1837a0de43770dd43700db036b0d9c3660d943620d843600d7c35e0d483510d4034f0d3834d0cf43330cc83310cc032f0cb83270c983250c903160c183050c103030c083010c002fe0bf42fc0bec2fa0be42f50bcc2f20bc42f00b9c2e60b782cd0b302cb0b282c90b202c70b182c5)) else (if page < 6 then (if page < 5 then 0x10bc42c10ac420107841c106c417105840c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fcc3f00fa03df0f783d80f583d20f3c3ce0f343cc0f2c3ca0f243c80f183c40f083c00ef03b90edc3b60ed03b30ec03af0eb43ac0eac3aa0ea439d0e703990e5038b0e283890e20387 else 0x14104ee13b44ec13ac4ea13a44e8139c4e4138c4e213804df132c4c913084c113004bf12f84bd12f04bb12e84b912c84af12b849b123848d122048311f047b11e847911e047511d0472118445f1144450113c44e113444c112c44a1124448110c44210ec43a10e043710d443310c4430) else (if page < 7 then 0x17405ce17205c4170c5c217005bb16d85b516d05b316c85b116b05ab16a45a81658595164c591164058f163858d163058b162858515fc57a15e457815dc57615d057315a854014f853c14e853814a8529148c522148451f147851c14645181458513143c50d143050b14285091418505 else 0x1ad46b41acc6b21ac46aa19dc67419c06681994663198465f197465b19686581958654194c652194464f192c64a192464719146441908641190063e18d062f18b8628189c624188862118646181858615184060d183060017f45fa17e45f717d85f517d05f317c85ed17a45d517485d1))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1ef47ba1ee479f1e647931e3478b1e1c7861e0c7821e047801dfc7791de07741da87611d8075f1d647571d587501cd47331cbc7291c987231c887201c7471c1c687191c587151c507131c487111c4070c1c2c70a1c207071c186f21bc46f01bbc6ee1bb46ec1ba46e81b9c6e51b8c6b6 else 0x23e88f923e08f123c08ee23b48ec23ac8ea23a48e223688d723508d323408cd232c8ad22b08ab22a88a922a088a22148812188860217c83520ac807201880520047ff1ff47fc1fec7fa1fe47f81fdc7f61fd47f41f707db1f687d91f487d11f407cf1f387cd1f1c7c61f147c41f0c7be) else (if page < 11 then 0x27c49ed27ac9e9278c9e027749dc27609d727589d527509cd26e49b726d89b526c09ac26ac9aa26949a0267c99e267499c266c99a26609962654994264c988260c98125f497c25ec97a25e496f25b896d25a49672594964258c95b24e091e247491c246c91a2464918245c916244c912 else 0x29f8a7d29eca7929e0a7729d0a7329c8a7129c0a6f29b8a6c29aca6a29a0a64298ca622984a602978a5c296ca5a2960a502930a452908a4028fca3c28e8a3928dca3628d0a3328c8a3128c0a2f28b8a2c28a8a292898a25288ca202874a142848a0e2834a0c2820a0728189fe27e49f5)) else (if page < 14 then (if page < 13 then 0x3884e1f3874e1b385ce13383ce0b3824e073814e033804dfb37dcdf337bcdea37a0da03678d9c3660d943640d8c3628d883618d843608d3734d4d2f34acd27348cd1f3474d1b3464d123338ccc3318cc232f8cba32d4cb332a4ca12a3ca8e2a34a8c2a2ca8a2a24a872a18a852a00a7f else 0x466d193463518045d516e4585158454114945011334499119443510643f90f243990cf43150bc42d50af42a90a942990a53b50ed03b20ec63b10eb63ad0eb23ab8e9c3a60e943a40e7a39e0e7639c8e6e39a8e663990e5e3968e563948e4e3920e443900e3c38e4e3738d4e313894e23) else (if page < 15 then 0x5091422507141750514135049411504140f503540c502d40350094014ff53fa4fe53f84fdd3f54fd13f34fb937f4dcd3664d6134a4cf53304cb93224c813184ba52d84b212b94ad92a74a9129a4a3528749d9265495124448ed225485520447d11e5475d1ca46f91af46b11ab468119e else 0x53794dd53594d353494d153114c353094c153014bf52f94bd52f14bb52e94b652d54b452b94ad52b14ab52a94a952a14a352894a1528149e526d494524d48d51e547851d947351b946d51b146b519946551914635175449511d446511544450e543850d543350c943150c142e50b5428)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x5921642590564058f963c58ed63858d963458cd63258ad628588561f581d60057fd5fb57e95f957e15f757c95f157b95e757695cc57255c856f95bd56f15bb56c55a35621582560558055fd57355b956b5581554552553954bd521548151c544d50c542d50954154fd53d14e453814df else 0x5f2d7c75ef57ba5ec97a95e9579b5e397815df97685d9d7665d7975a5d597545d3d73c5ce97355cb972c5ca57225c857175c5170e5c217055bfd6fa5bc96f05bb16da5b656ce5b116be5af56a45a8569e5a2568459ed67959e167459b56695995661597565c59696595961657595564a) else (if page < 19 then 0x637d8de63758d763518d163418cf63298c363098be62f58bb62e98b662b98ad62b18ab62a98a962a18a5626189662498876219885620d882620588061fd87e61f587b61e187561b586b6161855614984d612d83660d583460cd83260b58276099825606980e601d80160017f95fb57e7 else 0x6825a0867e59f767d59f267b99dd67559d4674d9d167359c767159c4670d9ba66e19ad66999a56681992663198565b596c659d96565919636549933649591d6471911644190b6429907641590364018fd63ed8f963d98f463cd8f263c58f063b58ec63ad8e8639d8e4638d8e263858e0)) else (if page < 22 then (if page < 21 then 0x70b9c2d7071c137031c0a7015c016fe1bf06fadbe86f4dbcd6f21bc36f05bbe6ee5ba76e81b8c6e2db886e05b706d75b5c6d31b386c39b0d6c31b0b6c29b076c15b036bf5afb6be1ae86b71ad56b3dacd6ac9ab16a09a7669cda7269a9a556949a41689da246879a1c6869a136839a0a else 0x7949e51791de4178fde3a78b1e23787de1e7875e1a7845e087801df777d5dea7759dd27721db175b1d667565d4e7525d3f74e1d2f74b9d2d74a1d23746dd177455d0b7429d0773e1cf773d5ce57369cd372d9ca87215c66718dc597161c52711dc4270fdc3e70f5c3a70e5c3770d9c31) else (if page < 23 then 0x7e01f7f7df9f7d7de5f787dd9f747d95f627d85f607d7df5e7d75f5c7d6df4b7d19f437d09f3e7cf1f3a7ce5f387cddf357ccdf2f7cb1f2a7ca5f267c91f117c01efd7be5ef77bc9ef17ba1ee77b99ee57b69ec47af9eb27ab9eab7aa5ea87a99ea57a41e8e7a35e8179dde667989e60 else 0x83ba0ed83aa0e583920e283820df837a0dd83720db836a0d9834a0c8831e0c683120c082fa0bd82ee0b582ce0b282920a3828a08d821a07e81e207181be063818a05b81620568152053814a04d810e04280660057fc9feb7f51fd27f35fca7f09fbe7ecdfac7e55f8c7e2df897e11f83))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x88222068816204880e20288061fa87e21f687d61f387ca1f187b61ec877e1de87761db874e1c986fa1b986de1b686ca1ae86b61ab86aa1a8868a1a1867219b864a18e863218085fa17185b616a8592160855a153851a13a84d212584921238486116843e10e83f20fb83ea0f583d20f1 else 0x8c0a3008bda2ef8bba2e08b7e2dd8b4e2c28b062b38aa62a88a7a2988a5a2948a4e2928a3e28e8a3228b8a262838a0a27889d627189ba26c89aa269899a2658992263896e25a896224b88f223a88e623888de22c88a6228888e221887a21d886e21988622178856212883e20d883220a) else (if page < 27 then 0x904a410900e3fe8ff23f98fde3f68fd23f18fb23e68f963e28f863de8f6e3da8f623ce8f323c98ed63b38eca3af8eb23ab8ea23988e4e3928e463848e0237d8de63778dda3758dce3648d8635b8d5a3438cfa33d8cee3398ce23378cd632c8ca23258c8e31b8c6630b8c263068c12303 else 0x967a596964e58995ea57295c256e95a255d956a558955e5539546550953e54c952a5499522543950a54194fe53e94f653c94ea53794d650e93fa4f393aa4e9938e4e093664d793564cc932e4c9931a4c292ee4b892de4b0929a4a49266498923a4299096423908641e9076418905a414)) else (if page < 30 then (if page < 29 then 0x9a9a6a59a8e6a29a8669f9a7a69d9a7269b9a666989a4a6909a3e68e9a3268b9a2a6899a226879a166849a0a68099fe66f99ba66a99a6668999e6669996664998e662990263f98aa629985e613983e60b980e60197c25ee97aa5e7979a5e497825dc97365c996e65b896ca5b196ba5a3 else 0x9fd67ed9fb27df9f2e7c69f167a59e5e7929e3a78c9e2a7899dfa77b9dbe76e9d927639d4a74f9d2e7379cba71d9c667149c4a6fe9be66f59bd26f29bba6ec9ba66e79b866e09b7e6de9b766d69b566d49b4e6d29b466c99b226c59b126c39b0a6c19b026bf9afa6bc9aee6aa9aa66a7) else (if page < 31 then 0xa49e926a492923a486920a47e91ea47691ca46e917a456913a44a911a43e90ea43690ba426905a412902a3fe8fda3f28fba3ea8f7a3ca8f1a3c28efa3ba8eda3b28e9a3628d1a32a8c8a31e8c5a30e8bba2be89ca26a88ea206880a1ca86ca1a284ca0f683ca0ea839a0e2820a04a802 else 0x29b7a546950a53e94ea53694ca52e94aa522947a51a945a512943a50a940a4fe93ea4f693ca4ee93aa4e6938a4da935a4d2933a4c292ea4b692aa4a6928)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2019 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 35, refAt (1984+i.val)<10680 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2019) : refAt i<10680 := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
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
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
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
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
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
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5626, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2019) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5626, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 16537146920083333 136729770751624438 144334783408836394 34841167828946926) (.w4 32299324667400866 108020087630271582 5144153233624806 280005894104220926)) (.seq (.w4 222858923060170602 140389701495096386 253118917686370187 273390884139109654) (.w4 143626848274419506 114603225542496058 75089190327748674 136730633963636722))) (.seq (.seq (.w4 144330471291293474 283629889712623598 167833009058023894 112663063373455247) (.w4 88602904615686818 166849354299936090 73255638743850894 168958595587835478)) (.seq (.w4 183733145611075710 167832652590549994 5138015689179202 36239913996714290) (.w4 32306286849625006 222858923060170438 140672718104101854 137153065664319178)))) (.seq (.seq (.seq (.w4 280001289810284398 88599709161332450 189084292487908494 136022827855716230) (.w4 284085812382600206 492643750582834 237079100463186954 283518966715450434)) (.seq (.w4 167829525733770134 140668182838449246 138982506863202198 278171706749685450) (.w4 280001611929817074 209491446426607470 118998109906469506 119698159489319762))) (.seq (.seq (.w4 55247846067601410 158686786011073506 96619272993051874 75226015123184774) (.w4 57211526384131730 71707930079856214 20763905752631282 136308421541823046)) (.seq (.w4 107175654108630886 144189952852822946 113794636679814534 133216577699389294) (.seq (.w4 278633694906749650 132930622964440701 38634152322961563 497144725052702) (.w4 220324686201421826 132930610211135214 113794636679814882 280001612065742714)))))) (.seq (.seq (.seq (.seq (.w4 20063180852137674 113794636792668034 280001612065742714 244961201912647370) (.w4 36388270956811430 132789885455630646 158229798256316098 135742911915957010)) (.seq (.w4 43562786215368882 30193867051958822 30330438470930514 183451318219636874) (.w4 20055944844352002 133071351960243142 274508825469455334 143490508969020578))) (.seq (.seq (.w4 133775069467189014 279298520489762690 262268014010893090 35120645669461742) (.w4 113786613934395106 278171698299608954 262237765839294446 5140622939456486)) (.seq (.w4 30751143353585818 11615221767537502 53946295821606522 219198644656604690) (.seq (.w4 50461225157859862 231727446656222622 4863971146009970 121390647109287966) (.w4 134053529409101086 278170843461390018 112246262328527838 133216410195657462))))) (.seq (.seq (.seq (.w4 132790993815405386 11619482141007638 262268013149785062 775153689370290) (.w4 220324686201683970 274508825505504994 28221569891012298 150519815654415646)) (.seq (.w4 26819036502761186 150557980627640174 80858808937156829 108582264419064898) (.w4 256923047506021754 81425040370764314 71426017002849874 28505133222004726))) (.seq (.seq (.w4 169520621999030862 138982451029020522 265926746372640454 119698043571212966) (.w4 283094271827575518 274511690375827438 100985802013249226 95071147789457218)) (.seq (.w4 264098533369121374 121107862264290638 4856369173955402 35114005648441374) (.seq (.w4 20055944888523266 11619220263209926 107175658398224234 106894522734026466) (.w4 167978307717759722 26673179304464062 150562473139183470 172473815702248201))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57216512868679834 167831943809008614 137012121969562978 133213669933125314) (.w4 43143609232884282 35120727120478210 20059153106010470 54535924086309662)) (.seq (.w4 132792935081775590 224410844135394210 161253213664906942 107877516154837145) (.w4 226097964263612010 138982506867399126 265927545262771902 45529583843119086))) (.seq (.seq (.w4 134616578020809026 262303554937490410 212701861451969 262271583266476614) (.w4 14570687474107782 2326676224541058 151926997264438366 278170843461258218)) (.seq (.w4 14996404525272374 210052236862227374 109287579593015670 264099018808172242) (.w4 113794314659496734 143485522272783478 106890910656041638 26529834918281786)))) (.seq (.seq (.seq (.w4 283554915579924170 200202304866025889 12314661401333722 109150449898161542) (.w4 44127613102135738 1055679351292330 118996881596678146 257625244584582866)) (.seq (.w4 28085699780088482 184718565745036666 278171706749685450 167971010567801822) (.w4 25828982007598782 113794898686839926 263996888753574070 107875433051527601))) (.seq (.seq (.w4 108582165734955126 20761053878356390 12597076872070746 167831196548928786) (.w4 280568526085889834 280281265783377274 113788233118585554 119700843870752950)) (.seq (.w4 136871380233949862 104783112511622966 280001611929817074 26248329729477598) (.seq (.w4 265967307971035898 109565365236860417 120265627929186487 263992585192017074) (.w4 281267527703007825 138844294741559826 86907145055701262 113055972216741346)))))) (.seq (.seq (.seq (.seq (.w4 267620917705905930 28644672593662386 81560391921634234 92115583137284238) (.w4 56930966182234642 45535340159637870 222864601106940994 43137700423341914)) (.seq (.w4 107316576280445950 143631095993405122 25828591401635822 140530666616324858) (.w4 2329472306054110 133212325718982750 207520876537421190 159393372704672934))) (.seq (.seq (.w4 56931082231941770 143626848276125850 1480954286874427 41166963179589402) (.w4 351906029961454 222858923093458958 281267162653071954 140389701330997030)) (.seq (.w4 3307401999614942 133212325718983574 196260985425796923 114352806428740954) (.seq (.w4 81108562386951994 137012121829837134 90849108959991243 88737673075692522) (.w4 258045494202507047 221599299399124034 132929832793608042 280526659870593010))))) (.seq (.seq (.seq (.w4 110410876800278358 196262084784229658 97744836977201966 280563191911615226) (.w4 117026586734567122 138842804580715782 155450368298815342 139683694575027826)) (.seq (.w4 112382292586334318 136453050419448930 263991605910114158 57072352295062025) (.w4 47360211545692714 64957585810588942 61996523725851078 113226760490518638))) (.seq (.seq (.w4 113935644846001290 281267214306188622 220327761404035422 26810493683696558) (.w4 104782330822069954 144049198184865506 25826138814095126 140394283985994474)) (.seq (.w4 239329220729180058 183452301769244738 26853791368548254 256918503430623261) (.seq (.w4 57070797500516890 112803272384382966 174169833863185542 88038533881070914) (.w4 136589905060236282 54434628207972146 0 0))))))))
def a0 : List (Nat × Nat) := [(1062,155351653640287478759022606),(1321,395125739606147026810949674002220241793216254094417926),(2011,76168340837281956301864977),(1876,38386973787927684539621390),(1079,23202765913204504531922924624168319349220586954766),(1889,76168340837282506863026193),(1069,945824880326280690863266455614),(1394,1094395821141668553705068404794),(1993,37388979726862680625924689444683849756),(190,623971048139013786024072822801),(386,1523018041497568993285596383158440350006747028787141171011029162643624096151573306091206650900873458816745483)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140390044962063881 3307401999614942 133212325718983574 283235696620766731) (.w4 210473899661400678 140530438843338646 113928656933657131 183451417035348522)) (.seq (.w4 207061690945441694 136871380240894754 143486054957649774 112808288947050239) (.w4 281303120167769182 93802560389193577 80854797439008782 157277435390007486))) (.seq (.seq (.w4 90989640466765978 56930549624408330 71707930066093658 83958495362484210) (.w4 136589905138882302 107316576278744882 143908486429871810 140390044962590702)) (.seq (.w4 183451417159205854 272370809029595038 71287134953736994 113086100315904554) (.w4 136871375818661690 144189961438433078 140672718104101854 270714856609255114)))) (.seq (.seq (.seq (.w4 116045251183709050 281267450439077198 3312452757294958 281303120167769182) (.w4 235671244373560449 281271990217411686 3308394080308130 281303120167769182)) (.seq (.w4 57072451061352425 136729027844841306 143627011485011754 71256972539793210) (.w4 266067724346531054 144189961436204846 69743377678374635 206400144628976826))) (.seq (.seq (.w4 26813732103855930 278170916479110958 106898667377594374 283094271747097330) (.w4 239367398883922594 237073752996255697 62003163805453306 28648726902410294)) (.seq (.w4 220327761404035422 20063701352644746 3308316894239482 140668182786408514) (.seq (.w4 25826130149449094 104783125394169710 230431093470990318 222865069191791990) (.w4 221594008046867918 71426021297560710 115337964513724406 220329694227399226)))))) (.seq (.seq (.seq (.seq (.w4 255657432225742986 136589905138879662 104783121095921518 278171358867820550) (.w4 2323231693148054 140672718131101790 143490508817895114 90569694669545238)) (.seq (.w4 174165942559247358 36380655803505046 108441097581041102 164738321904110158) (.w4 73255638742669466 71426017002849874 115336547174778870 20055725707037970))) (.seq (.seq (.w4 136730707021333062 132929832793607978 143908486429871814 278171358867820542) (.w4 32299354541723542 121249411535672414 174206371182878574 108441797523870341)) (.seq (.w4 33008599707223678 88036467995772510 105623852386684030 33567091621306174) (.seq (.w4 36239918284210322 107882519904322570 121670756410133482 2323231693020898) (.w4 140672718131101790 143490508817895114 73575837297876758 136870873258202013))))) (.seq (.seq (.seq (.w4 7957811208359734 256919542750845178 40328323423208138 112525955052278734) (.w4 245235457869943458 140534871238971078 183452301769245662 266212761156259742)) (.seq (.w4 121249630575726578 92116742858809198 138844294741559946 86907145055701262) (.w4 280001474431622626 74522314777075079 227046568914128686 239363339924341206))) (.seq (.seq (.w4 239331106426653821 158547568859873286 196404608908466474 108440049502587470) (.w4 265927046993482374 57212084752419578 56930966250129010 73542100342349198)) (.seq (.w4 138982506863201554 104783121095920618 278171358861266930 2323231693148054) (.seq (.w4 140672718131101790 143490508817895114 4822504408424214 132932938133865998) (.w4 140530666450259654 209101709022003266 167833120662691513 43143434179123378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183455604719947458 276799520522309534 28084063362685845 32303314592925006) (.w4 89165799704140091 167836389202135930 276760273002766142 73538574118227070)) (.seq (.w4 2322269727691606 121249639070372958 280001612065738114 104782335117168422) (.w4 108445202549284578 87470356946422546 221599359727373306 86767335281461002))) (.seq (.seq (.w4 85499761595847338 90713246277240406 277887921041377834 103801626537955418) (.w4 265645366041054374 918017058083490 147710718062297218 136308494461895770)) (.seq (.w4 104783116777099118 107461617298644706 137153065550808030 3307402005778430) (.w4 140672718295728698 234083636605030090 47640140397743866 35959744889821362)))) (.seq (.seq (.seq (.w4 140530666476605122 19358063147715566 47640750161592334 57076286608053574) (.w4 158407840741657594 107314342871763430 143626891357261506 209068775372164922)) (.seq (.w4 167836178645846970 242420325844066110 20055163084669918 133212325718982750) (.w4 180079459845572431 57352886676558170 88315941639101934 65798214033935750))) (.seq (.seq (.w4 105767445882802850 4859951121637182 209072473402310658 138841696332087866) (.w4 104782330827575142 34835807836249826 183451417005069150 206076876419305374)) (.seq (.w4 117450203761415490 93663158714175338 107876475771783830 108439972122794138) (.seq (.w4 138842027094379026 109427453892824942 167832149992211374 84233300341724483) (.w4 121528476951055674 197668763849002030 90707065790337850 230459374577319950)))))) (.seq (.seq (.seq (.seq (.w4 107876515538869730 143908464986885994 197704704217649150 79448882772906561) (.w4 192038057465940678 118433381760565970 36248465426022410 222858317529680346)) (.seq (.w4 83252256864542094 27380307045719114 119841688731980150 95355143952602434) (.w4 57352826531809894 138982506897019598 278170916475834050 143625886205022102))) (.seq (.seq (.w4 105766230426324794 4579292121071642 220324905338342306 281409729797227486) (.w4 183451417007423554 4617697705136030 113085739682960705 278171887018773670)) (.seq (.w4 65795761663581974 220324905250786234 2330756501275614 140672718104101002) (.seq (.w4 101971071669997258 39057404045625874 154181227796302846 112382292604952046) (.w4 105623852386680962 138982506941325118 109431886322928618 144049210968186646))))) (.seq (.seq (.seq (.w4 32299354511446878 65798841123673182 4610348922896522 88736178359568349) (.w4 221596941566151674 56930064323643362 71426468021732954 108440410209454070)) (.seq (.w4 138842405051501750 107316576278351662 143908486434197186 39196402106044414) (.w4 144856227930770310 71287749174037042 71145001740732382 85499761554164510))) (.seq (.seq (.w4 94935663158167126 103796064561597090 138982438143987562 71042369130139654) (.w4 56931168191976009 71285726204331610 136730706988567754 71041647575764778)) (.seq (.w4 158824443985857169 114633851889321962 167831621784112342 144189961436204846) (.seq (.w4 246079513455527907 133068512915036566 73255638813285203 91833386619438678) (.w4 64064722 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1674,314474551862184425483455807499),(1471,273618595982890464636934579360811188600843),(422,129968307051481474652168238),(1700,10506629878484531373482901726396427),(1485,341695329968793691965878312971),(1614,34230196955575532901106453731675848715),(1989,1134996721462943761),(1722,10425500231909232687523999692980235),(467,6013994394735436226577),(1360,3163441970723680214816940433664470912819675600047661350924),(32,1277630893346052367383926276113),(504,116703727961464134341223371449433645667588154849834344950392495319825365860364),(1748,58488607920740511222599799370881957902),(488,1557204808612291952371905702491587235174697667255679156264)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 246083215747517689 4720686699710434 4577208943444558 132789095303024430) (.w4 280005722183371750 144189961341438958 32299354511446878 65798841123673182)) (.seq (.w4 91834738398037166 143910371910683214 166809253124050946 72130138289670706) (.w4 57071660788942454 136726613907147426 196016537235296042 72976852585223393))) (.seq (.seq (.w4 59888828709800014 56930549624408154 71707930066093658 115197188370663410) (.w4 168958595505917194 136445379622148922 138982438143594286 280005722183371754)) (.seq (.w4 144189961341438958 183451417005069150 4857451369533342 71287052366348418) (.w4 106187059901175234 144329492038749998 265645437910880258 265645416406944934)))) (.seq (.seq (.seq (.w4 84659677952707726 273244666351127642 11611210267824714 95355629307890618) (.w4 253260252117403642 109569290949172806 107316576155664514 174445180081610466)) (.seq (.w4 183452301769244738 4611160764911518 158404537910234201 105623869421458082) (.w4 113087676567294359 227365529382195907 134935346294230798 229618334258372297))) (.seq (.seq (.w4 212122149654754 158407527128563854 255090037078690666 94930204214103022) (.w4 140527698737434362 183451386941214406 136446058088959902 56930493918153770)) (.seq (.w4 35965229455972506 140389701235310594 174446124843077482 158438502687645462) (.seq (.w4 166284772264971501 113930654067135882 107318315760422154 65803320902618018) (.w4 71431222550010962 81561611693524562 107883499030251098 222439717234216814)))))) (.seq (.seq (.seq (.seq (.w4 222861873833116874 74653097853950 183451386941210754 136446058088959902) (.w4 40322735817920919 225816865995195358 83814188888558510 117871363903786162)) (.seq (.w4 81560391863960542 107883499030251098 255093644961192114 71406012269770) (.w4 2322269550870658 140670398981149790 138982433852428186 278171706749685450))) (.seq (.seq (.w4 143485572813922070 38496476010089834 112241357559759190 83815112260917166) (.w4 57212806306930454 107879526355241382 156469281498271050 20055949145742229)) (.seq (.w4 19211631380858062 154431792965943306 113787120697671902 239331681870877022) (.seq (.w4 227507473540517670 31595572586811078 141231038080024882 131663199687610098) (.w4 91836301764956142 83815318422751342 113791527258360802 184726330923225810))))) (.seq (.seq (.seq (.w4 57212084679543710 56930966250129010 138841911188069858 104782335117168494) (.w4 9219063649476374 51303124534624262 133071403588064094 269198910182854302)) (.seq (.w4 59469992027031637 92960656624912946 3346567762219730 279155198393124953) (.w4 106890914938691186 20478698486174682 274511939226241986 280000430810141826))) (.seq (.seq (.w4 132789494624092226 78188042638953454 75086712089413206 105905584947665270) (.w4 280000430689165054 107457124773068866 237776225090832207 119558504360903458)) (.seq (.w4 137577039040945046 120405308846051146 211116979985890 141237012408632198) (.seq (.w4 138560221381987322 131663981347934062 132789099633246274 136026938011976583) (.w4 94506965128355299 116181113857711762 94544460216470098 78322561954160297))))))) (.seq (.seq (.seq (.seq (.seq (.w4 25966094774242374 20484303400407122 167832094209149890 145737017170796174) (.w4 104783121072068090 169522649344188130 105201420822056286 136445065951254838)) (.seq (.w4 137575097616501874 109706609641297403 135743775206344966 138560238563953698) (.w4 119561820071726058 197955701105331902 6829189203696458 119564710694292398))) (.seq (.seq (.w4 224829110509048270 492604833208714 10626013241212934 149534442750672898) (.w4 107316498947578982 280000430810009282 234965289273327682 31743285226048502)) (.seq (.w4 183703648721112734 227085394241850286 132926809023519094 274263574164343746) (.seq (.w4 250443281897166385 118856315884733054 84233712658219734 59469137346497506) (.w4 85782130080027434 268324536375117906 167832094204038022 138556209785544510))))) (.seq (.seq (.seq (.w4 92965600161369066 132789494765651594 280000512293536326 274234015296883618) (.w4 3307956080279558 132930721906756534 107461617294315206 274197853663068226)) (.seq (.w4 133074315366171206 31173518026182338 167829839525387122 94228621113625646) (.w4 57071235607500050 167972509572472466 280005722183372478 94263333153999854))) (.seq (.seq (.w4 919288423189577 4864031272276642 119697236098227422 11615406198429514) (.w4 227080459315909594 230035916533074098 132930721734787570 107461617294315206)) (.seq (.w4 20480536652218434 11611704162419067 65098884819815350 194574845574842246) (.seq (.w4 137012121881086286 57352826637455342 209809532610876666 21322483462374065) (.w4 51445008766009346 25547111967818186 22448323272704607 70023302129320794)))))) (.seq (.seq (.seq (.seq (.w4 107316498842586186 169518375851723750 20481683374935742 267898955759194786) (.w4 56930961971812506 71707930066093658 143908323252832242 276237627152076602)) (.seq (.w4 143485380585002257 27375578426672975 133911748317613130 104782335228579922) (.w4 276199328950849518 279997858002837310 252873361533637330 66647376298969525))) (.seq (.seq (.w4 86767335394577326 57070789033265010 90710841171968930 58479053026953750) (.w4 25546549389757450 112243015362216386 12041282440206154 17243815040060346)) (.seq (.w4 30478254172343174 13299699096682798 144047694910915142 197951669103562734) (.seq (.w4 138982506863203026 2330713492884458 228773127509709662 197985741074006918) (.w4 145315006618344557 93665568202233570 269588424991639702 106049938885119850))))) (.seq (.seq (.seq (.w4 256111423310072710 192318252431513825 115058688565251306 112242233749345954) (.w4 70019028617202762 107456270086376378 143486991145435202 13343422105067178)) (.seq (.w4 133209349344926677 13307506330930886 278170843437272774 4863502856560406) (.w4 20055948998672386 13338929423389534 57358684880048245 82551009001802474))) (.seq (.seq (.w4 192462164008831538 112101496260990550 70019028617202758 2325366290451386) (.w4 279013808054403642 86491731528452578 107315614202137950 91135745538625378)) (.seq (.w4 277613163400463966 119560041938880810 132789241440048478 89024976210430214) (.seq (.w4 107317456699984774 203722639502184290 183313625947638750 193588605141324826) (.w4 7815859998698 0 0 0))))))))
def a2 : List (Nat × Nat) := [(33,82417308379584220371412185576563392556),(1392,577161268572232048241769774107179765579793),(1170,5172640919134019862669348112154652),(958,85405697971609419452143452419099033611),(247,826982333585419890884723482635),(763,734130175138603025),(1239,1144003924006125640),(1111,25944486585329342302258452756942821733638412050443),(1765,809651172777053038817677787147),(23,42041723922637729841169652339544801324),(1430,47318836527567638430946093481714551562241958862859),(225,5152328775693950535932180472930315),(1912,115457101777675394621095979),(671,2854839791214456361288659325724477880992899116),(1746,19184821467615462689933468649924003102600188286989931171495942),(1948,47317654405664483114556509204970276583984230137867),(1420,707827370245810561835273950432962849914892),(556,705087995512140418148681835952185945473035),(669,328065602115004050481058310744359479394316),(122,86442881967289612007251979),(1490,2821372333715226702257019180120496452883922990),(151,1416244339868947368673619966518600882452529163),(1962,128457703472033668900577376),(467,128155029115113963831017512),(1796,1961797848888468848642386660710451745594021070636761333771),(1406,42207877330484842273793534729488809995),(473,155351653640285830565453838),(94,345766931862214446313895038550058480025611),(1429,15066785283419037881737300198630402496606762941363206458818571),(1053,1011114843548050190967102770511884947276541984563733808792565990031371),(1819,303520002238949878918697876725696534137787690541461277896817926788086355145648582862387214283630264573963)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57071098159766637 148274531124316694 138837667678719706 2325507992522606) (.w4 70899181093002 98727960140253030 103796614488720978 167833129288802070)) (.seq (.w4 132789099633253714 148306356849672570 91834473369244325 181064373057031178) (.w4 143347039745283078 57071098159762206 112104996616997398 98733487875096918))) (.seq (.seq (.w4 86485903421015634 138560294283447646 103797237099073390 4863988431655586) (.w4 66639202899919106 107458395989934878 224554283108634302 211121305223718)) (.seq (.w4 249774714314490166 17243810643250337 133073336203418554 228772075242722142) (.w4 197985741074006918 201222892295752865 106750954751858065 103802232241458410)))) (.seq (.seq (.seq (.w4 148306507203021830 245412066965789501 17526342113238361 2325443493560582) (.w4 276199328813878958 169521472516721898 274514610953589890 138983391623057098)) (.seq (.w4 30153766115676142 110693459849446126 51445953707837374 212036143878190) (.w4 20762050249949890 273104646201214798 280002870385380230 132789885705459286))) (.seq (.seq (.w4 107457451207889570 266771020965778439 17389148154565434 180361969717543170) (.w4 65803110209490154 245380932953246598 280001474490076966 107741717946368066)) (.seq (.w4 131660889084596174 201189876906397362 107457137730199162 143486054957911742) (.seq (.w4 78444584996862 56929067830286490 69738193724577610 132226909855879994) (.w4 273104646078140410 20763158381005702 264695336458848078 110690685344225097)))))) (.seq (.seq (.seq (.seq (.w4 30188876321063558 30477743019459310 65794782356898382 103802326558514770) (.w4 107174872424582150 184723126756646678 107457137801500246 275599945840922302)) (.seq (.w4 135742065736746542 133074783719595662 228772839785701090 184721232796517254) (.w4 156964973361567226 57074083158099770 119700865310983770 27374289901916710))) (.seq (.seq (.w4 137152863680400354 148273821502902254 269588502247703230 4156877759515526) (.w4 245379034332201302 107316576284776534 31741627238260502 169522339969174430)) (.seq (.w4 197955654892852354 245415047721324234 137295181669143093 248617508533765714) (.seq (.w4 112100577093945826 105623869421458082 120409466225364834 178776530958618302) (.w4 242842542642102770 114912844317524834 84233712529247538 279158075985562950))))) (.seq (.seq (.seq (.w4 169521979155090406 278984298430795454 55666798473578978 225360905921170478) (.w4 30469668376614490 137716634101941086 78182288402486654 75085737160803922)) (.seq (.w4 107174872424192758 279997334033727554 120403758258391970 274514610864853714) (.w4 104642374993907402 107601495891811063 164038074794054306 259451546268271342))) (.seq (.seq (.w4 96900395841294914 57493748711753930 75226491829028442 172618178153220182) (.w4 107031725355631382 105905585049639670 245379485295118930 132367643077842518)) (.seq (.w4 104643959992422070 228772075251635706 133212214006449030 131668465291430890) (.seq (.w4 31775540397937502 106609345524862237 110554419080659782 137713545788202762) (.w4 193589434143672122 79167794431070186 57212174946601346 20479595990812246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119560123512591146 27374289899028574 136588998797886238 107316563393842994) (.w4 174452661751450598 107457124773072886 89024975325334454 245943882746104218)) (.seq (.w4 143347039745679006 57070788915169666 107316563336169554 132789494868544486) (.w4 51587166926900206 139542145416757250 104779161272257862 259453762520686358))) (.seq (.seq (.w4 137750869129499486 98766597811931893 22447631568405337 25547481343400198) (.w4 119559066966756346 279158075985564214 74945330412065658 167831192258546146)) (.seq (.w4 107316537548280370 3315248911027174 58901475800194838 107457124773073618) (.w4 104782073003180614 31740428942384918 107457124773072886 167830526691810511)))) (.seq (.seq (.seq (.w4 144470714919355942 75086351543505866 91834048234194518 20762325185793218) (.w4 104782300652438074 274512145642364642 174447585028804298 78149931182787566)) (.seq (.w4 276061185722485538 119560102087297702 25966872020323286 279440629073644510) (.w4 107316516148811570 143771889289989094 28221145746443614 71294314151966))) (.seq (.seq (.w4 1094780976959642 208963217977576561 91557379149077989 103797104083404754) (.w4 85506559577923018 76213900547656354 245097709668469954 1057221344696114)) (.seq (.w4 278170920733444734 133915003772669278 147003491510587098 281409729811647394) (.seq (.w4 149533583529541698 133212085135810170 40610368557391638 1060704683367030) (.w4 113653899206923210 131663981372054734 140811909501227870 40610368798032774)))))) (.seq (.seq (.seq (.seq (.w4 133071360659102326 112208403267391134 116325188634087662 94929181948578302) (.w4 266347434107669010 136308421543402910 113790444914675566 280000400754936814)) (.seq (.w4 260018378913775647 219484560629500430 136448227102362954 143064018578377766) (.w4 28222262447902714 137153065664317890 492643642576750 219519594784556042))) (.seq (.seq (.w4 200625750073611849 94226065674277882 212775031739046 178249202291120522) (.w4 133915802692815750 136592864447242046 104783121095921458 135182654682242838)) (.seq (.w4 9077716201571206 149533583559426910 259453938608184954 132789099633249994) (.seq (.w4 71568073249298527 167975365701470770 132786445199671886 20797243372800930) (.w4 14567861220874065 13159412622099270 245942456720360086 167832802887145734))))) (.seq (.seq (.seq (.w4 159671385776262078 71567914285467470 275360770842887762 138842658376714802) (.w4 132789095299878766 278170843437272774 20763158351650582 183034642069489043)) (.seq (.w4 27798847368531254 29490849785381602 157700008593525070 103519928270654834) (.w4 159530648343743534 75085861750246078 107175838791962414 2326186760543970))) (.seq (.seq (.w4 98732521416101870 259453942816512094 135182714942853094 132789099633247110) (.w4 4863507354521987 225396209349624806 86769925153955166 157698362772000622)) (.seq (.w4 280005305527109618 219483126167569810 143208312307515982 31740429073190882) (.seq (.w4 157735592475956062 217984631247197 252835046011371522 119699791659994014) (.w4 129994622 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1774,710615969634222616825747849227),(1429,734173605915066398),(1557,23204159864961300065314972929622447830249824051246),(1102,40047821081731545076793662157554458641),(1164,89727778288765140333958731395545161793),(225,628946383751702938583396655115),(701,42207877456773165424971527595382415371),(1484,5753864514200622258725673021147610138007568395),(1843,5152328786878764807087498836713483),(1266,14433744883032868767499095797474980595809638268939),(7,3167051585123697572463155392070991172063469585),(1559,42207877330501767235268140638452981771),(147,72845196957028113837334545),(356,180355972099390832429449009325285682127503414257778705),(1879,3322639671689840514607563779622847080468089910136708268049),(1120,5152328797759097183619161409069067),(991,796721951021495288622448184284406701392251199794946331145806423938428498513895435)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143489374885449597 219483126167569810 143208312307515982 31740429073190882) (.w4 245977997674746718 920362120975173 260722598892211274 131668465293791014)) (.seq (.w4 169518938365296706 26393400915201726 22448567871113159 84231930204848142) (.w4 132368875779719654 112238952334953374 90848056859628346 2325439242111062))) (.seq (.seq (.w4 105909356020043770 219483126167569810 143208312307515982 31740429073190882) (.w4 108442287179502430 157740085058538038 252838937493708121 4855720389837662)) (.seq (.w4 172477084281798658 50177727162681762 20765477625860818 2330086463836142) (.w4 135182409967014750 31740673886588890 221594467717779427 90705841726488578)))) (.seq (.seq (.seq (.w4 25548348920763110 116321542171460034 276205548102552694 138982506869759570) (.w4 103793968629091306 259487980673766050 120403758168740153 12033439752330446)) (.seq (.w4 132789099481601622 13304080070778063 259454733243190006 135182723410368086) (.w4 107457124784997254 120546037608121223 201192346459213155 143482253788643670))) (.seq (.seq (.w4 185847940174483427 277609770384297194 2325821518973270 236478750884435074) (.w4 105206062728184578 86907145039581358 57071824089193874 136870860472518998)) (.seq (.w4 137153065545830198 281655484678737902 233699184553984730 104783125394166914) (.seq (.w4 143060290522906690 31744848708963446 107457124920003938 15840974472712174) (.w4 119698039250033906 262549334478097418 92821478217814454 75366756957754066)))))) (.seq (.seq (.seq (.seq (.w4 89160624162938398 167837561868459038 109426594928856870 279998201693798466) (.w4 107456751018119150 95037575086939874 45677387505927766 264555346149837834)) (.seq (.w4 112238308271921269 280419993192431634 2322651765478118 120542627424698958) (.w4 35118055907073762 5316119526575338 112239330251448097 264516270536596954))) (.seq (.seq (.w4 175714304073075910 107315167642061158 20763158385593194 278171324403355618) (.w4 35118055907068910 45676102164385966 105905434771002194 135182666737618630)) (.seq (.w4 132789915715311234 108583405751078598 57072704486316090 112245167337971162) (.seq (.w4 5284461382009918 107316576307579442 131663259817414338 233695671141993322) (.w4 104787604947537890 4855445525037594 4996187322254258 281404773323441350))))) (.seq (.seq (.seq (.w4 133210358610990210 120542292423934018 145350693659675630 222439910470655601) (.w4 43140474749129554 70375204258686 184726541257998478 105487332470887122)) (.seq (.w4 131663981372051238 107456751018115138 159354607265324770 110693687526759646) (.w4 210901343455478486 167832149960229358 133912791868964866 265079534112676738))) (.seq (.seq (.w4 233698617483002650 143486454361824890 31740669477719754 280000512549522786) (.w4 210933542733024958 83952211814848437 262834988408702558 136871380113363618)) (.seq (.w4 262866822700797806 108160391221681157 85501157528901562 121107604547639238) (.seq (.w4 276484660704382282 70392368006142 35120456537538714 210900299675016494) (.w4 132930734734642982 274515602926010434 133212411587398818 120542627424698958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132794365200768738 100278360826284962 132790946454511250 165720542306670459) (.w4 110693030408032614 115058723043478858 166848898869038094 173460704651578006)) (.seq (.w4 75490497207326 27944481227604966 167972995015185106 113794636886644586) (.w4 143482503019172014 107316400186920742 102808806208114374 107456751259550598))) (.seq (.seq (.w4 192568654517182178 138419539795446058 27938193340699190 136871367228459958) (.w4 59077797094821686 106752380734086865 137573950973973371 201890699680351830)) (.seq (.w4 119565092839294910 101825374751232890 81278495912823186 86491701420033694) (.w4 107316563393317342 102812078877772706 31740888613849674 280000035673150594)))) (.seq (.seq (.seq (.w4 132794309366189410 96477977240570227 118856182692514146 156575839721949990) (.w4 28922277669049458 18651859934315218 183738715980503098 142642025143143342)) (.seq (.w4 222861938142021186 112104580132838154 223004874738959422 42995506732138646) (.w4 35959444039992614 13722482808259454 211129855312102 5418550255353858))) (.seq (.seq (.w4 233702688989446286 167829839296012094 136730015518230898 104783116777099062) (.w4 102808806233148454 278171324634563462 107457124800859486 20059157449214918)) (.seq (.w4 78324774042503539 4996423502331910 281411739932754058 133071360438240230) (.seq (.w4 27092578543405986 67627393439670079 181204028296466474 77338159844365174) (.w4 57354716307850870 90848829957932630 56934475250207566 167832094380984254)))))) (.seq (.seq (.seq (.seq (.w4 136453591441940286 104782330798083938 280000370658574402 133213669971659338) (.w4 89582007744528954 31740888613852758 132794309366189410 12040187238457151)) (.seq (.w4 106893543445302282 165442310039344034 57070788918184734 84096127618190158) (.w4 281408256632624490 136871371583719922 104782335122149174 102812078877772838))) (.seq (.seq (.w4 278171324634563462 107457124800859486 15552104620168322 85506241784154482) (.w4 212023175923702734 147006527944461382 4861849374760394 35114005686719138)) (.seq (.w4 247771631876771546 105483101883145582 85079043688177470 107316400229515834) (.seq (.w4 2326186597355206 120403749784718186 107456751028342958 204954605759438562) (.w4 81384050030084822 187257148964277026 85079898559780043 20477659108147266))))) (.seq (.seq (.seq (.w4 201501382143708066 194011676526840069 98167737593956654 102111002930091403) (.w4 81418387265882206 65201760086067474 172619745775520546 109569467068254698)) (.seq (.w4 98169515659561546 137293793403833194 57071042325189370 83955029420215126) (.w4 274514619394099942 133212261250698166 279998201693801450 150240943422901602))) (.seq (.seq (.w4 107457124832973522 78324537795714683 211254416310274 199924734006071466) (.w4 20477375520247590 15835795730796858 164173563760414022 75085191726830134)) (.seq (.w4 89587896137354218 57493899216358250 274514610848729186 184723126894398814) (.seq (.w4 278170925054100358 22452458011856574 30333483581513346 492583357841554) (.w4 26957252735075006 6170982550834 0 0))))))))
def a4 : List (Nat × Nat) := [(225,76775681610301555418996747),(856,1080953528283414600),(1016,5172640907345590786049151093448721),(1680,236859458791156179184271513377877017083915),(2001,12606856721386007014210522513457440091697429184523),(1879,58824464843970127787542728507184496651),(1867,42374274404594131000797354075563491406),(1067,7416325246706061025291),(1246,133595712046407637349458079),(1312,6013985380937903513611),(604,1538898432977800305908323327487302196478967819),(1330,5192928284428202913177009288143005),(1431,2799163187717201954284503761534987),(1378,5192928284426948435500805236482205),(1191,8985741356796049417326784282910766),(1241,694218402793126489050352214122192295116846),(1950,49266568240642207011446795),(16,49266568240642206071898123),(1436,285601905962832158751249734600115118444343703071395158446580863824160690554809145696830021319111464804358)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 275495353778244965 107598931598315182 25548860073778038 97323097866830274) (.w4 57499422394878346 155164822574007902 75508997636033254 58900930311555166)) (.seq (.w4 201186973506543326 138982498165268090 109568152726342634 92680023651847018) (.w4 120542627431386462 132791457565712098 56930600291765230 75932283991951426))) (.seq (.seq (.w4 274512016620587570 120403749695984338 136727438548078766 280000430786023218) (.w4 132794309366189410 57071342962377607 94507540821905418 91835388134886342)) (.seq (.w4 120544487108054246 233099294521888094 83247051247780182 137433153288473926) (.w4 100139097569301410 104782335122147714 31742731173039142 280000370642063050)))) (.seq (.seq (.seq (.w4 132794309366189410 155170886121390650 278170925054102434 89584888639753918) (.w4 27937218407107910 89617939454430178 222862934659636713 233138549423931750)) (.seq (.w4 57071824024570354 92680809388774782 132929832793213802 120550203711360710) (.w4 210617952863854306 107456746827875206 254913605216963814 90850247117048606))) (.seq (.seq (.w4 112100701798997422 12039856431761890 226099896978705338 28085188654733794) (.w4 107316576280183354 140107367384813250 210617952863850374 120405308721136518)) (.seq (.w4 120550203721976370 107455900757728994 40188066030915262 202032012617384934) (.seq (.w4 274369020025965182 238059753006628866 255792126834311970 92959428449995934) (.w4 174448504283398238 104782605661571658 140112658772860694 141093633616318342)))))) (.seq (.seq (.seq (.seq (.w4 120404986504091490 8764455319441086 112100619987649606 57071536347877742) (.w4 136875726571243606 278171324634566454 132934497156533598 9222611323259886)) (.seq (.w4 211641122491718 105909227174297742 104783331644081426 133209001439593030) (.w4 279192044934725714 120826554790253961 279156276478154222 9218840377232710))) (.seq (.seq (.w4 4855595819663366 234684248168138002 280000430809877482 139967699478449506) (.w4 31742731174088614 2885743527661258 107457124818816230 255792182674103523)) (.seq (.w4 104784233455230178 132789494866840930 106895655484099566 143346962443603270) (.w4 58197564938720286 57069053800286066 273807556202142166 110552013901466062)))) (.seq (.seq (.seq (.w4 12322336490458226 136448218345177430 104783121072066402 210622140438880022) (.w4 132789494731834246 2885743527660526 165405408694439142 101831520715082718)) (.seq (.w4 102811731066687598 120826782327832582 15693623673028750 234684247951999746) (.w4 2887955449321954 107316563374441030 280000572517584582 132794309366189410))) (.seq (.seq (.w4 141093633616318342 116218046225520482 116320928084989005 2747673274159734) (.w4 18930289652471998 118997199274188250 27092114872143226 107031712471384846)) (.seq (.w4 107319449702830162 139831239616040642 210617952864112522 20763158375629702) (.seq (.w4 278170925054102758 221563106829209278 90713083041352698 259876266957538630) (.w4 143064778766226270 233134872845287766 104783116806590314 141093633616322326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143485934594365282 107456751106982478 193415609183051490 58480036394112030) (.w4 90847799130523222 116321542046679494 259874467477263610 103802232288778058)) (.seq (.w4 167835594624011338 12596359553810782 107316576278219706 140952866193607586) (.w4 133209001439596458 120545204291178478 132792935034461922 92824393359789038))) (.seq (.seq (.w4 108300664989089822 169522700757049110 4996187287656930 107883425987889682) (.w4 4855445529237694 20763046594154578 132794309366189410 140952651282059146)) (.seq (.w4 143626672082720610 116182982210031394 167975297033732127 280004481056446018) (.w4 234686876603715566 94927601252631750 222861105151542866 147000454763578366)))) (.seq (.seq (.seq (.w4 120542292414234982 139967484730084334 210617952857295778 136308640610321286) (.w4 5457123297005350 201187450170052973 197526239588453706 112238235034784730)) (.seq (.w4 159525975371353098 81557540014461370 56930966270445146 222861105151548818) (.w4 212203605262834 147000454768164866 233136822760446478 143626792445870670))) (.seq (.seq (.w4 139826966157266150 107456751028344674 136448192822714134 138982451029020450) (.w4 104818301172911818 112238149119317485 105625639034232446 198373039792653090)) (.seq (.w4 57214472826981538 56930966238988938 136448287301377426 132930623067590434) (.seq (.w4 144049004911333362 262128895744871302 143485174453181638 219768388332916414) (.w4 280036474175292414 170223738136758093 104643126636385206 259170414924861222)))))) (.seq (.seq (.seq (.seq (.w4 95915563061971906 55383811687124338 20342874400293722 107173785759319886) (.w4 105909360315535342 185568804832248558 157420028344472190 492591950397746)) (.seq (.w4 266211760338699270 143626663587286894 278172041761067002 174444977981947990) (.w4 108300695133953306 269125385711456238 780986361251358 10626021827084294))) (.seq (.seq (.w4 140812205986747486 4014211857584078 97603194163368886 279997235246596958) (.w4 133212196805083938 76353323787292354 104786969506943838 278171698169580550)) (.seq (.w4 201011297379879874 183416255244738054 45669583624011970 3026661396909798) (.w4 70645893630898 262128895700049686 4014491022855174 278172024582905030)))) (.seq (.seq (.seq (.w4 170189787524828102 260858942620240794 71709059646685910 57214657415286090) (.w4 198377717022661854 112240842121089970 143908464991865558 17383409928310782)) (.seq (.w4 174444978218139650 113790311737793818 143486110899830898 97639830248431330) (.w4 187392178443326893 112241525066632482 70723106974140450 269588150113470422))) (.seq (.seq (.w4 167975747977808526 279997235238865622 106048865141591850 113787120735291514) (.w4 262128895803195506 143485174453181638 7677414120066750 212584519644938254)) (.seq (.w4 25551814968541670 61995484340751258 65796629140933962 108440114068135426) (.seq (.w4 63263457440107754 159671548937965658 188943503456536154 11329718037192174) (.w4 113787120567126970 262128895932825714 133212274135468154 259100350))))))))
def a5 : List (Nat × Nat) := [(636,694218402793126486933846149181855305818159),(744,89615365578769),(1989,1272629564057390087571813687312),(28,626470808782833168120852766865),(1976,7068240966579835643279356533881180395015467950181628368579303788436267024)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 104786969386622689 143486261116080134 278205997745639422 32722541968294825) (.w4 33707717272081502 70388282235142 133208554583032318 133071351960243178)) (.seq (.w4 202313610949528514 183451322761019934 239753331638474806 133211342043155078) (.w4 144189948548026050 278172819040832530 57353385056603838 25547159210497274))) (.seq (.seq (.w4 107879663785676106 147284549723297946 138840730107054038 226101575086608238) (.w4 33706708114149286 15411534611940450 56931967115789058 70584345177955550)) (.seq (.w4 138982506840656334 259172145821716170 109427776049449890 169518908267760658) (.w4 189609787122458338 70165890778203774 104642027188853790 142361774311020002)))) (.seq (.seq (.seq (.w4 226240428331177054 136445314937062078 132789095299878766 143485067222781638) (.w4 115023728559066034 183596900569254026 7250138879434222 239753688190487626)) (.seq (.w4 17102914232452370 70542698807790 133212274022880738 143485067222781634) (.w4 19776849173482502 105346062594675410 197139241576628310 184861686771029457))) (.seq (.seq (.w4 149396157659548962 17381661868236126 70375287623398 138844410866899654) (.w4 133071351960637234 169521622720516090 119697326286638782 84094352810938350)) (.seq (.w4 105201274839308514 45669837000737262 76916548704994210 153758899509331642) (.seq (.w4 58478258302424398 188945899998611158 137012121896689134 259172145797861230) (.w4 108301889027902370 169518908265532294 3029070906334946 197106505348088558)))))) (.seq (.seq (.seq (.seq (.w4 53269462722383854 184303014760618914 105625626157843226 133212196821734882) (.w4 19777995930672326 105346062594675410 197139241576628310 36240425090351605)) (.seq (.w4 140955610624492818 132930623121725282 278172819040832450 39477670792859326) (.w4 15558508488463843 169522370094105022 184829522881748706 16677789685321470))) (.seq (.seq (.w4 33426238114431978 43418831565422594 139826974747334834 133208511631660898) (.w4 133071351960243178 94755782194823254 223146647314959370 105908277983907834)) (.seq (.w4 35261785860968330 17100152444093430 132789095206028562 32479283577031618) (.seq (.w4 18085843143689209 105909012304959754 8659914812594443 5840887103426694) (.w4 105345242120654538 70163424345292886 174028078464308822 142919097666175518))))) (.seq (.seq (.seq (.w4 223144886489120978 76916548652172186 57214481323988662 86907265276775050) (.w4 38499844423747154 26394294293695482 19774821950357590 138982429553789890)) (.seq (.w4 259172145797861066 137153074140089250 103797202740645870 39516102416470738) (.w4 104498193078223705 72555967111037586 72134725312646218 106890975128520738))) (.seq (.seq (.w4 56931537478420442 179936351396497790 95071096197684718 182046743725284886) (.w4 278172819059184294 136589969534946182 132789885579235122 143485067222780902)) (.seq (.w4 252694179678297827 218918084578050926 119700843791450758 133071360503384374) (.seq (.w4 156295269928373222 56930055735806606 72694050277230626 136871375820624890) (.w4 9678504924221286 93526295302706913 143486102197832338 189785110988883043))))))) (.seq (.seq (.seq (.seq (.seq (.w4 38774382833502198 106892662983557466 167833833681649938 167972535342276322) (.w4 218955545353326270 27380367170667357 109710195886069694 132931263044064994)) (.seq (.w4 278172767584063174 259173210921306674 132792501242760098 55662512237483491) (.w4 139859062327937970 113789452879987545 166992900530441186 104501852266891854))) (.seq (.seq (.w4 85500259776795854 197105753781241430 82968402365317766 136871375818656042) (.w4 108724088607673318 259173210921306674 132792501242760098 197146525972889946)) (.seq (.w4 35959732030347453 30329871485960210 121107956678460230 12179808010703866) (.w4 107175654106664746 91839700311019502 104786969419253894 197142089319256786)))) (.seq (.seq (.seq (.w4 30329789881589525 11752291122221918 113789955256814442 83251324802110458) (.w4 136871375874886774 278172767616437222 259173210921306674 132792501242760098)) (.seq (.w4 104639183970145763 133072395707944098 169526793883160558 179936016498366542) (.w4 95074463464752846 136869425844389462 167972535383951922 208681708703387326))) (.seq (.seq (.w4 216814645699609437 213292983019179170 112238518501969226 23293791706879786) (.w4 72694608657057822 197106114635568122 143486110785933098 76775102623060642)) (.seq (.w4 169521502568518310 222828644737685582 40183866728979366 83812075671983842) (.seq (.w4 73260371874350678 179935097324374890 106890992163947226 133212274135994154) (.w4 76775102497623746 169521502568518310 167829826502072398 54542701325295330)))))) (.seq (.seq (.seq (.seq (.w4 107175658397962530 27379950619493183 206113365290847202 73259186354064014) (.w4 179935097315068778 143486110785933098 91839700311018514 104786969419253894)) (.seq (.w4 213326900480119506 107031695420886393 167023532301553658 51444261476310809) (.w4 132791144097842734 104782330822069954 183451593331874443 113794804376207362))) (.seq (.seq (.w4 119702330047536290 38774047971412266 143907279570534746 278172767584063470) (.w4 132792501242761894 208614158473691558 208682563316943166 174447430539215677)) (.seq (.w4 206113313835519022 177263692122886802 57070797500517010 197104860405499894) (.seq (.w4 136451362354037082 143485144418291498 91839700311018514 104786969419253894) (.w4 208682563364393682 112243242953409341 119700581935680526 167272794943589342))))) (.seq (.seq (.seq (.w4 187394184242991390 266769646559890058 218922336619138042 136450121089484934) (.w4 132789997246156578 137153065513983174 278172767584063470 113786476380723279)) (.seq (.w4 76352095499387458 26391493948280814 107883425987889134 137152846500007922) (.w4 77462078789419 157138308482138322 55668044091425330 133071347641552586))) (.seq (.seq (.w4 105345207878487014 38773983351079258 7537214681552683 133071360524484818) (.w4 183416362654043058 75284544946618 19773846902866178 105346071049211594)) (.seq (.w4 161113347955556438 169520634830198689 138843899664601570 143485067222781630) (.seq (.w4 38773549760449474 94930247210832546 136449154884765266 86907145024506126) (.w4 143626792412716434 194350958 0 0))))))))
def a6 : List (Nat × Nat) := [(1602,155654310085024077934702505888200090034428105017360395),(41,86069378899417740395639920076781756442),(1976,626470505960974346816565387329),(68,5132046377578267374687190313623596),(280,1356858756507261010137534808227),(993,314466089270703598348265562124),(207,11693429348432109273305834372279043734065379541008),(1555,626470505075359447763355443244),(53,40378554731161947166424713334110522694070884868123),(1144,22198345219851089300412673832508501878996592487382307028860957),(1482,42041723925113607410685980738876588061)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92819846077682525 172616859556972166 107035036877263570 141234426822433851) (.w4 118259599991050730 15274941831381362 70383776760702 8796370056446214)) (.seq (.w4 76913267258363078 121389715363138890 27515005945189974 106046300944663326) (.w4 79452679565286458 75226676520355494 71426021298082066 86908059848607346))) (.seq (.seq (.w4 107883426182923858 136871367228460786 259172137207926638 143486054957648802) (.w4 12177007624391698 38779858888097878 200310998923547298 118994386083185278)) (.seq (.w4 121105972483004346 57070771869518678 219340374273100118 17105203436524834) (.w4 142641745990589414 222861938169283006 35959796270176518 132789885579100786)))) (.seq (.seq (.seq (.w4 143486054957649602 12177007624391718 167830638151794774 218917766773939938) (.w4 133916484383116330 133212334326879326 17382263099949402 264383443381617838)) (.seq (.w4 27098865545871922 8381948849362026 492591964685526 202739153090446342) (.w4 70645785755898 132930623036392050 12177007659388614 167830638151794774))) (.seq (.seq (.w4 218917766773939938 19070894125384307 248894250304083586 136445847683144202) (.w4 105346066754244298 106046502784926042 153761947922563634 57211607989290706)) (.seq (.w4 71567201167541846 115055243996501042 259172253199437606 264414956575199238) (.seq (.w4 30328930928237449 174445815502147954 250307762941919858 132930610153196486) (.w4 108722907457457862 167829826476510146 208650007332986594 139823379839091315)))))) (.seq (.seq (.seq (.seq (.w4 119699804560888670 174308647172246094 177545712470132378 143485144417896070) (.w4 259172137265858682 23015060217105314 29913427167876194 30330056208744690)) (.seq (.w4 279997235235717378 133209731414164598 105345280775360190 8761105180983642) (.w4 119697236000178434 175714020612448022 6407260225210958 169520634890095778))) (.seq (.seq (.w4 26389462524428914 132789035057610838 108724088571239622 218920395358671522) (.w4 30188193427920683 107875905468047126 72134725231908114 85499761601613110)) (.seq (.w4 94930702296484190 92819253509556898 107175838792092522 108724110082117626) (.w4 132790993622472782 167829813591088326 108586738728672994 221597671650954234)))) (.seq (.seq (.seq (.w4 56931129479467958 71707930066093658 138982506863200242 28221064259768006) (.w4 226904688960672606 215193018768618 30329858861629442 11755641293051634)) (.seq (.w4 260470527222679086 56930798855854233 138840433601349206 157172831528619826) (.w4 42157588844053321 74451138839578 206113365475007298 106890902053917042))) (.seq (.seq (.w4 22031208709954794 174445815502275702 132930030243613306 278172767582621382) (.w4 208646751927077826 132790993622470638 30015150338677958 226939885020316510)) (.seq (.w4 25547485550282286 119699804560888670 172616717854771790 57217547930243930) (.seq (.w4 94366279256445834 107316498999609466 107175658397961918 167833833680477382) (.w4 94406351234604770 14147409887822349 153193673210926354 17382005458143214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93238588236039762 218074437077502558 132930610182558558 105909338806357702) (.w4 27095280094088134 70898185765302 104641632097993190 175011922420632474)) (.seq (.w4 269021450657532558 105909021003026286 633656085348755 184300158393326590) (.w4 93239017785590094 132930622963384758 278172767580396742 19777996027399286))) (.seq (.seq (.w4 93277084178647674 75967250241181 184298951722865134 80856996343382810) (.w4 98170632378849030 136871367228464602 133070570276589366 278172767580396742)) (.seq (.w4 94365089483918274 82688069840869454 208646751810030922 190634190579142638) (.w4 93381065208826274 119699757332633654 137012121898912346 106050076389215350)))) (.seq (.seq (.seq (.w4 95918320371206778 22732800298912638 71294337619774 174445815502145382) (.w4 189787696528301534 72130911368320678 57352302531380910 95351390049601106)) (.seq (.w4 206112953035983498 138982502568233562 104786969362632382 167833855191879666) (.w4 208646751821831906 94365089483919342 190634190472845390 137012121845434786))) (.seq (.seq (.w4 156297186526530235 59744934352064938 157139695818311254 93241848086859082) (.w4 107316567690514214 112244827882593478 94367722333738794 56931365706828379)) (.seq (.w4 190634805888487670 137012121896554278 109427582775663814 98167346676041422) (.seq (.w4 99715201457362695 56930060037065126 185709444594862350 93947043288779494) (.w4 138701031886490226 93381146839289838 202559302464767574 108160137905636930)))))) (.seq (.seq (.seq (.seq (.w4 99858447103756966 172476482836961282 86063626353316522 57493306304170778) (.w4 81840586846307930 136447475380193550 118293121088949286 42153873597858530)) (.seq (.w4 11752433046847490 133070531756888738 107320540511933558 25547507200494710) (.w4 218917766703681518 99820742689754814 101685887064935078 194996452381230674))) (.seq (.seq (.w4 190634805792152990 268881967415495102 136308421544971114 143630516176490290) (.w4 118298348067426106 89862756828775138 96618027460266686 218917942784756338)) (.seq (.w4 94367722286943198 104783438994017398 23295749150182378 84799961250731906) (.seq (.w4 136594204347272354 107175662696730418 28078827697933254 251957877443335006) (.w4 207943914713187854 110690414730351438 121107810685619158 99155283662538918))))) (.seq (.seq (.seq (.w4 138700976052046470 143908464957263726 19776935110447102 28078827720084770) (.w4 251958315508110174 207943914713187854 110690414730351438 121107810685619158)) (.seq (.w4 99011982078707878 78041525112605442 136450812742141522 137012121896816418) (.w4 19777802693315558 118297768216562886 96759623993328354 94085959513737938))) (.seq (.seq (.w4 106896803251293514 208646751821957722 55664951654682606 174444973921473186) (.w4 85254613470480830 31039417263784977 12455974435231410 64956950150974538)) (.seq (.w4 86910662642305482 56930060006262386 28079729605282062 118292537037227566) (.seq (.w4 106890901966622026 132930610153197350 105913449146551270 94365089579469942) (.w4 93240933342189646 81763526 0 0))))))))
def a7 : List (Nat × Nat) := [(1806,71450893344234273483784871908422967342),(1146,5798637529009270486735507352512010951959322660),(1440,10466126953256730178662890316603421),(1778,221882714392009451338518870749159516004381),(1878,328066101102872379590933834348515828236304),(45,172879561110893158286311931162727702200332),(1482,626470505075359447763355443229),(156,4739254121619619664213027231294074483271802911),(1850,314466089270703598897283276831),(1116,150218368044945863735533725),(670,626470505075359447763355443246),(686,163818783515610441950978205),(662,626470505075418041287822647361),(668,2821372339530660095425275904503577570727665680),(623,42041723937504495255157269079202963472)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 87789387178379709 133071351876754313 95918320515384094 22732800298912638) (.w4 71294337619774 174445815502150538 107175649813663590 167833855191879666)) (.seq (.w4 218920042930708194 259170930293804230 96759701290027938 96481940349094610) (.w4 106609332589235510 30335403431888450 27942015916376066 102816940884558158))) (.seq (.seq (.w4 96618027455941502 132789095299877166 144189952818876102 208646751982260898) (.w4 218920042930703302 259170930293804230 187570565651303330 148973017371839185)) (.seq (.w4 121107862256814246 136586121195881306 144189952818876214 148938048862096674) (.w4 269022636064574162 209353153683590514 83108087674110806 30333603824602402)))) (.seq (.seq (.seq (.w4 107175649813660142 278172767617093630 19779984507472834 259170930293804230) (.w4 15411581837839266 94368864836062538 97465255914215502 269023319000548950)) (.seq (.w4 201187493062839666 138984744442074942 144189952852691942 118292395220175571) (.w4 97461099408720518 45676313620710242 183455613188380850 71685362359174))) (.seq (.seq (.w4 133071347665668458 105913449146551270 218917766773935222 259170930293804230) (.w4 119698060709137314 84832401015379154 121108218739101885 30053842539842518)) (.seq (.w4 78180205238096130 55669246577541122 15413342855170942 87755547144946434) (.seq (.w4 19776462601391302 105911327380933242 136594221608015950 259171355547602742) (.w4 242112154553486242 106046313829702974 120964938664709826 78885108201069283)))))) (.seq (.seq (.seq (.seq (.w4 110692605187789350 106609332498009398 226906424131391278 133071351876753858) (.w4 115055218324052047 30047825352002678 143485561002466618 23855048493991558)) (.seq (.w4 261427858371446278 133489565690693142 234969631455383274 233982815342236766) (.w4 232007169080891782 133071351960637222 242144022247050146 48629735239781302))) (.seq (.seq (.w4 174445811384909826 46552615830490814 45391935460023681 208644746112863982) (.w4 34976463700824562 261005061804072202 218917165329482590 120967923705513514)) (.seq (.w4 157275957030653934 71707496291306082 261005654450576690 242144022116110186) (.w4 261036908962321246 75367783461488697 65095879476446814 58762890046149198)))) (.seq (.seq (.seq (.w4 27801793717407030 261000938503865098 136730707147952850 104786969390419762) (.w4 174452605952921402 214419822575980222 57212441408246462 58766154337161766)) (.seq (.w4 169524444491220938 107031716766483210 143908486461722406 214454071627026234) (.w4 250586708014076905 69457603625026262 105349945046402930 91555996143126910))) (.seq (.seq (.w4 267896491448666646 136446925629231910 116323719705071394 270431488497751082) (.w4 143483662656538570 121112140184323847 173183417310055754 57212278034732754)) (.seq (.w4 45954301157246726 153477780939278450 58766154337161646 144330535715669962) (.seq (.w4 174445811315183610 214417942487567726 104786969488331426 246327720779125458) (.w4 103656856014756710 115055591888194050 75789459154865386 55525335189228490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214422052624864094 104786969488331426 63264973620450002 236797701655465966) (.w4 133348772404331770 260863426734129646 45951419184516090 159248018037083034)) (.seq (.w4 88314928012529794 55524137000701802 143490358493778782 132790993776874146) (.w4 90004400556803846 147569383482367499 134197651345051834 213991623956827866))) (.seq (.seq (.w4 9078493605463398 70444122177698 20907898820303598 11330151846969542) (.w4 104646579771350346 106751977111492778 107175658397961930 214417255196198442)) (.seq (.w4 104786969488331426 213571915355065506 138846021352493430 132790993678829658) (.w4 143486042066060966 188379594628105990 221596988745254578 71429401436817706)))) (.seq (.seq (.seq (.w4 106194460129691714 137012121896947562 143485522405822318 165583472755771759) (.w4 84943125204371758 93524860717567306 75226676544211454 137012121898911782)) (.seq (.w4 278171337392852986 259175474453878734 63264973620448162 246787662329122798) (.w4 162907020870222150 170646569121154786 195420520286980418 92115737849300842))) (.seq (.seq (.w4 59745355258857326 81277641247229522 272259138772077442 64953350987649762) (.w4 138841696344808670 137012121896816430 144329569350389602 55524278627536698)) (.seq (.w4 87893501540897630 70583065274159910 57211977547193674 113790311836616742) (.seq (.w4 143490358493775622 242143970561432774 106891881447197363 246790704199307942) (.w4 103658952049885846 138983460394309018 169523628387666918 263814575929103142)))))) (.seq (.seq (.seq (.seq (.w4 73396346148298034 63264973620451278 259172463784562030 96342200426761122) (.w4 44832116533532059 17385149293462730 25551815056497346 159248017961846042)) (.seq (.w4 91129273966596378 107877438840182170 86913424366443850 113788499214010358) (.w4 55525176299292422 143490358493778782 259175474453878734 116286281538800546))) (.seq (.seq (.w4 154741399059764186 183451318316112346 253826968937369574 107882352413180430) (.w4 57352263876417690 138982506820995602 259172145821716170 47077306234375074)) (.seq (.w4 106053735630705502 184303395922481134 107877993021377698 18545400472473290) (.seq (.w4 232854218243512021 140952891936281694 133212274256452158 137153065540325058) (.w4 132791143919061958 186126301291515575 253821737604415502 134616981932148226))))) (.seq (.seq (.seq (.w4 133211333427924662 47077306234375874 106053735630705502 263815893346652142) (.w4 104786969328551882 236371805234564791 58196830583592270 231585278751347402)) (.seq (.w4 18512131616606750 55524995852734246 20199873389466462 104786969462507270) (.w4 120971260888944318 87433730636324578 87893561669125946 85922910445439994))) (.seq (.seq (.w4 260014251591406282 132507620356327958 259174628247929406 242143970587511714) (.w4 18510632847478126 267899947882090478 260014251591403938 214417749084408342)) (.seq (.w4 104786969488331426 120965801848016574 143482434277940962 67769890653444534) (.seq (.w4 81559154944575378 270435259425949274 136871371642050134 137151957444267830) (.w4 214415494115954358 167833507262962886 54368994 0))))))))
def a8 : List (Nat × Nat) := [(1762,18963824918257576976431),(692,16070943777377023987394408594009426442870165186034279318413353),(1976,76473450326581963838300225),(560,345761115962390237614405788657816906874921),(1555,155351690758982000188170302),(1854,5152326311300917781309748725424190),(1720,628950011931389062646105481281),(1523,42208120872934575052461524500179591231),(449,628950011931389052200677810222),(941,37388715961446227410115848910399848496),(131,628950011931389052200677810235),(1645,628950012706323486811630444609),(366,1190975093917039167843118719041),(414,23204159840461800941906841158951435648697943728186)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119705722903399789 58377940797686286 148133952482122201 105765706428258126) (.w4 77056963887824910 61018052817128682 109287326338061826 156995135829903250)) (.seq (.w4 136869181123925410 144329565049917238 263395533112804906 121111676199177158) (.w4 144047514507611010 214415494115954358 120967923640638662 167833846515834594))) (.seq (.seq (.w4 57071407374736098 18510632665418426 183418488616718318 250872344845025722) (.w4 199782489080530534 89863242210415762 96618027420813006 119704301269223726)) (.seq (.w4 20197266368954894 167835998305323974 136450318624168674 259172141526617802) (.w4 120968262979881890 90114567618109154 263814167908518426 89165383039256998)))) (.seq (.seq (.seq (.w4 108301893316186106 71854513075194734 138985659477984862 214453126859656558) (.w4 57634013855681297 138841696480728622 109427776049451014 58763122106599251)) (.seq (.w4 263818278297339778 87893553004087122 87612142576798714 90848816892937810) (.w4 168114973751841470 86063793862548786 61574435770271738 102957794466924126))) (.seq (.seq (.w4 138982506863201286 104786969386486762 109568513662848366 31174299724520162) (.w4 25687883962456842 143625254891229990 12175517305737018 22589052068594551)) (.seq (.w4 29626626687567194 49047961959862386 492604872131822 107175658497579786) (.seq (.w4 79026283713726022 263818561606846038 120964938645311166 210583065911693294) (.w4 30329003902572830 119698017859998166 133212948474827642 201185422920060614)))))) (.seq (.seq (.seq (.seq (.w4 12174022647160138 26396711168216182 116320936634810454 7534628993962606) (.w4 86907145039578946 75088047900532114 12179932427519574 132790061647994186)) (.seq (.w4 259171355547864770 242143034294733730 93665920301597666 31212917021019502) (.w4 229055435683729837 244535906512737962 211121305093490 30329858629632002))) (.seq (.seq (.w4 104786969386486762 38214336277316578 115053582039552187 153899993377872730) (.w4 259170208801298122 97465682217828567 136733988301245398 144189935673610026)) (.seq (.w4 22456207718450758 158965048441737699 161074959524891722 115055871018994978) (.w4 153057561295390846 7534629117432486 266769646554124474 132789980066155514)))) (.seq (.seq (.seq (.w4 143908464991865830 93665920301600570 69597903033797998 268882624470129862) (.w4 63967059049384938 269021450674046962 217270887269204854 63548364103684697)) (.seq (.w4 158964885093680886 167973570454033450 246366193910350546 107171827190924118) (.w4 144049211069501446 69599066823525958 71566964948409542 102108000678774982))) (.seq (.seq (.w4 7568881529849430 169520888201545785 45389315505982478 70383986476402) (.w4 136871380014531434 34976463700823742 162907152997779014 176555409021800930)) (.seq (.w4 71567304267339806 269027914579381578 107316576278351662 144189961406582462) (.seq (.w4 242143227693567342 7565591421588130 70301886590815305 136447179151970838) (.w4 143486273994428206 110656996728573954 201750700750865042 57071287131378166))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136590858545989582 106613026275921714 46802029007770103 272543319659839934) (.w4 25551183609663234 21888289509934362 279864529358490590 138978499637608782)) (.seq (.w4 259171355547602634 34980655449574306 120966729698444870 7565591467990754) (.w4 115054788685139017 66925647191410538 57070788909008846 119699701394901254))) (.seq (.seq (.w4 21888289509933782 138138051986394078 273523667508988642 136871375818656930) (.w4 259172137237417782 144189742400080802 167831179325676258 143490358493776486)) (.seq (.w4 106608877238946738 162908558468488799 269021450667100358 136589905108868702) (.w4 144189935673610094 217482952252791522 118291617920911238 246364351381443238)))) (.seq (.seq (.seq (.w4 176557221410308950 61293467596822194 57072704646225294 268881095566494190) (.w4 138982429553794526 107175654102862826 143627011453164742 56513491193630714)) (.seq (.w4 278171337345929890 7530407060377582 279857398618496606 273523538505302350) (.w4 167831179325672422 143490358493776486 7567223576501855 38781027298121569))) (.seq (.seq (.w4 72803134873210570 136871375744993598 119699795949028215 9078519438710850) (.w4 113786618225819650 75230950052397270 57211526398937354 71429448784873046)) (.seq (.w4 20196458858350582 167837802231569714 132790061672761958 278171337356287174) (.seq (.w4 113753934563184622 166281572384047878 57070797508118618 262973170346690550) (.w4 273561759446925846 281123156640990021 12175972512373514 56930059976508998)))))) (.seq (.seq (.seq (.seq (.w4 178105578653815458 27237877472236142 107876111628436222 86769736235552074) (.w4 132930734734641418 93669145869093862 143490358493780706 31071852953672902)) (.seq (.w4 65096343349431105 170505685593557486 119702587614365994 171067256787242294) (.w4 136871375845921490 143625804711136234 109572623821115194 167973050752506594))) (.seq (.seq (.w4 49189248104894142 34974990425070242 108441527030190754 108584046917260014) (.w4 169520579020000586 113787111912047366 90848898539264030 136727417030641750)) (.seq (.w4 107034916618309418 242141707172519518 259172463784562030 101374524454276002) (.seq (.w4 65096309057456906 93382439623002606 82544278688434186 119703042952858342) (.w4 27515005942041910 75788905016263450 107316511853846110 137153065513983174))))) (.seq (.seq (.seq (.w4 242142192606449646 132790946393951202 169518534692085343 166284995386737414) (.w4 73114862584662278 259172137264422494 107038249519090594 155309622229437030)) (.seq (.w4 225397888813044830 70418139775998 136452955880489454 105908157714337482) (.w4 213817197661192278 167830522215734958 79449535614885686 57211968765892306))) (.seq (.seq (.w4 266350728319666606 118995313883946398 136445821766800082 133071347671043874) (.w4 137153065513983174 20619444449512418 143485294639251542 246927532258331574)) (.seq (.w4 277609817605998150 189646254590724042 56930966236104282 136308421691383186) (.seq (.w4 137153065657765742 29456856165846346 167832678289314714 107878014436053986) (.w4 76072123741838186 107317508213773146 104786969362632382 229999898))))))))
def a9 : List (Nat × Nat) := [(1720,76776124503343390161215553),(468,1712159030513781613028215570537892167019351660202577385756123605377120),(1070,4460585995665410936330605461316892476853198896),(1144,72783833142306266922077448754858237993),(1254,39281436120000274497395491054310587868733187301424),(1149,2241480814869342000084489093340829958564945964),(53,129968934236275281637925009),(1552,703179261606313006316059353117),(221,1059753144680409266910982709292),(665,76471974415872551922704446),(1943,626458414414827945350794674205),(411,221882880403502346363824237847239870103581),(706,2843618626921904588586517448441165150887043117),(1754,32812415850079907256716402411583905147024482294064445468604933129358925256437109921403055582206074892)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 26388371427629929 69033608608025318 90848460427429874 273526343190251094) (.w4 278171337345928310 143626792445876962 12182225938455403 199219036548040262)) (.seq (.w4 106046537301172022 79026949517417322 190350448793421810 107175658366766410) (.w4 242142192475115506 20619444438109154 26388371667488110 99470598718824030))) (.seq (.seq (.w4 49047536657046341 240175896190190074 132927625103606862 3026485255146434) (.w4 162907153057022702 136589905108861586 241615483461636102 222858021247850337)) (.seq (.w4 35958709779103994 276338060533370586 133208932552213346 45954060689542850) (.w4 246959913000698442 170508683459888965 255376356763437490 241583434334408050)))) (.seq (.seq (.seq (.w4 153761540807134282 57352405607450618 240173645880826910 169521936230320870) (.w4 27936707144385286 273526540674075810 107316576278219894 144329492152913598)) (.seq (.w4 278171337386430458 107038249487503342 27236356047473254 167837471620664482) (.w4 262726085208639046 78745023532572065 75085861860608822 273384312795105026))) (.seq (.seq (.w4 118997199351127618 27937235424973522 136308430159940534 143626848274419506) (.w4 272576597028441914 174871558478433569 211486353460298 245665719137933246)) (.seq (.w4 104500898778252570 159246729526316266 169521936173568446 24559514449157942) (.seq (.w4 71567304267334402 34975007577016014 265650219351082938 273531325428864598) (.w4 120971260819868642 138982446733926114 259172145821584362 78575193084595106)))))) (.seq (.seq (.seq (.seq (.w4 136728383513234230 240035282349821750 38215736491969850 74106411647044622) (.w4 211885165802623786 138982446733919878 137153065540193258 104786969327636374)) (.seq (.w4 20344467887133707 167127852736252830 136589046175435574 278171938724974574) (.w4 104786969327636170 57071901303184766 237040197604679134 106193395199706174))) (.seq (.seq (.w4 136590832914468054 183454513915694058 265643063809216414 269021450688995042) (.w4 149815495578324846 633320846328234 222443140201383114 132787158165036734)) (.seq (.w4 145846763327917766 68331243961517898 114633766134549770 80011205675912462) (.seq (.w4 171349805579831526 136729676298390786 143486261116735286 278171938724974590) (.w4 104786969327636170 69033690158013822 269021450674047062 198651408366800750))))) (.seq (.seq (.seq (.w4 13723264485889878 17521819448442886 13022892760957442 96480773169679614) (.w4 20343995265781006 107175649782727314 13760617813970178 13725403437139945)) (.seq (.w4 167128905003237826 259172253199436818 183455716399582114 265646074716295070) (.w4 138986479634024434 106189688628478343 136729968254456342 144189961408810794))) (.seq (.seq (.w4 23151954863752435 13725489317479666 278170916454596962 269021450667105662) (.w4 42862262872149870 240034574750778586 132789095228448446 34555342040010434)) (.seq (.w4 71685358781635 13022892760964290 96480773169679654 243408834090044798) (.seq (.w4 116460651740201410 107313642799434830 140390023453413062 140672718131105690) (.w4 245629530803998410 243409001647905446 76071926060221502 74106411647044554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159812277926302506 105060953871292294 136727296741278462 143626663563169586) (.w4 69603177125318458 265645275690900678 57071342957430478 240277284390903262)) (.seq (.w4 76916617353043646 114773597253601394 104786969390026542 183455716398796806) (.w4 245622521509253022 74101828865166350 43419308455297034 276908342202928390))) (.seq (.seq (.w4 136871380087538258 143485067222781638 133212325718986650 79906039176796935) (.w4 244253220414098053 143486261082266294 282255622538498050 41313885521117206)) (.seq (.w4 47646990786430106 33146571210691734 117304806291472386 102812276446529758) (.w4 13729333372195470 71567304282278826 268880025970476750 136589896667045342)))) (.seq (.seq (.seq (.w4 133071351936520046 137153065513983174 183452301896912878 105350499160887198) (.w4 28080707806268386 16395961643666778 211743138643542118 200061705055572422)) (.seq (.w4 117869345183042818 42432608460801266 60446766281326650 36381746794662810) (.w4 222863067884226410 172477084154010194 66923057325607334 156994405650597610))) (.seq (.seq (.w4 243548746952413058 218077860147037142 93382224848556122 136446865483041302) (.w4 137012121896816490 143626663563169646 32303537941057338 278171711051863134)) (.seq (.w4 104786969327635378 172581384229293026 28078922146845578 282253824044636938) (.seq (.w4 57071536247477030 136589896575289194 259171359846502194 105063801477991330) (.w4 93384123218691947 117447175696484438 121810819490979418 136730706984635726)))))) (.seq (.seq (.seq (.seq (.w4 104786969392254770 107035238741118962 175997495954213802 117872746825975930) (.w4 66780765031304582 259171359846108966 66818328889461666 48769875713397409)) (.seq (.w4 219019770139890 57216787681579598 45951419163148738 261140202901017126) (.w4 27374264081124674 137152846398292666 183455604726763502 259170208791728030))) (.seq (.seq (.w4 34695108841507746 237080749638976187 172477084334757106 163469833330821542) (.w4 183455694845055878 69597902898794398 26989731351960774 237075827469393597)) (.seq (.w4 164876009965688726 117165696423367330 27799916781179694 117870169851105646) (.seq (.w4 137012121794714378 183455694918061934 259170208791728030 66780687796079522) (.w4 237038960783723434 156997871713721514 27521611525588782 60449987509814046))))) (.seq (.seq (.seq (.w4 105062573120488122 137012121898912738 140672718234652358 240277284385529570) (.w4 156997940489035454 20202763915691822 143486050656388058 278171938724970598)) (.seq (.w4 53277030333386442 216665442822455838 140672718116290662 116853912927276746) (.w4 258644487604212366 171630421562693945 139689819183321762 167127526288592206))) (.seq (.seq (.w4 259171359848337194 183451425726466978 24597941535707038 227227330100401889) (.w4 167831196505147998 82688069876915802 24562245911518430 143626848276126902)) (.seq (.w4 259170208801296186 183451425691601826 66784003670216606 120263394433861483) (.seq (.w4 57215434795452686 19072581816226026 43417521848123402 237079087547354106) (.w4 2604118146881550 62228330 0 0))))))))
def a10 : List (Nat × Nat) := [(1706,326692009877187006506992553606403840008221),(1716,128153553204397948336021529),(1754,25922542346032850034290982564980318237),(1976,9334957814437567373377),(304,18818093722479452293516062607759892999346472452107),(97,70453161001493837169991922999485743144),(1729,2636191664186887348254500555368717481166621956211319717929),(567,990424876625315336314816700432),(673,675162756155565429048947533858197158871052),(1730,76773652518040322269765690),(316,5395462658363867691273030226509835),(191,190083727164737250777962300278084701530818337931903006),(746,5131947330889259261148219587420190),(1539,403600794487641037503243608109),(1837,42208120813501968223957059770977746988),(474,258735028362437546389738119976447903856171547003227774930797799421697680282230817170468749323)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137012121896683369 137153065540325230 183451425622921114 66819188042305438) (.w4 121811820263839457 152348900271784322 216672473641583134 259168164277715506)) (.seq (.w4 3592042341796770 133216521862190174 167837905435656723 20201372297795062) (.w4 218073307530595578 119417500535818846 82688069817535162 144330531405634782))) (.seq (.seq (.w4 183455712103829498 69598753437323166 66783174580051142 68193362678022675) (.w4 34556175323959386 69599084024759258 96618027422260446 206113566238017838)) (.seq (.w4 106187051310450666 93385978760206650 157136354296924146 136589905138878766) (.w4 143486273964809414 183451425691602946 198268002166181790 3589864681314617)))) (.seq (.seq (.seq (.w4 232992537635095227 15552096107960122 183451425723711562 209242919077744542) (.w4 198232293704666445 66780507330647866 143485067222781738 133216521862190174)) (.seq (.w4 18691352151099243 116038138807650949 18651374527384426 71567914091872822) (.w4 265650219351082582 138982438019991402 143485067222780906 133216521862190174))) (.seq (.seq (.w4 13729333372159851 71567304272578782 268880713221342926 107316576398548446) (.w4 268922644975393990 12458869216578625 30053799677592290 88172962040971842)) (.seq (.w4 73991561879382 84233575128963226 57070788894202162 167834722742240858) (.seq (.w4 59467006988453578 79868647156290442 138841696388974714 132929832793607978) (.w4 105350499136638662 117306489943428442 243443868327151466 212422880598193)))))) (.seq (.seq (.seq (.seq (.w4 48344811206672386 46939493665932570 261143776237258282 117306489919704398) (.w4 259172145797860698 32303542233140130 278171711051863134 26923473929838042)) (.seq (.w4 245660813350766926 172473794324792678 57214910845884722 56930803134170990) (.w4 137012121899698434 69598749007089518 64671399290150086 46937646832360198))) (.seq (.seq (.w4 278169683946704150 43143923800512407 48626290432999430 107313737196963166) (.w4 167796116355092166 226663761779957438 153055211958111178 212445083468502058)) (.seq (.w4 198232349435299126 144330355323765722 140390040667099130 140672718131105690) (.seq (.w4 259170208926731978 260014547948866466 82686222956955342 115586712944843526) (.w4 212482591419601550 83811611856013369 136871380115588742 29596975178915014))))) (.seq (.seq (.seq (.w4 179373294027342482 211898682379518 47366048485282534 88179271369556426) (.w4 57212441319377914 81136899427075950 138982451029020546 32303537907239914)) (.seq (.w4 183451395588295602 278168700272840606 93386240678364718 96618027422255190) (.w4 268882169332697390 43283564958418794 54677783389082774 117587689842083214))) (.seq (.seq (.w4 110269714118674666 220466067941690622 49470762635695894 226939202148697006) (.w4 107175658397961194 32303542236549126 34555118708790366 226977981417326126)) (.seq (.w4 49751494761845653 195836595322815318 22307830389212346 38218064262136418) (.seq (.w4 47365198061305870 117164644314451910 39902576366651718 106188782195901998) (.w4 212447733547602594 226661309256243254 63967479909520898 157136354296923854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 268886399890950446 132930610182555498 140390023453413062 133212325718983574) (.w4 104786969327640290 226805249668909994 133071351968892226 2604629360447382)) (.seq (.w4 352605254287810 222435843051689450 197423800439216722 25128442759550353) (.w4 44965646857339918 197385721337677058 133071352046099930 106750370743390102))) (.seq (.seq (.w4 54536787170787778 39622243719780630 107315626970777022 114601430300298950) (.w4 178812173817284586 222858923060167162 136589905052112274 140390044962852546)) (.seq (.w4 15833046920661954 243444735800185950 22451217890345813 13021789147957926) (.w4 24422629408315462 106188782246103834 24981838354907746 351858901452370)))) (.seq (.seq (.seq (.w4 109285853117095326 7952834216133846 197391781558160378 243412721206892722) (.w4 108299238955747314 117875753498905450 107316576278088970 104786969362632390)) (.seq (.w4 140530760969687026 15833046995504090 140672718124811522 243444834712489674) (.w4 22448550675022677 153196271517636866 121813323529652338 61151183941603606))) (.seq (.seq (.w4 24981838354907746 266767919915402834 107875527530448086 133071455136585906) (.w4 143625804711136230 106752599831416634 25545230688259010 140672718198867818)) (.seq (.w4 153935792118501066 167832695668412681 138978512597488818 2606875596889286) (.seq (.w4 45673380288861278 71707925825492147 177544806232033638 178812173817287562) (.w4 222858923060167162 58762597977625778 107316503264041734 140390044962852546)))))) (.seq (.seq (.seq (.seq (.w4 105908157831907258 25545230688256074 140672718198867818 243444834712489674) (.w4 3595418266441905 136445074432137990 140530666476605122 133212325718983574)) (.seq (.w4 243442708542463714 22732662802285397 115904195834484666 116462618920293082) (.w4 153934868540230630 22732813126140757 119141158066657210 167128101843964634))) (.seq (.seq (.w4 107175765671088406 265645249922272218 110833205338342071 213713584824324550) (.w4 115198816207833442 136590832793750822 115236925440592838 56370249759657017)) (.seq (.w4 213716071666485134 114495128763042146 115197188412082314 182750963694240466) (.seq (.w4 265647290034098110 189506268864123110 134338023782024902 3589302233009050) (.w4 143908486456085446 259170208697749398 140672718108429218 19211962116411082))))) (.seq (.seq (.seq (.w4 43417525930230630 222436929638433378 63826317256363930 136312398635665938) (.w4 57212909365956390 87188628604258726 278174880707190162 102285211076202298)) (.seq (.w4 212448115682118893 266769646548749146 136308421663722490 137153065513983174) (.w4 53270240023125730 107876936446838290 221598040972526702 108581804850093238))) (.seq (.seq (.w4 175994043868975778 116462601708175474 107316576280448806 140530666476605122) (.w4 259174568114200290 100283669229439906 75793401852921550 212445031841206926)) (.seq (.w4 259170208797101866 215829138757094306 83247983216101234 222861916874774519) (.seq (.w4 138841696266951078 16537640707493570 134513919813162078 34557592729492661) (.w4 214310194641176150 0 0 0))))))))
def a11 : List (Nat × Nat) := [(174,510069683749669425099217166347),(1486,403606839116739110649117138989),(132,4178456182120488661306573219815435),(429,174243349440278577394507477074247231578123),(1610,5508869416174719949110020119031417931825528848),(474,5131947330889259261148219587379230),(1910,341709838333070731417695395851),(1402,2474716438812958307572286948196363),(320,2799286985953035020326988732014603),(1380,2190765185682596266068009895952395),(1729,42040912534644811867483847444308271134),(726,2821317881723373967920560610302041809553416236),(1509,2821317881723373967920559540336840689402101804),(1533,1342003476072630840400058491025),(955,1282555148485568885746469134350),(1522,1432384579029251608258834271405381326010880174080298688107322846576654)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116463765769488361 144330535715802926 3589791782342638 214312075710633054) (.w4 215825549093439181 218218421448677322 134474676583728074 212446474933568842)) (.seq (.w4 138985697992049110 278171938724974578 104786969327636170 222407845255383978) (.w4 19069936154906350 3590246933401830 140672718231899846 16543704138616522))) (.seq (.seq (.w4 132927878661211402 261141975755099846 276627640164879638 143485067222785726) (.w4 108723775072048222 115583783938360282 57077261559075718 143626848294995662)) (.seq (.w4 151083435415739871 269021502247737334 269057017358389102 231872466228546837) (.w4 144328607317429150 183452301899796474 222437724330987422 56930180326952858)))) (.seq (.seq (.seq (.w4 143629841839496606 212482608617164578 56507310772918053 208538832210824894) (.w4 109708173064865281 265647294412164346 76072106606138018 56931082344008918)) (.seq (.w4 107876601480282114 54679634740582578 231020593617110378 132930717556739878) (.w4 137153074140090054 32303542233141246 106190500281652318 108728198899113438))) (.seq (.seq (.w4 74066224712064198 115619413708966246 252243247959183150 56507267703178462) (.w4 117871144849448318 83248537273305098 57212084874315366 56930966227585054)) (.seq (.w4 266776037403459602 222438892478465242 46940279589509714 269022949639261198) (.seq (.w4 136871375818264358 133071351960244078 137153065513983174 152208652466982810) (.w4 259034134535315170 259308824574493898 45951419176649198 105905739526373826)))))) (.seq (.seq (.seq (.seq (.w4 66787366402853722 133070570279603114 183452301897043862 105104208556265374) (.w4 105905739765062897 89160636163522634 222438892651748446 140389705625967186)) (.seq (.w4 140672718131105690 43947319930982090 277041752315069674 77057002604666030) (.w4 153758899391104698 57352311135737166 167831596156785914 109706596654057022))) (.seq (.seq (.w4 107316576278218422 259171355547864766 143486261116734370 32303542233141250) (.w4 2606875529776146 133216521862190174 167796631669114138 46661819698579402)) (.seq (.w4 2605045913421110 183454513915694058 278168704567807902 159954437009475735) (.seq (.w4 33008062871703286 143485144514894242 140672718131105686 43699009493995210) (.w4 43417525926167502 61154499712850098 237075591475430994 137152846500007922))))) (.seq (.seq (.seq (.w4 111957498909596067 259733347763031142 2466928446082146 32302451422071706) (.w4 108723775072048222 133071583971969174 136312398635665098 86907145039580966)) (.seq (.w4 278174880707190162 66819364010659642 111960080068448485 89163480372512911) (.w4 104643487506304002 105623856704066210 107314686372413690 32303632394296518))) (.seq (.seq (.w4 34273643732079710 61151763688128778 107883425987888754 137152846500007922) (.w4 7534255308310671 82544888513759338 107316572002126814 140533170419863534)) (.seq (.w4 56930085781835462 75228351623667102 266348348908046946 143626792533036026) (.seq (.w4 230883944999227246 259176573881223018 39622281327381410 115587709311714886) (.w4 169242664561088218 153762752078350282 61152210426596450 353581067076790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 222438892478471582 107316494673844818 144329492152913606 143486054957912050) (.w4 278171938724974490 115582701419564746 57216061916911322 167832107071378122)) (.seq (.w4 136448287267954066 143625804711137134 140672718234652474 258152521639464650) (.w4 205128417596867258 167831595987571390 36380655803504386 42296397944789182))) (.seq (.seq (.w4 111541466760938442 107316576280448806 104786969386749634 140390023481331698) (.w4 133212325718983574 77343738886425618 114597861113791754 48348397557843946)) (.seq (.w4 33848613660329514 181623479019177978 270431965187740366 33008062868424650) (.w4 136589905011873538 144329492152912874 32303653905174522 108723775072048222)))) (.seq (.seq (.seq (.w4 66781362048533466 143630730895100054 34411340380311406 41166825593439602) (.w4 132933358866071562 258152521794654102 181625136876552890 138839673555587522)) (.seq (.w4 104786969386749806 183455694924353542 108723775200104350 157241311505352554) (.w4 75227041587069142 111395897500960346 204144797167193190 77058896675675838))) (.seq (.seq (.w4 36380655817920870 136589905138882750 144329492152913602 183455600435335150) (.w4 34695108865888158 278169683739739402 111363321278826646 257765780230572010)) (.seq (.w4 136589905062207166 144189935673609194 133212325718983574 46655862549056530) (.seq (.w4 89157948449791135 70162519333080166 104786969502880418 133212325718986734) (.w4 266769646558316234 137152846500007922 108159953331330207 167831596062544938)))))) (.seq (.seq (.seq (.seq (.w4 7388724620499362 257760785298555974 107883425987888842 66781323423584614) (.w4 107316494673839066 143627011453164742 183455600428781562 105064600502865822)) (.seq (.w4 494146939684715 108159480664755590 107875510467757298 2463891871960870) (.w4 77374499540898910 105203791635482873 57070410996844810 495353612540454))) (.seq (.seq (.w4 222860520821428926 117448627412737422 136453265068987434 144330351032602418) (.w4 140389830214094834 140672718103315350 167831596156784330 243552607066099566)) (.seq (.w4 98308805773823238 44546993991944930 156713862703810362 189648895994698278) (.seq (.w4 57070836167150010 90852308701610042 36385792710869006 266211760387459522) (.w4 143626663563169574 32303537941057338 278171938724970566 259170226099392202))))) (.seq (.seq (.seq (.w4 258715471618444194 28081545467101642 115619413669518206 238483760811285662) (.w4 189647006303062942 89158970716522074 169238567142493186 38491928799419794)) (.seq (.w4 136447355190971386 137153065516338978 183451391263182742 270431149320376222) (.w4 104786969419122634 164314557853699950 32303417706356546 169698291901994078))) (.seq (.seq (.w4 115620839736413445 2463891868291798 169698291901994078 117454026267626829) (.w4 67767181712760342 81560391813891718 1901727820092686 353581116099046)) (.seq (.w4 43425656516186826 237079087430828242 167831596156782742 107316576278089510) (.seq (.w4 143625804711136966 183452301897043770 270470757373775774 2463131568904825) (.w4 9607694774633430 63146118 0 0))))))))
def a12 : List (Nat × Nat) := [(1081,403602607876370459447005765679),(1641,86072259090728255363459198180326334475),(1911,42041703642707935424625286506269229100),(1509,8722025441018742721457317663326252),(746,626458414415192780901882273822),(1852,22931373623144793615456591490205204491),(474,626458414415192756712626462750),(1831,15712681499745667662453308429858334847743425626123),(1921,42040912534644811830590369743055101981),(549,264948488215860281704743813131),(481,5132046377578267365679440631832620)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120263901170698117 95492878067010498 68225016641953486 118713984900734457) (.w4 13728263826377794 62559769998331162 9642263956097334 68190970344309858)) (.seq (.w4 135323233437288326 207243461454534638 33144964893449358 247635004547465474) (.w4 107316498940493926 104786969386749634 2463891843125230 34555118708790366))) (.seq (.seq (.w4 270428267149598434 257905103565196226 51725847074934022 222864601138662394) (.w4 35959572923750726 132934406812794882 32303542233140934 117418099823018054)) (.seq (.w4 57071854064173270 143625138928289682 75050798750175226 83814240484133666) (.w4 141973126957829998 141937341228056849 229582850152794410 217894638784266)))) (.seq (.seq (.seq (.w4 107875510350839810 243264767988794546 55662894493012230 140530666476604394) (.w4 38773549588745222 84658970263067355 82968329295431802 83003591163580198)) (.seq (.w4 45675879835703889 116038336190551390 82972143234777090 133071351936519514) (.w4 257198814517463970 140672718352882394 193692501565050570 133074530313109714))) (.seq (.seq (.w4 207237362508431706 34552039186170798 69878076627780899 56366637578390586) (.w4 115899222380711154 18368722599609938 266207688736444782 106045807228029078)) (.seq (.w4 138982451029020454 140388842478964418 38773549588745222 133212325718989966) (.seq (.w4 63968184275508962 137154530053393238 154181445794762738 102814969487492890) (.w4 45673444708650222 207239260939027746 109426672139699374 133212325718983574)))))) (.seq (.seq (.seq (.seq (.w4 95076662638740438 137151214463944278 106892593145417714 57216774856704250) (.w4 266352592363392778 222438892444910694 71466148501694 136869773759940378)) (.seq (.w4 132929832793607990 140389830213832390 12174847159504794 183459569090364494) (.w4 82973238512390046 83814545332930331 157981427768690810 158016732586512166))) (.seq (.seq (.w4 17386953222194465 242281654230519034 241859905681428874 132929832916026326) (.w4 109427776013012678 133216521862190174 209242317853072903 76352645249700649)) (.seq (.w4 111540844094490246 104786969362763558 82546868403865911 172159085865666694) (.seq (.w4 108164883831260986 240736114745215998 71762491933610 242280060816001670) (.w4 107316576278216806 140390023477530306 2606901299446678 133212325718985826))))) (.seq (.seq (.seq (.w4 57071952874244438 63967720445646150 278171075363282118 137151888657554950) (.w4 76355405901697010 57071343118781542 63967720445646150 137153065513983174)) (.seq (.w4 66788191108931298 45109802142763946 59463867396721634 106047490695697290) (.w4 107316511853973286 133212325718990022 134201150569548898 111675306550040914))) (.seq (.seq (.w4 136448398745864266 140672718198606826 71286936470523594 36380655790264830) (.w4 107882519904322890 57211977383220006 39476975020475138 132930726144707686)) (.seq (.w4 183455600435335174 174342629145776030 222861104938687473 251748238926087222) (.seq (.w4 222858954298688549 134193201622877230 132224521766372882 230464425509981874) (.w4 251709012996457726 55662894477280010 91836530709040258 82968166257592454))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133071351965877206 140390036336090310 140672718131105690 270430513665216202) (.w4 111924020669384554 237074040984900934 169241981661022742 209206879988025830)) (.seq (.w4 4014422283714662 82969871199313430 105062573271092346 143625804711137134) (.w4 278171938724974394 269726064779300554 57074181927274938 87892311761684878))) (.seq (.seq (.w4 253259814137039586 205414213413835426 143485144417897626 237076364452107358) (.w4 137152923816238478 222858918765068998 111261473678495426 16120933377346474)) (.seq (.w4 80997901429705694 113085134085493366 87611755921343730 86062715895089418) (.w4 171490380012653078 136452723850021334 259171359846502194 237073284963175330)))) (.seq (.seq (.seq (.w4 36380655788818490 105063930231199934 106753450235073630 167832137262107370) (.w4 278171930097950094 81033665644924782 105625643428416565 205125694626791882)) (.seq (.w4 259172145824992394 211215180823202722 55526009431460997 277467435169547226) (.w4 211179120528263274 136729250981939194 259171359848337194 74769072589730))) (.seq (.seq (.w4 167835723414176766 113085043753682242 2044088755094770 132933358866202638) (.w4 183452301986959254 136453484087414686 157276412250262442 60307759734524514)) (.seq (.w4 82544712498743286 152633252937665482 34693176062841770 109708035522497706) (.seq (.w4 211181654469317306 87471559542377614 136589905138880294 144329492152913714) (.w4 140530782450946042 494078007247766 111253059914368010 98309200933753950)))))) (.seq (.seq (.seq (.seq (.w4 266210081054463694 137152923813220338 80997914253528770 73262351912602538) (.w4 107314957105039802 57211976425246702 112804337658562538 174866851225341094)) (.seq (.w4 45669806946850718 82545047433972882 156995135818763230 81419285057576370) (.w4 136589905138880294 104786969390419762 17810527283646470 2469707160813582))) (.seq (.seq (.w4 140672718198869082 205409364388679370 278171930097950094 98344376712630126) (.w4 170225232784985221 26389672798519782 144330462701489290 112766718927114242)) (.seq (.w4 48348397557843946 113928055575348778 71567914103674326 114350654636754518) (.seq (.w4 136589905165879550 144189961406586054 237076364452107358 36380655817916922) (.w4 278171930087987390 179900167415467098 113929515893459818 114352518603279498))))) (.seq (.seq (.seq (.w4 38780559136199830 111259253125088214 259171359846371114 140672718131104674) (.w4 33573125943004874 132933358866202638 112772182382284694 113935447191259114)) (.seq (.w4 34558563248050834 204565162794881698 95074746888163598 57070870503819250) (.w4 31175584974440018 144330462701489958 32303653905174522 105064600374809694))) (.seq (.seq (.w4 36239914028440146 278171930087987390 104786969316494274 24566569917585102) (.w4 76775751010156646 133071532380981354 183455694887918790 237075505451700126)) (.seq (.w4 276902199274610402 141654612222086310 183734150406409358 106191891825755958) (.seq (.w4 104786969362763558 33566434288010134 39336383579750414 132933358866071562) (.w4 2303 0 0 0))))))))
def a13 : List (Nat × Nat) := [(484,5172640917925204831639091853648028),(1827,29319366058031312990871563),(1008,497708722206115266701517119633),(1718,38386973796941482072186891),(328,702368727786030915909647115692560523436043),(1486,49268412978117567217786925),(454,626470505075467586386986786961),(530,22016109875415416086061504726841998573097030221840),(1238,2821372339032138687875887406977368671176319004),(1788,1307303068459226070718565801995),(265,104576584825608357357895706),(746,76471974415917082143629342),(1459,626458414415179233269360631838),(1188,626458414784145639940943257630),(575,3339367940586769816787470656366974127629705357336838265223119918705700058469102616587)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2606858448341245 237075745860814098 81033674238137438 46661974291584149) (.w4 32302528596214746 237076364452107358 36380655817917370 222858918765069406)) (.seq (.w4 114317026155761346 109287790127816134 86767335390645166 113509777299671438) (.w4 141656600672667222 33008707097533662 39056807081872262 107316571983254178))) (.seq (.seq (.w4 2041679378059246 36380655814116282 222858918765069406 143630730879372210) (.w4 132930743326674838 237072790950838346 217408300454450270 106615324136377513)) (.seq (.w4 170222904932764806 23999192866554338 183739381781693142 105202537451947118) (.w4 136730633909377726 143907352584851242 2041812420857838 8374814729109886)))) (.seq (.seq (.seq (.w4 185421720398790666 88175036691710934 137152923816238478 259174353413016498) (.w4 44687427496643490 36380655814115786 138841816616212670 133212325718983574)) (.seq (.w4 105065639731070226 113470866187164242 168117795427125046 87611824649344330) (.w4 57070788928801162 113084442408716354 104638432262034314 136446358714385562))) (.seq (.seq (.w4 107316511853973354 44966613355400902 45676116085899278 140672718321811914) (.w4 108301876084018890 266207650112673826 137152923813220338 112945173840334530)) (.seq (.w4 278170852118696594 113335497246448838 84378556005155418 175714011968113634) (.seq (.w4 114352419872511078 47362307328904334 217372364464391498 16116914261920786) (.w4 167269951623988498 8380149160020426 2041103767110342 36381746694389770)))))) (.seq (.seq (.seq (.seq (.w4 136452230080829630 143626667881992046 140388984105144122 133212325718983574) (.w4 111224069849161442 113509906322495462 43705911562403858 47643129676368746)) (.seq (.w4 76353538633826746 132929871451199202 140388842478964422 94930642118840218) (.w4 205409656595482194 137152846500007922 278171938724970570 19041805253807818))) (.seq (.seq (.w4 216670012842116586 107033421947535922 2607932150846202 113508849676129374) (.w4 38073573001302251 2182472599798722 109289589639020550 202877880659413934)) (.seq (.w4 114350439991676046 138841696339038442 259172141530550066 81558360330537890) (.w4 266348348908046146 143626792503544826 140672718103449454 231305380098285282)))) (.seq (.seq (.seq (.w4 45218849235471498 51721093584191510 7958456289264914 138841696444815662) (.w4 140530666476605122 183451395719365526 231306127557595038 266458180930047114)) (.seq (.w4 261987625794209750 113509906296015750 15551975874563214 138844462207274682) (.w4 104786969390419762 183455712103829498 94931501341282206 136449154884765266))) (.seq (.seq (.w4 86907145024506126 137154951007509906 231305380103655410 113054447471758474) (.w4 104638432303843450 183454513915697582 105064600502865822 266769646545864394)) (.seq (.w4 136308640677563386 222407475953733414 17388984699258058 114353858614597534) (.seq (.w4 142078533967742506 140530666476604394 183454762784850838 227116180666912670) (.w4 15556708779232397 55524428958993126 32303542233138870 34695856197145694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83956428485004442 46937393434528910 260719661211257870 113928399149668662) (.w4 136730634013186478 140672718234652466 75227393843076834 57211616585910542)) (.seq (.w4 205409656595089830 231341487898038074 25689133804227637 268034832223895762) (.w4 111256173614271642 171631929075892234 213570463605655618 114352660502087786))) (.seq (.seq (.w4 108580404681704750 133070570279997230 140530760939543750 133216521862190174) (.w4 56930261865400350 75228351623667102 63404890699663014 107883413131299198)) (.seq (.w4 138982652892747470 105064012048698306 252694175383198007 105625639040391718) (.w4 167832755671601762 212147954451394 104786969392126374 140390040667099130)))) (.seq (.seq (.seq (.w4 140672718131105690 266769646576275146 136308640677563386 113928055660810022) (.w4 227122052022209450 192602742512753181 136871371499969958 267087860718702390)) (.seq (.w4 70583301433791137 31179927217047658 143485067222779494 133216521862190174) (.w4 266769646559890346 86766403307376418 137154951007509906 231305294204309490))) (.seq (.seq (.w4 113507303605574175 81565863638407478 266348348908046146 143626792503544826) (.w4 113934176076894062 74806773832190890 113084884802670654 138844711397818470)) (.seq (.w4 104786969390288686 278171938724974574 93522356769984202 107883413130905178) (.seq (.w4 138982652892747470 257201223005870510 39481691035733082 76775102547166070) (.w4 57216847893830174 56930966250130058 205409656595488146 136589892251749290)))))) (.seq (.seq (.seq (.seq (.w4 143625804711137134 278171938724974394 11759415469641418 182049943506588322) (.w4 40470169065687690 259172244609240058 3452254044097442 133212325718985642)) (.seq (.w4 199639542974357218 31175567873608602 206112952999938082 40047222347205646) (.w4 143486046361161510 140672718104232854 91833554155146954 111959938464387471))) (.seq (.seq (.w4 104499425683247166 82544772521330702 108158501489936342 95071096360342522) (.w4 167835457177198114 136589896518406542 105060640413388594 105909025304941662)) (.seq (.w4 91834408996374662 493631330654802 36239913998943242 140389701400598718) (.seq (.w4 243551305871761122 72553364446317678 271132513026508834 196683807603498526) (.w4 136589896520501698 91831316507987762 76772594180622634 174306795084024770))))) (.seq (.seq (.seq (.w4 196685761762368242 271412540575385918 492591948562738 266211760338699270) (.w4 76775102533540434 259172141532384194 140389830213831586 133216521862190174)) (.seq (.w4 216387428558670762 182083289634770182 241863977474792221 32303542226328306) (.w4 234793598904238178 111676049579383502 140672718228102690 196716183010610890))) (.seq (.seq (.w4 242702651444632349 3454070785379542 40043880754648158 36105965953319246) (.w4 244250952809119750 132927410527476862 3451287572778902 45676664958976334)) (.seq (.w4 203971633750547230 58196839129093278 95071096162421118 202558267421300450) (.seq (.w4 95915963530544706 100000584786708194 81277636901799538 136447685935040310) (.w4 109426672236433202 100030336154241483 0 0))))))))
def a14 : List (Nat × Nat) := [(746,9334957814437500166174),(1123,249952772282776005713429728369710108403039727249891359),(652,76473450326587467100692545),(1293,2074206168572433253735045607271141481568649227),(1928,280415601797650643548362747185983759032331),(1397,280421584540739683247190153751530924679199),(1715,510060615551634704570624761867),(1822,4178448754480806360360931234529292),(427,344405803145073936379652918365937298653200),(626,1186342978352683280007984656962733491765396175449959875158265725042719),(710,145656971838382386479121574350171456765963)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 88180160392530713 102811731092243634 117307958596009990 259314017275153686) (.w4 45669806984469694 137153065540194158 108725712003469206 60167623578291146)) (.seq (.w4 115615926379678734 105485549991691378 241438359118090022 133212325718985642) (.w4 256746366556380898 196687875072919086 133070823558028410 91834529017302938))) (.seq (.seq (.w4 105067903084594290 278171711051863134 2610993480568814 108581804898061562) (.w4 56931211187130786 256783688716977710 107316494673841146 3452447311597554)) (.seq (.w4 91835276469408862 105060893946086514 104786969445992570 120262707239224879) (.w4 80297129333329026 144048167311183186 25969667959230466 116041329785508582)))) (.seq (.seq (.seq (.w4 184017351964167234 84372543109795118 108023935868144354 105205299084592042) (.w4 168114196172439834 87611287871359710 57071660774132106 206112953035983510)) (.seq (.w4 256638123709894406 34410644496384174 351850179920826 36381746727550990) (.w4 266211760544226034 196682970048174674 136446049412251982 107316576278613806))) (.seq (.seq (.w4 143625804711136962 32303537941057338 183454522267470774 91839700278775710) (.w4 90708423197234647 70587669535329274 143626766711983366 183451421327953722)) (.seq (.w4 106194924091019166 95357643615311526 60027745074876398 253258860549048022) (.seq (.w4 259172326269719202 182083289616026530 30189099659757129 252412687541012046) (.w4 267195337979923426 86907145039578946 136870499555679634 143625877608009526)))))) (.seq (.seq (.seq (.seq (.w4 183451421399781178 108728198881415070 204002230025915270 191898788836870706) (.w4 107314119599396838 95357643615307478 136449373777239238 57352358406196150)) (.seq (.w4 138984272123993118 111676590966868711 98171633238871254 32303537976973286) (.w4 133212325718982754 185709341538852578 105487126330285334 58478305515735978))) (.seq (.seq (.w4 196685761960937054 91834408996376430 258890137241095974 183451421518666866) (.w4 222403412911001502 2604126959507758 140530666476605122 169806283596071830)) (.seq (.w4 43699000872337954 256318738029282514 222437054410723042 115619340654936610) (.w4 7673188892744894 106188782333264646 95357643615311526 57352405607450282)))) (.seq (.seq (.seq (.w4 133071536647248926 140390023451188422 105060640382193562 278171711051863134) (.w4 95390835105925682 236656179081052217 221594364529154642 61574483012032046)) (.seq (.w4 188944572853717522 116889667515779030 132930799161118502 105487126375501830) (.w4 7675314960531554 236689336359130206 222436719232751805 15833034223190038))) (.seq (.seq (.w4 236650166278756274 132930721747763418 140388842478964422 105060640314036122) (.w4 278171711051863134 236688181065091634 114774821462545329 111926481684467710)) (.seq (.w4 206115718974607726 59886707005920178 57070797508119066 163609505680656374) (.seq (.w4 136730634006889026 144330475586522922 103798297990205422 73962568874889771) (.w4 184019594119413930 266911999077848802 79027052510780918 78041396250216194))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70722488478533234 190771402833071034 80856017155590410 136448411710983274) (.w4 137012121896816418 137153065657764838 6127202588625846 207907683513073966)) (.seq (.w4 119979058884314662 99855140010527810 58478473056819202 260014259988794650) (.w4 70585264392440342 209913225933818814 222295724150555110 141376981110033442))) (.seq (.seq (.w4 6826960211349430 39337714987109294 2041236925777150 35958443307499522) (.w4 222860495051621382 107316576280452494 259171355547864770 144049004911070114)) (.seq (.w4 91834430259924006 95355650733837190 30470248239536710 136445486951759878) (.w4 2606849730875286 133216521862190174 206955337872348791 197531118761478102)))) (.seq (.seq (.seq (.w4 73020894938714 107875523405356434 233553868378019446 138982433724105162) (.w4 143625804711136966 144049198178570234 3451287673573270 133212325718985642)) (.seq (.w4 196685761821744866 107880040615348886 230464438389378778 493682903423470) (.w4 166563141748719622 140389705649815622 140674375961609110 147246931151753114))) (.seq (.seq (.w4 10910559174859998 136451169084837090 140672718198611142 91834417469005538) (.w4 236652996693004962 28222880901532211 70586166407793634 65375580740324282)) (.seq (.w4 86905727677696270 7812255849185290 91838446231423994 167832622490917446) (.seq (.w4 133071536647247318 143908464955038918 140530778155454266 133216521862190174) (.w4 222547156850248630 48062786477168154 235101985136772434 40463353113287082)))))) (.seq (.seq (.seq (.seq (.w4 107319569950510074 140530666476605122 2463964758868886 64530073545382267) (.w4 70725739797088638 8940032413862998 16118009570329318 492858236534826)) (.seq (.w4 222864824378654722 256638110735995554 229613218725958938 6832771171681582) (.w4 112661418140172610 107316494673841542 144329492152913602 109427793228926962))) (.seq (.seq (.w4 3451287572778902 133212325718985642 222829636934639330 493691509480334) (.w4 112379943212882326 136446440227151062 32303537931357890 237780051933724770)) (.seq (.w4 26142849733824414 7818856976423661 28218663352473778 140530443138177406) (.w4 183454522267468694 196689129103495070 231168688485079423 9362335070355778)))) (.seq (.seq (.seq (.w4 241330933155038662 105623835301973041 107033434919869890 235105382455252918) (.w4 241297853348910810 85500319891654410 34271478996993626 56930966263365938)) (.seq (.w4 43425656516182026 237079087430829182 136871367228722982 143626667881992046) (.w4 140530666486304570 105060640382190486 278171711051863134 84414315982296534))) (.seq (.seq (.w4 111960075825124705 34128847583780014 112379943204623642 107316516149071722) (.w4 183452301897043862 230706447982595998 211121482436382 230774371724362706)) (.seq (.w4 37654405760091173 156996324386373854 10630763602840546 238480732762603526) (.seq (.w4 82542612092879942 57212278010879382 40462266520897958 137012121896684538) (.w4 143486054957649774 3451287572778902 133212325718985642 266528625995226850))))))))
def a15 : List (Nat × Nat) := [(1842,1230589175174171336643111763996),(1839,28581201077518795625410489913935249419),(136,265658432479822980248271557526184666296520932545642502),(77,2799286994415589612162429103611915),(1397,9335137979319087374401),(1630,280413608199085503659953692160789538119691),(1631,76776124503343395395706945),(1714,32428807207924820992118266557927786325033785466891),(599,76471974415915434822443073),(1639,30602621500696066559373185364438156707595550834699),(267,47317654405663153927160212165431299010532898603019),(1893,626458414415179242616149090369)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 166254291962235229 82581305551161682 8940363126344761 205128151382165466) (.w4 136450069718961366 81420822592950126 110237713416521302 117169501716678618)) (.seq (.w4 83668748385324246 269728471036528978 65234499626404278 57070930632182158) (.w4 87893265244423774 256639931924159518 44543460288299466 136445070132969666))) (.seq (.seq (.w4 144329492152912874 105483733350944762 140672718198866018 266207950747406026) (.w4 229617397826785266 36380655804284986 36239913997631794 140389701479241918)) (.seq (.w4 72978200003452642 104500989039937642 87891753362068630 256638218228798274) (.w4 34693176049998770 34411516472921210 492591964685242 266211760338699270)))) (.seq (.seq (.seq (.w4 136592739766574486 132929832793607986 137153065513983174 32303537909338094) (.w4 140672718198866018 229654399099670218 190066285139397965 492591978709298)) (.seq (.w4 11758381392266246 167835272497398898 56933607662622874 136871444570641702) (.w4 132929832793607990 105483733348061166 140672718198866018 57638003957370570))) (.seq (.seq (.w4 229615752822463686 61574483145036611 136452723819873886 143486261116735342) (.w4 75795587936851243 183454513915694026 240839602978754462 192602910021190958)) (.seq (.w4 105205299084593414 84377362143184466 190634049763089102 137012121823283518) (.seq (.w4 143485067222780906 183454522267470774 196689129103495070 42155835305990526) (.w4 244116524388912874 107313556800079430 39198682635737883 228348312170862746)))))) (.seq (.seq (.seq (.seq (.w4 116041248246667590 88319343272989106 46661927166871510 138841086380279050) (.w4 259172141502893934 105486086993021858 140672718198866018 105348012509826762)) (.seq (.w4 170330086906468734 221599359566939986 56930961968663326 90848816996353622) (.w4 61574483039160898 70582545555591602 138840837475732334 253296673514393454))) (.seq (.seq (.w4 57070874811635637 119840533359561402 108583114871477950 40047183692371226) (.w4 212147997971106 83246303834085870 107316511853973286 140390023451188422)) (.seq (.w4 105060640382190486 278171711051863134 244076530940974550 257060739817473326) (.w4 133212325718982754 116885832062376431 61293948723595778 140530666486829050)))) (.seq (.seq (.seq (.w4 104786969328550806 196687767631104462 238628024445770110 133068354073199918) (.w4 140672718104236014 83249430679330530 116884796947994303 33567091452482710)) (.seq (.w4 36381746694389770 86769925153953982 117873897875638306 109426595040791530) (.w4 88315988756074390 196683180667245218 46661759739173246 143485930302148290))) (.seq (.seq (.w4 278171938724970594 222829911727214282 493691509480334 237776847768983958) (.w4 34693214880209534 140390023477530306 105060640314036122 278171711051863134)) (.seq (.w4 260015259811547454 134482244409953326 36382317924784318 33854540692784074) (.seq (.w4 143908142858705302 32303537941581806 88316839300366434 140530675164058274) (.w4 90114211115631938 155024080839838226 107875523242827166 143908464984395558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51339120760262458 117451951723056441 121533205810185606 59745355258856958) (.w4 57072399551630574 194431788741887590 199639784473697502 492591948563990)) (.seq (.w4 266211760338699270 230461728262784434 121815552545064258 167831608872082046) (.w4 138841696310860270 132930799159283502 143908464955038918 140390040667098938))) (.seq (.seq (.w4 140672718131105690 105063754394308298 165545012438701526 255938525106604986) (.w4 144049211059536674 183454522271531106 353138777591710 133071583971968210)) (.seq (.w4 107883425987889682 143631095947008594 255970492518960930 105623843797668513) (.w4 117874164210146218 157281953748555482 136871380115592338 183451421396111342)))) (.seq (.seq (.seq (.w4 40468030243016606 352889555454890 133071583971968210 136312398635665938) (.w4 59886547996839718 266348348908046946 278170186428255226 34309004200578874)) (.seq (.w4 244257747261135537 253262232054864590 237073533969566762 3454070895348030) (.w4 140530675113462698 133070570276593378 278207208923143366 40462386584558721))) (.seq (.seq (.w4 107031166008524898 355157298190262 136730633948437018 105484575100964658) (.w4 258328360826607063 34135882525248638 196687428215837978 143485930393635818)) (.seq (.w4 266769646548750066 86907145090699042 143626792412716434 32018837441154926) (.seq (.w4 183451554445067390 234786357676150686 34132433692329278 104786969282414134) (.w4 167830513832234990 133212325718985642 47218043889681355 234856742501155610)))))) (.seq (.seq (.seq (.seq (.w4 71287057625061933 48631779555871690 34410318092632078 235103007448963250) (.w4 133071351963782958 140529674340600850 3449303297623002 235141223987221598)) (.seq (.w4 109285926195104869 235805969022913798 53410896928249318 351858862915890) (.w4 222436925383579094 136868249174082862 144330355323768630 71428383735615490))) (.seq (.seq (.w4 136449154884765266 266348348908046606 138982652892744698 32018837441153974) (.w4 183451554445067390 143489035655253918 110978748942681035 66360915026057850)) (.seq (.w4 159391779110460854 167830496491667782 183451421305146282 140668178350408830) (.seq (.w4 133070570276589466 278172024551054534 266769646576275186 86766403307376418) (.w4 143626792412716434 271947290868649838 167832833003947870 11751930518113398))))) (.seq (.seq (.seq (.w4 90709690062537026 136449154884765266 137156810708682326 235140377877090290) (.w4 26537449917058377 66500479843374434 215403590075614822 143486050656389078)) (.seq (.w4 81560022402402834 138986398057432666 56930493980543926 136449154770083230) (.w4 276380417552748346 208086894224411977 220192341232258062 136871380113365986))) (.seq (.seq (.w4 75227505490202302 55944549731337894 213572211701488175 170930853006482850) (.w4 27937235511085018 263820520231341026 235810783745220022 107316516149071662)) (.seq (.w4 75226955756277438 57211616585910542 87188628604258726 266348361819293450) (.seq (.w4 71432300584963950 136308640734709330 121246744357703462 259175259682840290) (.w4 100843621334748066 100597336238656298 0 0))))))))
def a16 : List (Nat × Nat) := [(586,8965456470707487241368307539230764),(1354,5172640914600548039139781569028236),(1734,34229913076126249584968370312913870862),(1799,5172640919134905491081403657592977),(1976,1139521217582702657),(746,279803768687284845005949362187),(1397,410094712760548676776840729002545260050411292226437134),(1668,62263849030140766978433055),(242,4077167932942304856544410069106719),(1694,5172512150094865204304857721741343),(1670,5172554251542841111174381723459615),(450,42373564428638953202157928710203252767),(714,99973011922479358801975235499800852129214449783721095603041313503256760811578)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136730633986181929 81559670295564082 86907145019393858 138982652892749202) (.w4 71293329574874 27942015919260490 132789885607681334 143908486429871078)) (.seq (.w4 87047886881230830 143626792412716434 198060861101379438 100560588525994758) (.w4 63403305959759158 262969395055893018 107315554171030902 278172024551054534))) (.seq (.seq (.w4 56930493861006354 136308640586735006 169490399375462182 105205990735676162) (.w4 70160358841717210 259171355580239942 201187531821747242 58760484880158791)) (.seq (.w4 149680548817081042 222439618495975494 49047407819296686 37507792669836154) (.w4 492600567202686 52989298650841090 25829957166892462 133071351964045102)))) (.seq (.seq (.seq (.w4 134618725571697862 55944549756769878 69599546723501122 221732005342940278) (.w4 143489778567548138 136312398635665098 86907145033682726 138982652892749202)) (.seq (.w4 31461582614987687 30329858601058310 211318152886813510 69596820547505226) (.w4 107175649784171450 262972105225739462 107883425987889134 137152846500007922))) (.seq (.seq (.w4 143490358494037558 198941019014862711 71427545982763354 136449154884765266) (.w4 266348357498243282 198971865576312634 109283469539743805 112243234516700394)) (.seq (.w4 169524753757705750 137012121802179494 45812541450161058 53695004755559990) (.seq (.w4 266769646558321970 69176175768047394 266348348908046426 138982652892744698) (.w4 238485813807488738 247488480694996670 180921376347591378 214697012188089578)))))) (.seq (.seq (.seq (.seq (.w4 167831595987964618 53695004755559334 201185637667898434 137012121882533170) (.w4 143485067222781630 266769646558322402 81559670289010466 266348348908046254)) (.seq (.w4 138982652892744698 237219823809436282 107314179561817390 53727595019964102) (.w4 237220361947257637 204674732714167274 240066288667788710 159247996590558469))) (.seq (.seq (.w4 48912296645166398 222436925343335918 237216225759140518 61153756676558702) (.w4 108021187043200922 104786969328161202 143630748030142994 45814238032367394)) (.seq (.w4 89162410918086134 107320823974269602 32021843918394462 115588126016604078) (.w4 106187051434840318 61154546876619558 136308640734709330 183452293303963430)))) (.seq (.seq (.seq (.w4 169240894998253470 109708070017501130 107880406655898358 115588125991182050) (.w4 20196458934636798 152173413474175946 215683793756553986 61158927822688702)) (.seq (.w4 136308640734709330 169238940851441446 167831596005394918 152250240631643334) (.w4 277325014031075385 142075935697341714 152211156387957774 109708087183737766))) (.seq (.seq (.w4 70160358965973706 107316511853974178 109572623785073862 56931082203107058) (.w4 75228351623667102 107883413130905178 140530623536762682 140672718130840538)) (.seq (.w4 240560717867321262 45951419163156158 159811009917979626 111647476322077942) (.seq (.w4 159250951339972594 48205778876040414 45816136464536354 153338452201249574) (.w4 33426448462584834 43699000872338926 18656167762396370 259172145821716158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108723053645597602 266769646558316234 57212084803538722 137151974742755750) (.w4 34696079533871090 56507267695182734 140672718258641590 56545664730336970)) (.seq (.w4 71287031814884537 56509342146298450 136589905167194806 143486273964809414) (.w4 266769646558318594 57212084803538722 137151974742755750 140672718230458354))) (.seq (.seq (.w4 112771078440683438 136729710509492202 112840681617297194 113084726043415201) (.w4 187398539296184998 237216225638420138 38352604212038790 169240315155908150)) (.seq (.w4 140668178350412894 57074113369147310 86766892873091642 107883426182923858) (.w4 136589892251750130 107316400186920754 137153065513983174 238518176511496174)))) (.seq (.seq (.seq (.w4 276620643657254257 140386703564675262 132930043223541302 32976199738265582) (.w4 175151238185156678 33569238951858866 167829470109043158 46662927771828322)) (.seq (.w4 222863411330483466 140668178541387150 107316400186920854 143625804711136962) (.w4 144049198178570234 180747465802981090 26533905469900758 167830633862989274))) (.seq (.seq (.w4 135747679207232530 49048644676947734 492591949611962 228769897604386462) (.w4 132929832788236478 238482991977929926 278171345900733718 167935105816399854)) (.seq (.w4 221453626942756046 11759244682793682 259172137235451690 55944549734353826) (.seq (.w4 9471355420742750 6826036651951478 26670099981598790 167834971853751378) (.w4 140954193108211862 259172150118776922 165861361364306850 45813370421840442)))))) (.seq (.seq (.seq (.seq (.w4 63406617482300790 263782128528462706 219063022399591442 48629322724874390) (.w4 160236509096771586 104786969386747658 165861361484368938 45813370421840442)) (.seq (.w4 90710656444728886 246468462572412642 160268240330654018 119698086490870481) (.w4 180784478729083822 31600086720385482 183452241681908014 230042440545927174))) (.seq (.seq (.w4 132789095299881222 104786969386749634 90710656444728886 167833545953713890) (.w4 238488115835372514 208080383004154799 116323187020077430 66500479788717410)) (.seq (.w4 57074650093918186 86908047038023258 266353820862058930 136871371564713942) (.seq (.w4 132930623067590454 137153065513983174 90710656444728598 167833545953713890) (.w4 238488115835372514 110662460059881218 246648236036130778 218117795023774))))) (.seq (.seq (.seq (.w4 214836053008384002 259172141502893862 278171345873472418 235141537493352770) (.w4 23013832856243489 104923493563308898 211366315885410 57075805572238166)) (.seq (.w4 105201481004029794 100559639203486234 27658569489386806 26670099887883034) (.w4 249319886103584118 134056540057440930 175151504424634122 58056595590417066))) (.seq (.seq (.w4 138982451028756170 132930610153197258 278172024581197810 167936944158613174) (.w4 104644501038893162 70383990538746 214841374472732942 259172141527013866)) (.seq (.w4 169518650493701026 254107961579245246 9503871422634098 213571601844079534) (.seq (.w4 119704705099696878 26670099887883034 112246198126707794 137012121896947494) (.w4 109568191404904138 263849313586318354 108582625214011317 8099392460570))))))))
def a17 : List (Nat × Nat) := [(714,42374254072667833431415217677453738080),(1413,29232876388390495133403147627728169501532117925917),(381,21270183513559554123813944529063878667),(1685,21270183513561367770806792353885847564),(1705,174245343343134345207009663479951237972010),(1709,510065451919004963538400026635),(1737,66466511454167079252727059928072945692),(801,1049833907850788307127694139422),(1694,77076437325699108903166017),(1965,4077167946543532033487827406028830),(1244,79758852259245047239378684178696896543),(1284,145080507206663419007836305),(22,43847892763060653783009852976830767566782424686640),(1751,3164365415219336911738344346722316),(1138,280419756527632826774068007841173543837708),(450,89731490088563944301596504416064118832),(1874,181849849253886732558817534592233202318677291840719914121336061983),(1885,97258251104089142025074990359967636032039638700381478402742782185249330954271)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 251154588759693425 132789997246287654 74944531569118250 61826607255061782) (.w4 70582644472482174 143486261116736530 167829813727364831 136448184098555614)) (.seq (.w4 121253397231901894 138982506942504674 276621352350845190 251119405347838586) (.w4 176668397711852514 249883063544253166 26533197833115418 225395213130700571))) (.seq (.seq (.w4 30329858601058310 133215796052563738 105343408147861186 165128022548349682) (.w4 169518882607010934 189790909061726210 119704881278422214 65655930430229794)) (.seq (.w4 11473483544463194 116320343963926822 70581738301752934 263820962698433186) (.w4 136448695117481526 133212214006452002 104786969386749630 144049198184599558)))) (.seq (.seq (.seq (.w4 59609604398194402 221593655828875006 138982506795173458 88032490850393875) (.w4 11335464623475610 132929832791247802 143908486429875398 272156240114683886)) (.seq (.w4 106898164757892413 139687349761933506 108018584352392278 136451087402339670) (.w4 81279174565367602 34696028071201614 32162581406749790 167837639144703242))) (.seq (.seq (.w4 2043337261256558 30611513966789562 36239914025550090 222858910174871714) (.w4 117734186955116438 5739431588339426 104497660323368061 121950376090599586)) (.seq (.w4 39337835297178978 61573675546510706 57350541537515874 36381746697147042) (.seq (.w4 45389264034138654 175154605509772178 140530674974923346 59609089005129622) (.w4 138841696292374098 132930610177314670 143485067222781638 276622851483701250)))))) (.seq (.seq (.seq (.seq (.w4 180782424526264954 175151504618232802 75226964278057114 57070797485312266) (.w4 63404422561728494 259172326215851702 238488163154594722 107034053338635959)) (.seq (.w4 9077570351077762 131660128875386842 132790993648946882 83954907983741250) (.w4 143486054957649226 233416334931858291 135178703369213794 57635263658396790))) (.seq (.seq (.w4 165864848843410330 57212024632838234 167972376409736790 136589432808084178) (.w4 132789095299878706 278172024551054534 20199070353918994 63445864653980234)) (.seq (.w4 188381592838280397 163750363446186602 57070797500516926 83952087271540726) (.seq (.w4 120123039158832374 136445070341773074 107316511853842222 144189742399426566) (.w4 140672718133333010 120090604563402442 188415875315864186 136168268244388969))))) (.seq (.seq (.seq (.w4 106890167606774894 187394184193050214 188381305146511142 111536441757042707) (.w4 163715102851663890 163787437652904274 111960213240878285 136871375759020590)) (.seq (.w4 187395527414482978 72697005386435482 136447230576890474 107316511853842282) (.w4 353473662880786 35958430597186566 207799543785128922 45389264003601058))) (.seq (.seq (.w4 222858923060170734 133212325718982754 140393768785871762 137152923904577522) (.w4 20196467400838850 104786969521884106 71289054841181403 136589905076226582)) (.seq (.w4 72517210433720326 165862658446394982 57071287144486106 497703151274002) (.seq (.w4 46655587642055450 222863411330483466 140389937675050382 138982446733788938) (.w4 259172141502893770 143486054957648802 106193712887439074 276620162594570814))))))) (.seq (.seq (.seq (.seq (.seq (.w4 272403746039562835 257479250084168634 32159939924001802 237074483332977758) (.w4 45814336820544474 114211944386464906 276620162594701906 138982451029020522)) (.seq (.w4 278172024577265354 257482650776476282 187357420378721406 136589325297714790) (.w4 57637719261810482 112808954668715234 138838148609933906 104786969390288682))) (.seq (.seq (.w4 205832018081842442 276907362781301886 34411812737319510 36381746694389770) (.w4 237079100386116910 132930623068901278 278172024551054534 46800992702532626)) (.seq (.w4 30328930929809670 236372122938708446 106188769355956994 187394179868201682) (.w4 112243955958744678 138838174473065126 259172137235451690 238483017783774114)))) (.seq (.seq (.seq (.w4 143628454532811702 137157124241300942 107315150376472430 229156458844982290) (.w4 190352712240136926 135179339091873142 143486054957649606 133357212076154594)) (.seq (.w4 219026864241970902 48631010762490626 72076017735818 237079177637598498) (.w4 104783121095790358 278172024581197810 105490025445657642 133669507761118902))) (.seq (.seq (.w4 167973617642178573 237041262754598698 133633485872759698 104786969386484310) (.w4 165861365779337198 278170963696486974 55948608489030231 183453161000861770)) (.seq (.w4 140389937486562606 45954022010851018 53523336034058826 204704049314201614) (.seq (.w4 204739418211816710 74100402979407965 169520097951683606 260863181797655858) (.w4 55943961287395122 259031047536842018 132789997246287722 278172024551054534)))))) (.seq (.seq (.seq (.seq (.w4 172478175172041338 137157124241300942 20622120158302062 2610134428385878) (.w4 183452125915447790 229898387520028674 105909038279629062 137153065540452950)) (.seq (.w4 276626811443548142 89162711575069271 169523426715436678 2609860706244510) (.w4 45814104859935474 221770295120431034 25832074384578197 215685077951386322))) (.seq (.seq (.w4 55943682256212646 262967999310267670 225398103543057526 132789885579237970) (.w4 278172024551054534 61299618035210874 21041996185012138 204703675563546763)) (.seq (.w4 27099179949562950 119702407231767262 69601270177928234 112246172266202678) (.seq (.w4 133212274137828726 104786969386618558 278172024587489286 71566883544570490) (.w4 221029610608592470 114491705669885175 166143845622682478 136589905061679906))))) (.seq (.seq (.seq (.w4 144189961406586054 3596684157357074 116745180644839870 36380655817921314) (.w4 34693214868804702 138845493115162526 259172145821716170 108723053645597602)) (.seq (.w4 71566883544570490 221029610608592470 167834108565560567 89446016198575670) (.w4 46662601491285686 140389937486562194 143626663587286894 238488163154595642))) (.seq (.seq (.w4 21041996202974902 46697622689615618 17528571342820445 26530723823685322) (.w4 119700427322595487 183451808035575806 89162716006518694 149678409946436258)) (.seq (.w4 138982506863199582 137153065540193994 45390612494224402 55943780932589706) (.seq (.w4 104786969327633138 112244913684546922 260858358707326326 276620175513159594) (.w4 74071065176251002 46800388220979558 7962038569998 0))))))))
def a18 : List (Nat × Nat) := [(439,66134265361887709636270305143705141386),(1244,1342004079022731987787100831802),(1338,8681495285341465127809805292240924),(1163,1342004079022786037580303646778),(1965,77076437325723849391185985),(148,188585779029239481011820066371374286805245833146236939),(801,8681495303475352476083987742572588),(965,71118484933243955930505079079496417308),(149,1342004079022677917098614202396),(1570,631410174572127108381073219612),(1224,2599411786460651978087148293460251698217120297524866154524),(331,631410174572127093537666244636),(1853,2636083162305108867347278453870533629488628872900266958876)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75090195327163637 136871380005881430 276622731206921918 183456055744692823) (.w4 57075852786077606 75083499433165822 84655216369926146 135746481001268870)) (.seq (.w4 136730634009118002 132930610177314610 137153065513983174 21048696365587066) (.w4 143490358494037558 32721970877596979 44831691253159006 208785681030382590))) (.seq (.seq (.w4 132930623067456938 70163179557193270 202455444853297826 259172137124562290) (.w4 108724101492968354 143490358494037270 70165272405771635 65093550642924474)) (.seq (.w4 57493001383647386 202456733241640562 42574724511632418 131666901871427598) (.w4 137012121898913574 104786969362763630 38915622822415282 32725119038194422)))) (.seq (.seq (.seq (.w4 135217920915606902 34975355423232673 266205055944165178 138982395263127462) (.w4 104786969386618570 61294829126749110 71573038059685802 46796213635319382)) (.seq (.w4 278174923575987574 276623916504256494 115060427983064835 281126511133262162) (.w4 106473396874315958 220050796283234206 89440660363874822 132790061670666030))) (.seq (.seq (.w4 109568535013034982 84091463240715190 96759434932718922 71573038072138582) (.w4 135180150873458322 57071901336476870 121246774325220642 137157171627229782)) (.seq (.w4 108724088731275250 167834843085441631 59182963813454258 75086222683868930) (.seq (.w4 32727275039033330 259171359848334642 108723895333882786 21043469549771386) (.w4 143490358494037558 217094600317895987 85500216816770354 170087020756272734)))))) (.seq (.seq (.seq (.seq (.w4 89164996499016566 167832832904336622 52987739534461882 220754127119910270) (.w4 244812863312436010 26671182329878918 121246744282072146 133071351936519882)) (.seq (.w4 109572623821115398 21043469549771386 178105604544562743 205833440879774054) (.w4 167830702652327882 41172039876674474 492591977923538 89439784132608070))) (.seq (.seq (.w4 266211760475669770 140668178541380498 21043469344247702 136452273040198582) (.w4 133212274135994158 104786969386617834 278172024581197810 3597397183532074)) (.seq (.w4 92822221277957462 103374457759401558 143626770950722646 183452301900320570) (.w4 2043423156932510 107882085938954254 70160943053213378 23434494793129795)))) (.seq (.seq (.seq (.w4 96478917781160274 144749346550125558 114741725300984806 144330462701488106) (.w4 107033957746315266 114772029642576886 109285870304036998 235947758600131934)) (.seq (.w4 119844106791619846 61574843831748534 57352281078568262 91130309081630294) (.w4 137153065545697814 17806021730962474 36239914017423910 207662487130017718))) (.seq (.seq (.w4 281546734908015510 104786969521887866 2044758898709598 107882085938954254) (.w4 30649752190914242 81982398177550029 81701666128725598 186832630202960134)) (.seq (.w4 121529387564598650 103234605024740818 159387960954522670 207662487130014566) (.seq (.w4 281546734912996086 136871371497211850 259172145797861174 278172041767357346) (.w4 2466120859327098 89442739167368286 33566434298626106 353473694859278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132929850051593222 57071951966998422 120121789394392750 108439624308428162) (.w4 257198943425860758 33574483211125718 107882085938954254 104786969386617834)) (.seq (.w4 238488163148697586 140672718131105686 255231027061034698 39617974699891386) (.w4 278172024553407446 140672718103317426 255474901520158410 255547399523863014))) (.seq (.seq (.w4 278168820450266385 140672718173044838 221876203439754954 84658866162601346) (.w4 3589980633635178 255514031929625502 266207611419691098 107316576413359506)) (.seq (.w4 143625804711136962 140392922715590458 140672718103317426 12179880047382218) (.w4 42433763668067430 255508920846586530 222438892478465226 107315549916174930)))) (.seq (.seq (.seq (.w4 238482871862628038 133212325718986650 108441424015171395 7535689935031398) (.w4 112385170240243846 32303632396651646 34555118708790366 140393768600667238)) (.seq (.w4 56931211052125890 75228351623667102 137156810708813402 185111070878666738) (.w4 115759919313913210 64674770906452562 115623700139673942 193201568417909818))) (.seq (.seq (.w4 215683785294417229 143908486512185370 266769646554121930 98870574630244130) (.w4 137156810708813402 116427130702073842 12457310050779350 56090175029843390)) (.seq (.w4 183452301889833962 39618657510559646 132930842229408830 136312398635665098) (.seq (.w4 86907145033682726 138982652892749202 37226360652366534 33431241641230354) (.w4 238488266140614666 43737372350947042 106892628658425129 120122656906744402)))))) (.seq (.seq (.seq (.seq (.w4 15558452630063242 116741856302661706 79872950715093194 17668642945437058) (.w4 43417525896807350 259171359847944042 278172037472783266 140672718131108474)) (.seq (.w4 38211282765156042 61154495417752974 266769646580206138 98870574630244130) (.w4 137156810708813402 256459909413408754 116741856156778570 121669996212194578))) (.seq (.seq (.w4 143486261116738758 17701804478239838 37899657931987105 240738674514657294) (.w4 240767824324398058 144329822759095561 7533008808939514 199502736455436510)) (.seq (.w4 138838071323329958 140672718234655942 140393768601980618 266769646548750018) (.seq (.w4 57212084803538722 143626792560298406 7532862626303854 50882690380794978) (.w4 222436139468784910 57218076225897398 266353820724036670 132929832793608042))))) (.seq (.seq (.seq (.w4 143625804711136966 238488163154595642 140672718231900054 38250534471274186) (.w4 111964791669851609 175008937281262918 33006344878229638 56085278567503398)) (.seq (.w4 107174872399940730 137153065513983174 183452301988273890 34559645597372318) (.w4 493605779739298 36239914038658058 132927723935701182 75790991386578838))) (.seq (.seq (.w4 126034271378279930 125612080387264010 125189876511739418 124626935147859490) (.w4 124345468760690218 124064345971035698 123641794203160118 266631090961845822)) (.seq (.w4 123219598917570118 122938136825499218 210195186338172386 129835716863528550) (.seq (.w4 28641601618120866 124767749856363314 252976917515537938 230323675200034022) (.w4 44684940703764414 141835340027332062 0 0))))))))
def a19 : List (Nat × Nat) := [(1438,871559057324624753466263920717),(1694,9408744790734754390081),(815,128153553308034622411980840),(1815,631417430156596524062568841361),(1626,5111761483328902315820232611569676),(2000,631410174572334259120525287453),(1417,4612122911027119890443),(1710,2609483948682194460651873448474167371433893899),(1298,66465476984428530896178958518534389804),(271,5172569111962649302758780884852801),(1890,5172569106823312598830957189505089),(1007,1447498967016900406584776657125412052708972029120390139139982001703788427353457249249623797966361306247452166637612846811107976393055382144607437356824523583362625304520683974955909049344164151300)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136589905138880445 104786969386487606 278171831300329478 122374985027751522) (.w4 130116053673512738 130678750231596662 131100966999232410 144611783054397074)) (.seq (.w4 133071274656602298 1200660375080802 53411249085940094 49470333111305398) (.w4 22166341280530434 633978008698886 125473559037150222 237073688587210410))) (.seq (.seq (.w4 493605591124970 132929850051593226 32304375362031510 136871272743113822) (.w4 215681942570831343 138982451029024318 118715015739512819 107031699606279154)) (.seq (.w4 117309642247834906 7532958272391474 75507859473896742 76774183294535726) (.w4 135747889667706906 259171913871459754 278172037472783266 89441893149903914)))) (.seq (.seq (.seq (.w4 36239914038657574 131804688768894522 45529584775663042 33566945487166034) (.w4 107882085938954254 167830633962999490 133212325718983574 123955709200369458)) (.seq (.w4 116601389241271457 115902611002690618 47645624951832962 193308517438392458) (.w4 61293282955301742 84096496981968470 109568320264278002 69597417599732662))) (.seq (.seq (.w4 193341678773935302 116038847322981849 132086155173762422 38638528700418970) (.w4 104782335045338382 183452301988273890 167830509402263454 493605576972882)) (.seq (.w4 353138703270922 38213520388457478 123962662635376322 58760484975087677) (.seq (.w4 136448235531734290 44654868500782278 98445918408740806 193308397123867750) (.w4 116742238366926098 104782335122411302 183452301868211938 281548564656885662)))))) (.seq (.seq (.seq (.seq (.w4 44966170844797522 52002757531729934 107882085938823178 266066199698935490) (.w4 115300775514670142 47646299173619690 71987455184142438 120121329707976802)) (.seq (.w4 52009084119746694 19359524399943042 237079100249145358 136589905045163002) (.w4 144329492152913602 238488163155251194 133212325718986646 188942992309650495))) (.seq (.seq (.w4 121670992605810714 70160943056490502 221593956572367515 61152317791602270) (.w4 233808273369141098 45530134442476918 170788234432420030 27091968845351982)) (.seq (.w4 175012643883784954 272821379972930954 132929832793608042 140672718231768774) (.seq (.w4 89160503948676810 38213142247836610 259176574031306562 49194887448726434) (.w4 108439791737310310 158829490688954782 103374028202122734 138845858161302622))))) (.seq (.seq (.seq (.w4 133071351936520046 133212325718986646 38213142289124358 259176574031306562) (.w4 190772127644617634 103380298832218862 136870637194906734 282286358410759990)) (.seq (.w4 215688320675286349 259171359807840086 238484065756580770 95526736387841858) (.w4 117305188320353457 237078146844396770 170787714621048406 107317796018132054))) (.seq (.seq (.w4 278172041761066994 108301562606982238 89160396717623242 52960806950470718) (.w4 117447042724070926 170790463335369774 109285664101834126 64674723572418134)) (.seq (.w4 119838780978825558 136875533332974830 132929832793607990 238488163148697586) (.seq (.w4 259170225948397462 172758181174512546 141378251559109694 187675057989812226) (.w4 170785184820562990 132929832793611662 2607927892185074 46095592753927262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117447553796183255 237075093251492222 15838694879335358 278171358841995338) (.w4 133212325718989434 104786969328159750 272822535347702246 44685546378400703)) (.seq (.w4 87469721356670214 16537765287362574 237079100295416250 88033049218583566) (.w4 90851325201155890 103377275255985402 107316572110263230 278172041766964930))) (.seq (.seq (.w4 183452301896915578 70160943046528926 38212949047844038 258467804601485978) (.w4 2604126787934802 282252436682247162 272823055107824734 107320926988602010)) (.seq (.w4 238488163118554310 281584595144479838 142075325790227545 138841696409686234) (.w4 237072803970089878 44969692847084638 352606111465486 140389701438604294)))) (.seq (.seq (.seq (.w4 112519697287909319 492643618589870 136452230040454154 140672718231768770) (.w4 3454671035535050 114211905735429394 140672718131105574 43142827488939722)) (.seq (.w4 9084875885839630 140530443016672326 111534564947039303 51159247565818970) (.w4 183457112159620902 239503313025175454 216385698863977257 116747839192105058))) (.seq (.seq (.w4 239468549542186110 151224727098428346 94929181853028626 86908046960822842) (.w4 107883426182923858 136308494584451014 259171359848337250 143486054957648802)) (.seq (.w4 183452301988273890 138599833864048542 271414808406987425 112523184727332394) (.seq (.w4 259172248890444974 238488163154594722 281549410772391006 40463167328194402) (.w4 71513548855682 6826114130182402 32303314592923746 177928515371991110)))))) (.seq (.seq (.seq (.seq (.w4 15559387852671314 177966005034877490 113511555417445026 2464050761108618) (.w4 238482871862628134 140672718131105686 199640355889549002 15558104789982395)) (.seq (.w4 177965962107879986 2610414593446562 111537876171293426 199644023633022074) (.w4 104786969386749794 133212325718989434 141512550766452546 107320154097648706))) (.seq (.seq (.w4 33143783764463510 167518889226076162 204568173604702214 59886707046948294) (.w4 81419284918110746 71426017002849874 138841696299976694 259170427838730094)) (.seq (.w4 111362969089936390 144330462701488106 100843625674412034 150943445255523134) (.seq (.w4 170787594514007642 143626848394878390 101298961998090042 111678596495121521) (.w4 100877660096238686 6829360927671537 492643580183594 107882519904322570))))) (.seq (.seq (.seq (.w4 107316498976934718 140392922715590338 133212325718983574 104786969334325058) (.w4 37510205421490018 133212325718985838 111676341728353467 221911900081820766)) (.seq (.w4 183455029105331321 258714118698373022 167836732790475570 278176238023023310) (.w4 143485934695814238 283235696625879859 11335661238060462 40469387433410630))) (.seq (.seq (.w4 136451766070349766 281546331408895850 133212325718982754 109705231041861795) (.w4 94933769001177762 40470169065687610 136308494584450042 278171831313697770)) (.seq (.w4 133212325718982754 242705231515322958 42437474689287282 36247799549203394) (.seq (.w4 100845645486559174 259172141507614882 140392922715589538 105207827844144962) (.w4 57069075302908182 12175504357137186 244428395005413446 0))))))))
def a20 : List (Nat × Nat) := [(1532,631410175457841071238358999185),(1890,121203115451109373197410461),(1333,343041516355251997346750827931721726910509),(2000,77076437325724396865298497),(1009,5111570836331353645100576560128059),(1297,296752146436505151302397596588414815387659),(266,3205006992451067760963149564715019),(1264,631422266118115881116811681937),(984,631410174904393709177138683969),(1418,1538921577828253910115161879897763383636754443),(1031,578522397796578880334338936419181820067856),(791,128153553262991478842785820),(719,190836675108256733500404727374246216997359456531382330),(1713,4746393359770289552878451470622731),(716,42374030924063465812760470901119000607),(798,631410174572320748321643175967),(1736,7040583424298072730733761856865902967129155921865518060251345242577674252)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136729933994072865 76780789007060786 2467134539111622 133212325718985818) (.w4 112382361314200518 261955109748021882 167837621840322074 244394984538049530)) (.seq (.w4 104786969362763630 140672718360088562 111260262473076426 203267577103846522) (.w4 142074990588659118 3589791775134998 189964490225161310 255230525372699297))) (.seq (.seq (.w4 72270548274482170 204282214726305494 136875434611381550 143908486461722422) (.w4 167832609758578822 174590590305869295 81277636912155306 5562586167580002)) (.seq (.w4 70720847846509478 44546625803586490 160511120657940538 237079100257666058) (.w4 33149474671758142 113089987154608386 26669829241510690 112382369923796058)))) (.seq (.seq (.seq (.w4 136871375818395490 132929832793607990 238488163118554310 140672718131105686) (.w4 203686559753506506 26530423175184878 272967774031380482 136450426012372110)) (.seq (.w4 259172326214143794 140672718234651554 278171131229310666 112422661127998630) (.w4 56934556852883329 57071282819237582 76780612883780902 167835543085057638))) (.seq (.seq (.w4 114211948682087546 138982451029020454 238488163118554310 281549410772391006) (.w4 212206922600290 56091725316823230 132927779680753674 87439773524889494)) (.seq (.w4 117277349505337142 116043520214899890 104499344132083022 87610918461310686) (.seq (.w4 91129265372727690 180779990376974870 138982433942478222 104786969386617834) (.w4 278172024581197810 138564649498647162 183454745804214946 203685034901966750)))))) (.seq (.seq (.seq (.seq (.w4 26530423266020298 116041213995717398 66500479888723278 81560391917045350) (.w4 57352268130226610 90708122389513818 86908055577493506 266776037630346834)) (.seq (.w4 107875523232728130 216529747648907734 138982429556018982 137153065513983174) (.w4 183458594152321006 138564649491959710 108584745858468986 15551572006214774))) (.seq (.seq (.w4 117730471738016306 177970884366505210 136448300003560314 138982451029020522) (.w4 143485067222780906 3452297122221974 133212325718985850 88597914896371074)) (.seq (.w4 100280456828133090 266207233469778006 92818703684012370 272965480638516498) (.w4 112381588246957398 132930799159283502 137153065513983174 140392922715590638)))) (.seq (.seq (.seq (.w4 138560122603377758 212208099167355 10066323167447858 7671415044512462) (.w4 132930043120780038 183455600560115694 112387476657868702 52706200176198771)) (.seq (.w4 222859369778709510 10102199143176786 52989878522417365 243970173378299934) (.w4 107875527526915486 112943593265758494 216530714003047498 136308421480219358))) (.seq (.seq (.w4 104786969390288682 183459805201764338 138564649491959710 216528101574282362) (.w4 238488163058257282 281549410772391006 61152751670953075 117451947403447534)) (.seq (.w4 107882644298472862 259172244611469094 32303439156939682 183451421556936066) (.seq (.w4 227752025879023518 117452669112485290 113927784975499482 278171706749685122) (.w4 140672718231900054 190913930203074250 32303417551559870 190949652643648606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 113086018608110781 159107044251866418 185708890565707366 61574483045062190) (.w4 270714325089060446 167831608796973946 281549573954798706 138841696364336222)) (.seq (.w4 259171359842963310 143486261116734370 232260633536306914 133490038264628750) (.w4 109289542582737526 87468428512657970 145031959664594154 131664312094887622))) (.seq (.seq (.w4 108580851473386490 57353153033868082 87612361510032634 16263669020820190) (.w4 90847790519878402 144046960455914582 262128745483669306 120544856620862470)) (.seq (.w4 281549397890112122 106187042878687631 112244003248740930 57072365272631694) (.w4 172897883547174906 188945668070378006 107316498907072998 278172041761066994)))) (.seq (.seq (.seq (.w4 108305496823892858 238483352755182790 58520202989473774 229757250522911477) (.w4 9077892269020638 26677349893079046 112238222131659074 121249402914672422)) (.seq (.w4 201189863997251298 17353492287262398 46099179110334466 108582522155500274) (.w4 185708890522063274 61574483045062190 70588111955756638 201185092326595490))) (.seq (.seq (.w4 138982506863199870 144330355299913418 103380174312771578 259171390027797202) (.w4 143489147312606114 229016863821074110 38352045761299434 213013960369177118)) (.seq (.w4 116322774721435942 104499344041118734 92400257984304386 188941828373546666) (.seq (.w4 138841696299064846 133071351936520046 121249737956596934 120544813530681326) (.w4 140249178614731474 150910078798860198 161501394183719950 107875501904174518)))))) (.seq (.seq (.seq (.seq (.w4 107316576361715902 9080722786160326 112238492917497858 27944880539635626) (.w4 259171390027797202 143489147312606114 139967489028198078 58482853961469838)) (.seq (.w4 167551631892254410 158825547768731698 221599359559997110 61434690419231378) (.w4 57211526406539682 71567201181042262 19774225008235794 112238492917500874))) (.seq (.seq (.w4 136448214064500650 143908138569371498 109572623821639482 108305496823892858) (.w4 238483352755182790 140112761863475182 58482853961469834 19351959903899338)) (.seq (.w4 190347468058204734 222859554521023498 183173133271503666 113788400459518710) (.seq (.w4 139967712235556750 262128745404372834 107316400158346106 143625804711136962) (.w4 278172041766965050 132793098347548002 57069839831829371 189789122351138266))))) (.seq (.seq (.seq (.w4 106187042719991278 36246803116916746 229901488351544330 143626667881992102) (.w4 167830633884487482 278176237929302906 57074859611754478 189789126646110782)) (.seq (.w4 36102406334513158 228775588624273374 137153065540193982 229900285980512238) (.w4 105206878764764874 134052958033477674 221175751379195546 2042022913048814))) (.seq (.seq (.w4 36099180795854854 133071347575489542 36138690330824654 116320343745435645) (.w4 134052829277655066 221176597444366046 104786969389892786 238483352791617542)) (.seq (.w4 167830633884487358 183459805186952058 142219529230421706 137154491398686414) (.seq (.w4 143490461566308338 2604247168358543 64672425860858610 259172248881664026) (.w4 121249737956592546 171155170 0 0))))))))
def a21 : List (Nat × Nat) := [(1538,37782510887134167484850187),(1824,9614493568654427867294928681017434),(71,5111484170552604473419208107458619),(2000,9408744790732472688705),(734,9408852898019887652929),(1633,42373219533591038363688460748069396487),(1625,347121414419177786275667965886357070798862),(256,139467760645315353395216832937677177596641330095462114290160459782),(1571,389133490846771325718947711570156913605044813013565446),(1305,741133153884451670900393111716829282222179759685301026772445709415062983181189131)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132793098256452961 190349194666904906 281548818069655354 162065008701968366) (.w4 167970216045904430 162628041384857362 45534184587592026 8233678006458614)) (.seq (.w4 132933307292911078 120544856620863174 57071235642628730 36103548905002274) (.w4 229898752585832806 121247057798565026 103376807079124706 216912756787584834))) (.seq (.seq (.w4 30329351812612662 218178072939638 225111955696844802 239612594271754374) (.w4 15551992983394566 190349194676470786 259172145821715786 143908464991865762)) (.seq (.w4 238483352759635770 167830633884487358 183459805186952058 228773084560431494) (.w4 36138729116601506 2463127248379633 51018947179939386 217984672138510)))) (.seq (.seq (.seq (.w4 42328086004957186 53135422025696729 95597561513184962 145034588160068134) (.w4 178776402143547398 108583578726892082 493949172913414 52707806494130178)) (.seq (.w4 104786969392121258 56087941633346914 25828483922986058 143490358643330422) (.w4 1900692681033203 29343777108595606 211040281203115490 225398387105136642))) (.seq (.seq (.w4 13863224591713778 133915811175923718 42299249594275482 25825825441516662) (.w4 142360266718643202 183458486732132310 133071360553589126 38634152320109610)) (.seq (.w4 278171345944908450 106050076457110690 161074981016079403 76920688977575938) (.seq (.w4 116324780452938290 259171355547864778 132793098197601186 121248501027898938) (.w4 171950405376352066 216813752346411869 189787928433590838 108584218640191514)))))) (.seq (.seq (.seq (.seq (.w4 57352281175165138 61152618472082058 266347434107799982 136448338693004702) (.w4 133212274135469930 104786969386748906 137153074140090374 56087941633346914)) (.seq (.w4 278171345944908450 109603698038082722 183459053457054805 35958709801256126) (.w4 30891880841674770 12174692566631266 107175662673658614 169061851741881914))) (.seq (.seq (.w4 68615364778330294 56933517475908334 118292365206161666 69599114015743246) (.w4 79027215972107118 57070922050635762 18792107742399798 109567401032483598)) (.seq (.w4 259172326214143794 143908464991865762 120550147892121402 103376807069162106) (.w4 109603698038082722 89444143563736989 81136899509916358 102108657798287234)))) (.seq (.seq (.seq (.w4 64670617752242090 119703042900300802 136870473773417230 143627011485011766) (.w4 93101548789108730 113788383308876658 156859083061432302 76607201805182)) (.seq (.w4 209350391948575074 150803730007787738 96059832115595402 138839913907686026) (.w4 133071536647769898 56087567846677702 19774426828049350 121253332819971306))) (.seq (.seq (.w4 167833507387481826 78082713880824698 142216522632332453 228769889083789262) (.w4 268460051190584278 56930416506902682 138841082077710506 38634152225738606)) (.seq (.w4 93102227372182902 109567250795662194 238488266196456098 132789018107780834) (.seq (.w4 53130027527604823 189787795240589118 73256059771096854 57070806075245278) (.w4 61293059578858826 105907303027120114 104786969392254826 238483352791617542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 167830633884487358 278176237929302906 183418514430300142 43142944357162334) (.w4 30469668376609306 118994235774665566 116322375271252530 133071360521603242)) (.seq (.w4 56087086954122214 278171345944908450 109567280860957858 143485921902005602) (.w4 23292996089519938 107315884907627058 143490358494038946 132793098347548002))) (.seq (.seq (.w4 78077358019252898 71851716981491917 22591745049562422 143485122837807766) (.w4 221317412223353499 221345698831204614 18795724024910701 57070797609567954)) (.seq (.w4 19920146432329718 78041280219513710 121107724833063258 104786969364859762) (.w4 238483352785326066 167830633884487358 113794748451064698 189752663514488642)))) (.seq (.seq (.seq (.w4 56931554611103726 222861105151546902 35959740415679430 9218307635478534) (.w4 12174061186646294 136308421547459318 56088074688990914 121248501027898442)) (.seq (.w4 8835656372526914 189786386475452413 9819680384160170 189786386475452413) (.w4 143485380585656746 107881523486296203 79453074627826146 57493001484699646))) (.seq (.seq (.w4 61293059578857046 137153065545830250 121248501027898938 183455695049400130) (.w4 243828597447560906 53833603300525522 18085310567743502 116320343769940454)) (.seq (.w4 133071351986589722 144329492152912870 132793098197602298 103376806981469754) (.seq (.w4 143490358643330422 57071158395834851 119703042900297518 137153065441624846) (.w4 84518085536616430 121108240220621494 30053842627003006 167937953387449318)))))) (.seq (.seq (.seq (.seq (.w4 151790576065647618 17526350845379854 211683928638666 96476473861406722) (.w4 144329492152913606 132793098197602298 121248501027898938 106050076453969730)) (.seq (.w4 215683852790366458 96476357892969126 161074435630367490 8798216892647562) (.w4 183455355611057826 133211376457813898 278171345946221766 167833507387477346))) (.seq (.seq (.w4 143490461566307194 208364220294663211 72272078513576938 105625617559260170) (.w4 181623586486160502 94933171848548798 78182610568808138 103091951882536686)) (.seq (.w4 175713045646480266 84656431847770174 113789603125200518 137012113307012902) (.seq (.w4 104786969362763630 137153074140090374 56087941633346914 121248501027898442) (.w4 109603698034941762 56084720419936321 251463521226130506 251431175894670937))))) (.seq (.seq (.seq (.w4 60875197959702534 57070788899310218 74382054030644106 138982446733922086) (.w4 143908464991865834 143490358494039866 92819717298655906 104786969420695674)) (.seq (.w4 132793098347548002 49330106772522691 81986598611255298 273385863323650990) (.w4 172480288307745650 92537821372026226 85500315636926898 83956446666101634))) (.seq (.seq (.w4 136730707049516362 137153065545830194 92819592781958518 236933225954445383) (.w4 74521331166812226 169520634800442270 120544856620863170 38634152221678202)) (.seq (.w4 103376807047528782 278176237929300726 54536052746063854 132926770555984462) (.seq (.w4 151370419711213902 2471416758736738 42152495017696198 133215263305826562) (.w4 26670112725339842 151368130707817242 140949984059137022 234848258))))))))
def a22 : List (Nat × Nat) := [(300,7160314550559077819379138750283835),(377,86072624211243855965299749966534115387),(219,34230927310502053717473411540562935856),(1572,86070819076789130376268640562949914653),(69,4077167946242481404392617902743599),(546,596747853472334640512340967464),(778,9408744790732338372638),(1786,5111476737774618436661628870320157),(432,77076437325679315948781597),(49,240183641841747340138855505934),(1683,343030548337765161128903711293055382536206),(1791,211871367176935080278870348612187202016677597560961667453218250756)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 234545451997534817 184302971585364162 133211458021425946 281549045621395138) (.w4 109564493448027874 59850475666477730 189790170323290842 136448235531862294)) (.seq (.w4 212971303926435822 106049977547692686 26533953730023315 212308975867595742) (.w4 105483046074781678 234259213695489939 27942015707322258 133071347665669062))) (.seq (.seq (.w4 281549045666749638 11754799489294050 60872118523464746 104646081682642835) (.w4 61152184742774874 266776037456152998 136308421543396458 137153065540456302)) (.seq (.w4 109564493412634606 76351945102398114 104786969460544210 132793098347548002) (.w4 95780173933216875 75086059283352134 27240463054605642 136730707049516002)))) (.seq (.seq (.seq (.w4 143486110786064178 169520634830195638 10486156471470671 92819528380121422) (.w4 120545002465073042 104786969525033594 161781351720521406 29769240839521002)) (.seq (.w4 29664804489855818 83954174653958173 25830455268151930 143486110758011634) (.w4 108862833237592403 261702959525203234 106611879434979314 206673914474071886))) (.seq (.seq (.w4 71294358980946 169520634830192938 109564493371086738 103376806997722186) (.w4 238488266213100898 107175649811828522 278172024551054534 22033364941314683)) (.seq (.w4 105909012511134558 106613249596752499 121110344686442062 198369492081115998) (.seq (.w4 57218170717932206 71567201211975254 137012113240950922 107175654103256942) (.w4 55243860212518898 105487126500543862 132793098247799586 104786969419122646)))))) (.seq (.seq (.seq (.seq (.w4 243124013485951151 20342874482082654 105343695932426414 143490358494037278) (.w4 22032694912156450 169521502568515706 223992260849012414 30329858601058310)) (.seq (.w4 198342671111229122 121106565184161370 246645701802133262 271980459829567086) (.w4 20344557964166882 143908464991865830 278171345900081150 28221085591866386))) (.seq (.seq (.w4 70583902933947230 110693232435991202 50744357020078062 74021659805154) (.w4 62001926948850978 270289660066465626 191198395640384506 198371412041074466)) (.seq (.w4 61434209382897286 57070797485311582 71567201181042682 11473483536598862) (.w4 22030538741844142 136730707049515958 144330535716065058 144049004911333362)))) (.seq (.seq (.seq (.w4 121252624202663458 76353405428637410 132790993648950470 107883648219974594) (.w4 254244010056161434 175994636574458434 113788052558514314 138841696331956850)) (.seq (.w4 55242734897008494 278171346070737758 104786969333927918 52671678376776402) (.w4 188940080300492258 107878594184027930 75512425055192730 57352074866001954))) (.seq (.seq (.w4 119698975508989522 61293059578857174 138839969721291778 143908486456086382) (.w4 121252624202663458 76353302349422306 167975365737782470 278275547247608434)) (.seq (.w4 103936252318385530 280143092495745026 50739474570477902 189788155993986802) (.seq (.w4 73256059719714838 61574392818239070 136871375748400858 259173210903482050) (.w4 55240325575674786 121249398741865310 154285695462481634 104641546220930574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132930623086335290 108724101492968422 221564373772077178 61152661388987386) (.w4 57634348868509310 138982506756641446 121252624202663458 259170414959730402)) (.seq (.w4 22064653759220642 52990995327419869 78767649654142 109283838913484034) (.w4 167832648240799510 154042036563806458 215401549969295158 139683827739462546))) (.seq (.seq (.w4 57071660796418202 73256115425576530 180219432825194526 26252667733214822) (.w4 22028678979977950 138841696334579834 107316576278744882 259171355547864770)) (.seq (.w4 169522696462470050 132793098247800354 22064980277923190 166428653521012769) (.w4 167973845292353126 143486033373758174 92258485362395939 57638574982105122)))) (.seq (.seq (.seq (.w4 107316498998167658 26285940867010238 270291257739250977 71989147351323922) (.w4 61433668214261338 144330454041691850 143485247504191474 132645407184553727)) (.seq (.w4 183458572418617302 278315205986817886 104498106958027094 175854685066827066) (.w4 144330355323768522 13162187166781434 246644065443971566 71852674584690))) (.seq (.seq (.w4 26255167303391798 70582910625848942 259171304127402658 174444978070031266) (.w4 278171345972304506 14289293075779566 52428814083228126 249881732111866642)) (.seq (.w4 48626311957125986 236095501164937710 45811738358255298 20621274119867170) (.seq (.w4 261002793969189610 238483726482211618 104786969521884086 241963729073671534) (.w4 52987666553444802 26248712003978714 261002793969191714 133071351934812962)))))) (.seq (.seq (.seq (.seq (.w4 174445802688683206 120965269376932474 261037235505270134 30049199767753253) (.w4 38359094011300262 132930799157185530 55243649758858214 120964500496782174)) (.seq (.w4 121253315638264562 76072123665293026 104786969317544838 169518977129450658) (.w4 224304751007567550 74103409468709701 64673907615274226 118998535120422490))) (.seq (.seq (.w4 30053000813806346 236087138891793766 76072123665291494 116324900706517746) (.w4 113794228701824954 136727142212246778 104786969362632498 174445802748972858)) (.seq (.w4 278171345972304506 77430764703726 208366986151922702 175010676787185670) (.seq (.w4 141935623258048794 167831742097720914 262973432409296226 136871380113361866) (.w4 26670941653240810 278171345869147254 110692222902799690 79167794438014710))))) (.seq (.seq (.seq (.w4 259169878107424346 143627780254403490 27799285371309218 143485921902007134) (.w4 76357292353035571 167830380595052546 241583923937084230 164453668654219602)) (.seq (.w4 57211977376008898 113789890784858662 136729736286110486 104786969362632498) (.w4 174445802748973042 112238960983349882 143490358494036594 61716178292082891))) (.seq (.seq (.w4 78886873532797462 11332745910355590 29769232230976442 107175765775685650) (.w4 108719712045664451 105908273701132722 138841696393562178 29347037067153198)) (.seq (.w4 71707496308344922 78886602789819666 112238960933412462 121250669881524850) (.seq (.w4 238483726477631202 144330686046081026 160196742951804102 38915601486250070) (.w4 104502474031729782 208789125641082062 101288978 0))))))))
def a23 : List (Nat × Nat) := [(69,4077167946545155594664843107770415),(996,50180912701819429135979006253036847111),(210,239470790192339921811582159548952065103964611214180384),(1694,1148528416837443649),(1947,97021019962582739108601918),(447,2458362318339223030378536725419379755656818049983229329432),(156,60754536781311172961378350),(562,497701162840637423022531665966),(560,131653121078734313928408819050863809189656962935300359963824996381),(534,4077167941706980150758724539457582),(1383,4237422007477346034676063094595720447856582687),(772,61177254581585036436223403608006368155951034356919089785680575525448869476341765839773725)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194715441284324361 201192784441443810 73256678110070406 14853596851537494) (.w4 107316511853839170 79173201722149834 55240136446378742 169526793839776606)) (.seq (.w4 143486269794356926 104786969397235706 45528584139604803 52993722568738322) (.w4 103934637399018866 188948627361695386 57352075060512866 61576304135964258))) (.seq (.seq (.w4 153476788782958298 12177265380103110 29344679101006146 79173201722149834) (.w4 133071351964045102 144329492152912870 55244637601861626 26673806567084894)) (.seq (.w4 278171345869147254 58761372869431278 136448218344002830 78922925418945734) (.w4 241575905232749393 69879815941200018 58762890171582798 174445802832464870)))) (.seq (.seq (.seq (.w4 112238960895924858 71428654318554486 138986398057432666 56930180257089730) (.w4 143625022886190494 22029602500316962 107315532597760722 52996174983501135)) (.seq (.w4 40610442644619522 55245320554741962 121246890363388662 238484997763702498) (.w4 56930180257089730 143625022886190494 22029602500316962 107315532597760722))) (.seq (.seq (.w4 163468385979499123 57210461278503714 79168129540360614 132790061705925330) (.w4 137153065513983174 163436582936580078 67348674724988550 164316410139445110)) (.seq (.w4 178389755204144386 81560391806814418 61152210417682018 266347434107668910) (.seq (.w4 136308494584454558 259172326214143794 87226437255106546 160514634024817313) (.w4 44687560732377546 117733332175229458 132929832793476358 140530666611740358)))))) (.seq (.seq (.seq (.seq (.w4 133212325718983574 228877869985105218 172651507143349034 173744095171645905) (.w4 39900111011124010 64815370947593174 143485144355635966 183452301988273890)) (.seq (.w4 47361384033619870 53413405201204178 33567263248547850 132933358866202638) (.w4 169521597037219734 52671828674550982 38914729622570254 133071351940844886))) (.seq (.seq (.w4 178072130583072662 160514509387139178 162764269058064842 136730707118458126) (.w4 133071351936519986 140394133734890694 140672718131105690 162803262987243210)) (.seq (.w4 271699508791412337 241862495552478674 65096055598812478 115617639857852066) (.w4 352868112467438 222858923093458958 27798314782890578 138982433748091658)))) (.seq (.seq (.seq (.w4 104786969386617834 140392922715590458 133213206147437662 178068973750913974) (.w4 34696912741533818 136726545292530130 183452301866110770 237073688680533918)) (.seq (.w4 222858923060167610 57212441319377914 259172463635272230 75476816559279810) (.w4 205270692737649190 188663725074615546 207661602254423858 163468338709861158))) (.seq (.seq (.w4 28362329897502342 143485067222780898 140672718323130082 28397007477740242) (.w4 166004499799149913 33006508112547498 38638528700940998 167829469896442838)) (.seq (.w4 188659992596120582 107877262877595838 57211912958710566 207659957369375874) (.seq (.w4 132929832777878806 278172024551054534 183452301896915578 105487920934490014) (.w4 45536434245305126 107876107531388226 183452301896912746 55244637591637918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47366021432710926 55240450005211754 136872599866213451 45529755487014710) (.w4 163472036705016426 38352711556991738 266353820724036730 132930799161115606)) (.seq (.w4 137153065513983174 140392922715590638 133213206147437662 54818902087800590) (.w4 167829465780651118 188665468689646598 64810436094662846 57212441319377914))) (.seq (.seq (.w4 34554646186103334 259172145821714362 238488163154594722 105487920941305750) (.w4 48309198559576870 34693485344790862 121672096358925622 76358263094054134)) (.seq (.w4 178105943754868842 163471714526496714 112523214682528474 138982446733922086) (.w4 137151880246791146 183458594152321006 207662229412712350 44970593650836438)))) (.seq (.seq (.seq (.w4 70383807432162 237079100476163082 57212441319377914 143485067222782502) (.w4 210473968276281978 169522593372770198 207660305160933058 71985950790439)) (.seq (.w4 210480148968703246 132930846400384918 47364952105256482 40321516114874678) (.w4 111676384719997946 70164061120172838 133071352029971414 140530666574782178))) (.seq (.seq (.w4 133212325718983574 222406754297909970 7395772766815554 38918882760393850) (.w4 133071579665859478 162799775553490842 7958928778400053 32307377545741378)) (.seq (.w4 140530443145123678 45529214244064962 34554345704457538 162766313417542766) (.seq (.w4 137153065545827874 32303538029534946 169522370041549918 266736134129124134) (.w4 159951447665216338 45113316531181758 120126311840415950 117734289988588194)))))) (.seq (.seq (.seq (.seq (.w4 136308421546937470 104786969386749634 140394133765033970 169522597714661274) (.w4 111716718632701642 205653435493319937 188940582955189358 108441548432415314)) (.seq (.w4 221594617887132666 56930064307128418 61152317791733346 75795106848245466) (.w4 224969654781287206 136448587778690390 133071351966011242 140530666574782178))) (.seq (.seq (.w4 133212325718983574 105348347284624082 104786969366824890 47359554493257979) (.w4 138838586777475666 238483859597496174 140672718131105686 265185667973189322)) (.seq (.w4 172338631560857934 167834594034785674 16117743230714990 44967300460905986) (.seq (.w4 70383776892262 47359554287371270 107882519904329498 144049198184861546) (.w4 183452301988273890 28361823105650590 111677320969393934 140392067855621318))))) (.seq (.seq (.seq (.w4 132931731170594502 205654140053685794 47359554397867706 133071579665859478) (.w4 38352196208758682 105203710202908983 37794301342848074 33143689288814518)) (.seq (.w4 222435602533521678 81560391860821718 40322460849342042 266353820696119718) (.w4 55240518639230366 136448403226564446 132929832793607970 143625804711136966))) (.seq (.seq (.w4 140530666574778170 133212325718983574 214804000759026386 159812960787696570) (.w4 15832978286248202 222441624077668010 140530773861273286 25828526957725318)) (.seq (.w4 133212325718982882 138982554228688302 238488163134672578 143630748030142154) (.seq (.w4 51197446961958690 197249368860729185 775673283285206 151786152160855566) (.w4 7953229355090390 132930799161122190 7991136821776370 0))))))))
def a24 : List (Nat × Nat) := [(1204,7416325247256622538798),(1161,11115389398607762626623710245822510),(201,60754536790317821654982702),(833,1094414559602548541299771260974),(1475,60755532932557281262313518),(1156,42208100347865751010924632413017710603),(181,2799286985953035033838887125753867),(1101,345763108851021521656597406808079205908491),(793,60754536790345310250999854),(56,849328010108271618627302934236283406764569369112435421267582429544459)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183452301897040097 28363777315770270 117870204262613726 278171053904566030) (.w4 88739522974685818 167831578972064198 7249005149490306 36387592144883366)) (.seq (.w4 237079100257666474 120260971933535226 122093368238082382 105483613151628390) (.w4 259172145821715434 238488163154594722 183452301897043862 105523105306578846))) (.seq (.seq (.w4 202878228521096093 57070797508119066 121810471639123958 170228484107734226) (.w4 272260238218434146 6829794840611970 136730707049515950 138982451029020458)) (.seq (.w4 143908486429875398 45533699365736446 238483344326725006 2604135309676199) (.w4 64987517629005867 140672718135954561 116855609501486794 120264210391957546)))) (.seq (.seq (.seq (.w4 2041236917787574 36381746694389770 136448287273719998 104786969386618734) (.w4 167829560120512406 133212325718988810 249640398051413390 66500479810342233)) (.seq (.w4 146442800643249366 81560121225579770 90707057292678458 56930966219720394) (.w4 136453136319061390 137012121896554346 143627011479375726 140390023481331706))) (.seq (.seq (.w4 167831608896327054 116886510612284543 494563338551802 222863703392193882) (.w4 40465320227052114 3454676428201530 136448720951119126 104786969386618734)) (.seq (.w4 32303538029534946 169522370041549918 55246165511998390 87434400641519298) (.seq (.w4 57071673687216810 143486261139147286 88034604044062718 170224167674087879) (.w4 165720142837123066 144330462701488670 62847432967294978 63123175224707262)))))) (.seq (.seq (.seq (.seq (.w4 83392354257798742 136729796435709246 106753566195650338 106752732894759899) (.w4 91132714274852234 16116772478061602 134053692570275202 28223666800103134)) (.seq (.w4 143626843855062150 32306531658698734 105486812839875678 17806889532851522) (.w4 36380655814116306 222858918765069846 169522589077670906 104786969328552966))) (.seq (.seq (.w4 112942326343043031 112487885482298542 160374033745643478 33848600908861154) (.w4 3449311884024970 278172024580541578 133212325718983574 117874881414106038)) (.seq (.w4 493953483341882 36239914039968778 140389701331523774 10910588205372114) (.seq (.w4 140672718228098222 177688149704281802 111260176505570082 45529941286522546) (.w4 138839686384649762 183452301897043654 237073744515108766 493953484783618))))) (.seq (.seq (.seq (.w4 353516660392970 140389701438604294 40744364224316911 160516227278245018) (.w4 45529941374865066 138982506932143650 104786969386748906 140672718131105690)) (.seq (.w4 33573125889265354 54818361963906302 132933358866071562 117870938639765398) (.w4 112950323565890486 64955245103055803 257058055576948450 33569376341918854))) (.seq (.seq (.w4 259172326213618826 183452301899795362 237073744515108766 36380655804284986) (.w4 53414161184528574 169521523911756794 55246165434277602 113086164671595298)) (.seq (.w4 36239914039968722 107882519904322882 140394133761232578 34449097408320210) (.seq (.w4 107031721194359961 47359554397871254 183452301896912746 45565447753764766) (.w4 231867526957698213 105205307826573906 37369254270274650 351858788474738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 222436925383580074 210474084256389738 104786969386749734 140672718131105690) (.w4 266206189830475466 169521901882904470 98873529501550862 137156810708813402)) (.seq (.w4 238480724267044850 271941402499555042 167832214483568478 11751930465815678) (.w4 143911991123968322 188346340870655998 10907209159868458 222437930365551938))) (.seq (.seq (.w4 206961879115956526 28218104920081354 45532062958551138 90707057233039426) (.w4 86906629635638986 266776037651056210 32302472765309906 140389933290296414)) (.seq (.w4 138982429553791698 259172145821716170 143486054957648802 242531051392278242) (.w4 70583284443709762 56928552467370254 136308421691383182 143626667881992046)))) (.seq (.seq (.seq (.w4 140530666378825530 24562404788732006 209209839213157574 183454801661989538) (.w4 133216521844101022 71952280499720914 115336255116740194 256214227509514510)) (.seq (.w4 241440283029343226 144330462701489326 24562404788736002 259172150123893854) (.w4 121251730795727778 114252145333178350 120126582501214457 235386758613896110))) (.seq (.seq (.w4 104501019018331378 93525401946493274 57212273712237202 71285721909626454) (.w4 2041284290088142 222858313208233998 136730707049519698 138700976052309802)) (.seq (.w4 143908486456217282 47784661625278466 140672718104363926 76776678729912010) (.seq (.w4 72276853194067330 178391949911330134 93523078331437402 175011737622742850) (.w4 86907265311114842 107883426182923858 121669901694206010 183454878769414246)))))) (.seq (.seq (.seq (.seq (.w4 136448695205828410 137012121896554346 259172150122319718 137153074140089250) (.w4 238488163155251182 121285703904463814 40326021530458289 140668578000475230)) (.seq (.w4 133212274139271066 189750778014142146 19316829187277366 154886139324204406) (.w4 53276729761827782 141231519131304834 131660914779691330 50599235323891390))) (.seq (.seq (.w4 106898594340310771 81561753270161622 86907145055704014 38359454709128594) (.w4 224405927379404190 134621835160784582 19917590984200042 28080829092660558)) (.seq (.w4 266769646558321274 137152846500007922 76777433653678802 45811459173716646) (.seq (.w4 118961672502053898 121109730581354522 105623856536420990 26674897468593982) (.w4 209383884101454822 104638797432819053 57636857050372002 189789844033965174))))) (.seq (.seq (.seq (.w4 19918733455855466 226377914335531435 26529096026358246 143485930393505002) (.w4 121247032150655774 82829073583479075 118293284252749850 136871375841204030)) (.seq (.w4 212903867523859230 226382746228821189 274090560152605098 19917664070737294) (.w4 57212643167765838 63826630750833290 56930966250129098 138841696481779090))) (.seq (.seq (.w4 133212274137698082 104786969386617834 137153074140090374 106052975556890606) (.w4 121247032150655774 115055231221925919 16403022450233326 120967064593440106)) (.seq (.w4 132930610188325930 143486261116735174 140811557265283706 73116417415649910) (.seq (.w4 259170208825541406 273950581693713314 57071287144482826 57634529134577358) (.w4 132789095303286570 77176006 0 0))))))))
def a25 : List (Nat × Nat) := [(10,5395462658363793904295635876691979),(461,40213710956933019410488255847320395792),(1934,5152135655538657148103346549792833),(287,945824578020984760567840907326),(625,41542938960151016312598996987159986321),(1204,905313140467048494),(14,190088385823857619363997104587899686069780995874734127),(861,7416325274197811634241),(339,2832491401998493359004793156888363955141460015),(141,128153553204397948335956015),(1055,5152048990365477587256287131197451),(956,2832513165779051245467671429643840608289546251),(770,10060664483624465098582506724769869),(1487,305331078361821560032492794373963475136470552374747165),(1608,33400342372154679580675848437934456843),(519,65893873494289080220491841),(817,128153553249480679222788136),(494,4460422655476990898158356698533097965110034443),(588,1544905927784483475762368965582815166218867802984901902347)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 105913449087830321 164454304317737267 62701512516246074 110693666039860590) (.w4 11893002873282354 216812489673605466 107174872319988406 278172024587227142)) (.seq (.w4 73116417548294778 121247032150655774 140955494660346551 112209863653920450) (.seq (.w4 160938461267822898 143485067222781126 183455016236949102 73116417311578394) (.w4 160972567650829086 160936867767720225 133208640676762718 121250519532376046)))) (.seq (.seq (.w4 238730877059664890 186829018050659746 104643491684353894 189648887556671370) (.seq (.w4 105623856628440570 216807009296253114 226378373985403638 136871371606922334) (.w4 133070570276589366 73116417548291046 58196856304370462 61434097711122698))) (.seq (.w4 108440427411998498 143489147287441754 138842705649405798 160935506273438354) (.seq (.w4 71884870022008182 77619102150237685 119664419349925674 50774384013549266) (.w4 52714738572264929 72269887853757858 167971951297891446 20196433184886114))))) (.seq (.seq (.seq (.w4 156292290157808586 81418511855454818 71567201167672922 132790053082829278) (.seq (.w4 143485067222781634 28080365406854882 107878984990134994 49194951769032734) (.w4 140533183399527434 73116417442910102 169522365739372394 493690452675958))) (.seq (.w4 210476206147573950 138841816623285582 112204421930356418 222435898972115470) (.seq (.w4 224551389480813062 31878370455916926 36239918284210726 259172145905468426) (.w4 106054186612231074 238481132346872950 132788051632525114 280137972768116426)))) (.seq (.seq (.w4 121247032150655774 224553759291576002 112238153414935758 183451524428009146) (.seq (.w4 280142272155160914 104786969386749634 201189863962382318 28080829092660558) (.w4 73117508342454906 280178328355540670 29630367440639017 162623776364364530))) (.seq (.w4 156288983067067874 93528631681422494 94929181818422950 56930966238988270) (.seq (.w4 107876455451401618 136308494584454938 104786969392254822 278172024587489286) (.w4 47786517124025286 238480530976998946 132788051632525114 151052134868651722)))))) (.seq (.seq (.seq (.seq (.w4 226343409697359614 120544001789330718 105623835187807546 259168383334161014) (.seq (.w4 47786517086014370 73117508342454906 133214855454723774 169519161617096302) (.w4 223983719210878498 132930257989866614 112238222274500831 50596666980374750))) (.seq (.w4 47786517124028626 28080829092661278 133071351960243914 238484052864995314) (.seq (.w4 72277171143414482 204566709139215022 59886706927669882 57212024622745298) (.w4 71285721909626454 106187051399449990 216669780847824122 138700963167276838)))) (.seq (.seq (.w4 144189961406586054 109283250269260742 44971406520031794 132933358866202638) (.seq (.w4 16400154423005078 183452301924047442 143485573911613342 132793098344402318) (.w4 116882653913580071 2468092230308170 9081006156481270 18795869956538862))) (.seq (.w4 96762041971969110 80715434263513286 137152923930396474 44971406520028978) (.seq (.w4 32306488465229130 137012010231469150 36380655991983138 138841816616212670) (.w4 143485574046616974 27939881233222626 169518895307623746 121773952761401022))))) (.seq (.seq (.seq (.w4 167833021851439130 27517393917384698 80715429968414410 27936964923164474) (.seq (.w4 109286329775492066 775428647752966 16397027676585998 237080423272744266) (.w4 137012121898913574 104786969386618734 137153074140090374 32303538066492814))) (.seq (.w4 133212325718982758 238483726432801490 107037470926016494 114352879502827342) (.seq (.w4 493348124695698 137012121816996402 140672718214730450 133212411571146106) (.w4 57212806397102350 143626792560298406 238479783640239982 50915001324871394)))) (.seq (.seq (.w4 19773696585302501 105943376347071774 114355525136488425 176699183215347302) (.seq (.w4 10767180455546202 50883390276698122 137012121896684466 140529579967319750) (.w4 178387255504733782 266348348908047098 107879526238326586 105908527087026278))) (.seq (.w4 183458731332272622 133212411560529822 238484847565278606 68054870389132990) (.seq (.w4 111120487127913122 255231977158672730 272257485121978578 63827219189271682) (.w4 56930214619711090 107913761324604830 0 0)))))))
def a26 : List (Nat × Nat) := [(1606,3320760744527108890631),(551,8844130916496168154858999248027700),(943,905313143822590017),(25,905313141339562049),(752,90674048503928524080783371),(766,526216703907753337134449837975820042377367719156135858672115113773494718552997899)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 34).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 44 then (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d83b5075b0e941d2039586938cbe151a2a185400a7d14ee29d05358a6414c623c4445888110be194430585c80b0014e028f851e09c8138825e0438085a10ac1f983b306e00cc819282f9059007e00cc8141027a042000b0014 else 0x287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd) else (if page < 3 then 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d else (if page < 4 then 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d else 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd))) else (if page < 8 then (if page < 6 then 0x2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd else (if page < 7 then 0x2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d else 0x2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d)) else (if page < 9 then 0x2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd else (if page < 10 then 0x2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd else 0x2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d else 0x2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be) else (if page < 14 then 0x2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe else (if page < 15 then 0x2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e else 0x2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e))) else (if page < 19 then (if page < 17 then 0x2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be else (if page < 18 then 0x307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe else 0x30fc61f4c3e187b30f461e4c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e)) else (if page < 20 then 0x317e62f8c5e98bc317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f else (if page < 21 then 0x320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0 else 0x328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941 else 0x338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981) else (if page < 25 then 0x340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1 else (if page < 26 then 0x348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01 else 0x350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41))) else (if page < 30 then (if page < 28 then 0x35806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81 else (if page < 29 then 0x36006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac1 else 0x36806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b01)) else (if page < 31 then 0x37006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b41 else (if page < 32 then 0x37806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b81 else 0x38006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc1)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c01 else 0x390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41) else (if page < 36 then 0x398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81 else (if page < 37 then 0x3a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce651cc93990731ce631cc53988730ce611cc1 else 0x3a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7450e899d123a227440e879d0e3a1a7430e859d093a10741ce831d053a08740ce811d01))) else (if page < 41 then (if page < 39 then 0x3b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d44 else (if page < 40 then 0x3b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d84 else 0x3c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc4)) else (if page < 42 then 0x3c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e04 else (if page < 43 then 0x3d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e44 else 0x3d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e84)))))) else (if page < 66 then (if page < 55 then (if page < 49 then (if page < 46 then (if page < 45 then 0x3e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec4 else 0x3e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f05) else (if page < 47 then 0x3f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f45 else (if page < 48 then 0x3f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f86 else 0x400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc7))) else (if page < 52 then (if page < 50 then 0x408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008 else (if page < 51 then 0x410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048 else 0x418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088)) else (if page < 53 then 0x4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f441e683c9078a0f041de83b907620eb41d483a507420e741cc8391071a0e241c2838106fa0dd41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8 else (if page < 54 then 0x4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d else 0x4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d)))) else (if page < 60 then (if page < 57 then (if page < 56 then 0x4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d else 0x4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd) else (if page < 58 then 0x4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d else (if page < 59 then 0x45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d else 0x45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d))) else (if page < 63 then (if page < 61 then 0x46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd else (if page < 62 then 0x469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba33646688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d else 0x471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e)) else (if page < 64 then 0x479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e else (if page < 65 then 0x481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce else 0x489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482a9051209a41248229041207a40e))))) else (if page < 77 then (if page < 71 then (if page < 68 then (if page < 67 then 0x491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f else 0x499e9339266a4cc49969329264a4c8498e9319262a4c449869309260a4c0497e92f925ea4bc497692e925ca4b8496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492c925524a249349249245248248f) else (if page < 69 then 0x4a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d949b0935d26b24d449a69349268a4d0 else (if page < 70 then 0x4aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a28944d2892511 else 0x4b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652aba5564aaa95512a9a552))) else (if page < 74 then (if page < 72 then 0x4ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca2593 else (if page < 73 then 0x4c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d3 else 0x4ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa614)) else (if page < 75 then 0x4d349a6134ba6964d2a9a51349a6924d229a41347a68e4d1a9a2d344a6884d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c26774cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426674cca9991330a6604cbe997932ea65c4cb6996932ca6584cae995932aa654 else (if page < 76 then 0x4de29bc1377a6ed4dd69ba9374a6e84dce9b99372a6e44dc69b8936e26db4db49b6536c26d74da69b4936826cf4d9c9b3536626cb4d949b25363a6c64d849af935ea6bb4d749ae535c26b74d6c9ad535a26b34d649ac535826af4d5c9ab535626ab4d509a9d35326a44d469a89350a6a04d3e9a7934ea69c else 0x4e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf537e26fb4df49be537c26f74dec9bd537a26f3)))) else (if page < 82 then (if page < 79 then (if page < 78 then 0x4ee69dc93b8a7704ede9db93b6a76c4ed69da93b4a7684ece9d993b2a7644ec69d893b0a7604ebe9d793aea75c4eb69d693aca7584eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa734 else 0x4f669ec93d8a7b04f5e9eb93d6a7ac4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c2a7844f069e093c0a7804efe9df93bea77c4ef69de93bca7784eee9dd93baa774) else (if page < 80 then 0x4fe69fc93f8a7f04fde9fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c04f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b4 else (if page < 81 then 0x5066a0c9418a830505ea0b9416a82c5056a0a9414a828504ea099412a8245046a089410a820503ea07940ea81c5036a06940ca818502ea05940aa8145026a049408a810501ea039406a80c5016a029404a808500ea019402a8045006a009400a8004ffe9ff93fea7fc4ff69fe93fca7f84fee9fd93faa7f4 else 0x50e8a1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d431286150c0a17d42f285d50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d42528495090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41ca838506ea0d941aa834))) else (if page < 85 then (if page < 83 then 0x516aa2d1459a8b25162a2c1457a8ae515aa2b1455a8aa5152a2a1453a8a6514aa291451a8a25142a28144fa89e513aa27144da89a5132a26144ba896512aa251449a8925122a241447a88d5118a22d44528895110a21d44328855108a20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b2875 else (if page < 84 then 0x51f4a3e547c28f751eca3d547a28f351e0a3bd476a8ec51d6a3a9474a8e851cea399472a8e451c6a389470a8e051bea37946ea8dc51b6a36946ca8d851aea35946aa8d451a6a349468a8d0519ea339466a8cc5196a329464a8c8518ea31946228c35184a30546028bf517ca2f545e28ba5172a2e145ba8b6 else 0x5bdec431770adde5298a5254a229415280a4f949ea93c5272a4dd49b29355266a4c9498a92f525ca4b5496292b5252a4a1493a926524aa49149129215240a47d48ea91b5234a46548c2917522ca45548a29115220a43d486a90c5216a429484a908520ea419482a9045206a409480a90051fea3f947ea8fb)) else (if page < 86 then 0x6124c1895a9aa955f90a7b574f2fcb6134b1516332e1461e4a79588730aa5eb0b8c9543ad9955a0a7f14f0affa62fab28161a2e915cbebc697a7aeea5828ba598c4b0485a20baa97222f4d614cae458b12a3262a8c229898309d5d1eaabd6bb2f2853b2c23183930065f0ac1715af2f776084c6057952de5 else (if page < 87 then 0x5d50ab09764b11a5f68c1997a0b0cf5eacb5f5721aef2611ebaf1832b061609aacd5641303c5e5ab2898b830bf5e04b009561b06a602ca81552030e761d4ad8d86b306b5c36ab0585a2b7e5600c1b96d430db5738af7586fb0f4625ec0856b9afb55e38bcc9897300256caa8f15332af460f4b1655f7aae8 else 0xb2d965429d15aceaf7d7ff2ce95ae8b75d4e32e6c5852ab5d5c2a9c25c0aa9b571e2cf95c82c54d82b2d9c6096a7a58592b3155c8a7fd86c2fba60d2b33d6dfaf42)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10680 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10680)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 35, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5603) : wantedMask i=outRhs i := by
  by_cases he0_44 : i<2816
  · by_cases he0_22 : i<1408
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
      · by_cases he11_16 : i<1024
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
            · by_cases he14_15 : i<960
              · have h := outPg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := outPg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
        · by_cases he16_19 : i<1216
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
    · by_cases he22_33 : i<2112
      · by_cases he22_27 : i<1728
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
            · by_cases he25_26 : i<1664
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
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
          · by_cases he30_31 : i<1984
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · by_cases he31_32 : i<2048
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
      · by_cases he33_38 : i<2432
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
        · by_cases he38_41 : i<2624
          · by_cases he38_39 : i<2496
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
  · by_cases he44_66 : i<4224
    · by_cases he44_55 : i<3520
      · by_cases he44_49 : i<3136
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
          · by_cases he52_53 : i<3392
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
      · by_cases he55_60 : i<3840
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
            · by_cases he58_59 : i<3776
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
        · by_cases he60_63 : i<4032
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
    · by_cases he66_77 : i<4928
      · by_cases he66_71 : i<4544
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
            · by_cases he69_70 : i<4480
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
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
      · by_cases he77_82 : i<5248
        · by_cases he77_79 : i<5056
          · by_cases he77_78 : i<4992
            · have h := outPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · have h := outPg78 ⟨i-4992,by omega⟩
              rw [show 4992+(i-4992)=i by omega] at h
              exact h
          · by_cases he79_80 : i<5120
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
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
