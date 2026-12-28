import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x420104040810104000ff03c80f103a00e303700db03680d603540d403480d1033c0ce03200c603140a702940a2028409f0268095024c0920244090022c08a0224088021407f01a4061017805a012c04a01240470118044010403f00f803c00ec02c00ac024006c01a00640180058014 else 0x7fc1fc07ec1cb07281c907201c707181c006fc1be06f41ad06a81a5068c19e06681960654194063418c062c1860614183060817d058415f057815b0568157053c14e051813604cc13204c012f04b812d04b012704981250490123048811d04681170454111044010d043010b0428109) else (if page < 3 then 0xb582d30b3c2c00af02ba0ad82b40acc2ac0aac2aa0aa42a70a882a10a8029f0a7829d0a602970a582950a5029309c426d09b026b099c2660994261098025c096c25a0964258095c253094824f08ec23808dc23608c822f08b82270898225084420e083420c082c20908202060814202 else 0xf4c3cf0f383cd0f083c00ef03b90ed03b30eb43ac0eac3aa0ea439e0e7439a0e643960e2c38a0e243880e1c3860ddc3750dc036d0d9c3660d883600d7c35e0d4c3520d443500d3c34e0d3433e0cf43330cc83310cc032f0cb83280c9c3260c943240c5c3160c503060b842df0b742dc)) else (if page < 6 then (if page < 5 then 0x12cc4b212c04ae12b04aa12984a0127049a123848d12204871214484120c47e11f047b11e847911e047611d447411c8470119c465116845911604571150453114844e112c449112043b10e843810dc43510cc43010bc42d10b042b107841b105840c102c40a10244080fec3d80f5c3d4 else 0x1588560157c55e1574552154054e153454c151854014fc53e14f453c14ec53a14e453814dc52f149451a1450511144050f143850d143050b142850914205071418505141050013b84ed13b04eb13a84e913a04e713984e4138c4e213604d413204c113004bf12f84bd12ec4ba12e04b5) else (if page < 7 then 0x1898625189061e1868613183460c180860117fc5fe17f45fc17ec5fa17e05f717c85ee17b45ec17945e417785d517445c9171c5c317085bb16d85b516d05b316c85b116bc5ad16b05ab16a85a916a05a31680597164c5901624585161058115f457b15e457815dc57515a85671594564 else 0x1b986e31b746d21b3c6cc1b2c6ca1afc6be1af46b91ae06b71ad86b41acc6b21ac46ab1aa86a71a7c69d1a686991a586951a506931a486911a4068e1a2c6891a0c68219f067419c467019a866919a066619946631950653194864c192863318c863118c062f18b862c18a862918a0627))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1e187851e107821df07731dbc76e1da47651d847601d7c75c1d6c7581d5c7561d547471d107431d0073f1cf47381c8071f1c7871d1c7071b1c687191c607171c587151c507131c487111c4070e1c3070b1c287091c207071c087011c006fd1bc86f11bc06ef1bb86ed1bac6e91ba06e7 else 0x203880d201c8011ff47fb1fe07f71fd07f21fb87eb1fa47e61f947e11f7c7de1f747dc1f687d91f607d71f587d51f507d31f487d11f407cf1f387cd1f307cb1f287c91f207c61f147c41f0c7be1ef47bc1eec7b91eb87ad1e7c79e1e6c7961e547941e4078f1e3878d1e2c78a1e24788) else (if page < 11 then 0x23848dd23688d4234c8ce23308cb22f88bc22ec8b622b08ab22a48a822688992260893224088b2228885221088322088812188861218085f215c8562124848211c846211483920e083620d483420ac82a20a4828209c8262094824208c8222084820207c81c206c81920608162044810 else 0x25f097b25cc97225c496f25b89662594962258095e256c9582558954254094f2534941250093e24f493924e092f24b892d24b092b24a891e247491c246c91a2464918245c9162454914244c912244490c242c907241890023fc8fa23e48f823dc8f223b08eb23a48e823988e523908e3)) else (if page < 14 then (if page < 13 then 0x28c8a3128c0a2f28b8a2c28aca2a28a4a282888a202848a0f2838a0d2830a0a28209ff27e89f427bc9ee27b49ec27ac9e8279c9e327809df27749dc276c9d9275c9d627549d427489cf27349c326e49b726d49b226c49b0268099f267899d267099b26689982654994264c98f260897d else 0x2b0cabb2a9ca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca8229fca7e29f4a7c29eca7929e0a7629cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592960a512940a4f2934a48291ca452910a422900a3e28f0a3a28dca33) else (if page < 15 then 0x3be4ef83bd0ef23bb0ee73b54e9b3a64e973a4ce8f39ece693954e3f3838df23700d653590d633580d5e355cd52351cd3d34e0d2633d8cf533c4cef33a4ce43350cbd328cc673194c63317cc5b311cc353088c0d2f74bad2dc4b4f2c88b212c80b1d2c6cb132c38b092c0caf62bc4adf else 0x43190c4430d0c142fd0bd42e90b942e10b642d10b342c50b042b50ab42a50a742990a542890a14281058415d056413d04e4135044410d04240fd019406101740510123fd8ff53fd0ff13fbcfe93f40fcf3f2cfc93f0cfbe3e90fa33e7cf9d3e58f903cd4f343cccf303cb8f283c8cf19)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x465d196462d189462117d45ed17945b916c45ad160457915c4549151454114f45351494515143450914144ed13644d513444c512d44a1126449111b4465117443910c442d10a441910143fd0fe43f50f643d50f343c90f043b90ea43990e443810dc436d0da434d0d1433d0cd43290c8 else 0x4a1d2854a0d27849d927449c9268499926449892614961255494d251493d246490d242490524048e923948e12374891222488121f48752194849210483d20d48211fe47f51fc47d91ee47b11eb47811df47751db47611d1473d1ce47151c347091b746d51b3469d1a646951a34681199) else (if page < 19 then 0x4cfd3394cdd3354ccd3304ca53284c953234c8931f4c7531c4c593124c413084c153044c092ff4bed2fa4bdd2f44bbd2ea4ba12e44b8d2dd4b5d2d64b512d24b452d04b2d2c54b112c34b092c14b012bd4ae52b64ad12b24ac12ad4a9d2a44a8d2a24a852994a5d2964a552934a35289 else 0x5059415504140b50294095011403500940150013fe4ff53fc4fc93f14fc13ba4ed93b54ec53ac4ead3a84e913a24e7539c4e693974e513934e493914e3538a4e213864e0937d4ded3794dc93714dc136e4da93654d893604d7d35c4d553544d4d3524d3d34e4d1d3464d153444d09340)) else (if page < 22 then (if page < 21 then 0x52954a4528d4a2528549b526149752594955251490523d48e523148b522948952214865211482520547f51f947251c146d518d4625185460517945c516d45a5165458515d456514d44b5129448511d43d50ed43950dd43250c542e50b542c50a5422507941d507141b50694195061417 else 0x54e153654c953154c152e54ad528549d52654955235489521547d51e547551b54695195461517544950f543550c541d50353fd4fd53d54f453cd4f253c54f053bd4ee53b54ea53a54e553794dd53714db53694d953614d353494d153414ba52e54b852dd4b552d14af52b94a952a14a7) else (if page < 23 then 0x5ae16a85a9d6a65a956a35a8169f5a7969d5a596905a1968259fd67d59ed67559c967059b1662597565b596965859356485919641590163b58d161358355ff57c95e257715db57615ce57315c356f15b556d15ad568d59d566d5975635584560d58055d156b5595563558955f550953f else 0x619184c611583b60d583260ad823605d812602580360057fd5fed7fa5fe57f65fcd7ef5fa57d85f457d05f3d7bf5eed7b95e8179c5e6d79a5e617975e517935e4978d5e257795db57695d997635d617575d4d74e5d3174b5d0973e5cc572c5cad7245c517045bad6e25b716da5b416cd))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x65bd96c65ad96a65a5968659195b655d956655195365499506515944650193f64ed93a64e193764cd93164c192f64a5928649d9256461917642590563d98f563c58ed63a58e4638d8dd63698d963198be628189d626589762598956249890621d87f61f987c61e987561cd86c6199865 else 0x6d5db4f6d39b466d0db396cddb366cd5b2f6ca1b276c85b196c49b0c6c29b026bf9afc6be9af76bd5af46bcdaf26b29ac96b21ac26b01abe6ae9ab06a91a9f6a39a8969c9a686985a5a6929a4968eda3a68e1a0067b59eb67a99e567799cb67059a9669999a665998c662598265fd976) else (if page < 27 then 0x724dc8d7205c7f71f9c7271c1c6f71b1c627181c5a7111c3670a5c247029bfa6fd1bef6fb9bec6fadbe86f95be46f65bd36f49bd16f1dbc26f01bbd6ee1bb56ed1bb36ec9bb16ec1bae6eadba86e9dba66e91ba36e81b9f6e65b986e5db906e3db8e6e2db8a6e25b876dc5b5c6d65b58 else 0x7a19e7f79ede7879dde6f7979e4a7915e3778c1e1f7879e147845e0d7825e057811e0377b9dda775ddd67735dcc772ddca7721dc77705dc076b1d977641d8f7631d8775f9d517535d3c74e1d26748dd207455d147449cff73e5ce47381cdf7361cd77359cb772c9caa72a1ca37285c9f)) else (if page < 30 then (if page < 29 then 0x7e7df9e7e71f867e11f7d7dd5f737db5f6c7dadf687d81f5e7d71f597d61f567d55f547d4df527d3df4e7d19f457cf1f3b7cddf347ca1f267c91f217c71f197c59f157c41f0e7c35f087c11f007bf5ef87bd9ef47bc9eee7bb1eeb7b8dee17b81eda7b39ecd7af1eba7adde917a3de87 else 0x853e13d84b6129848611f844611084020dc836a0d883560d4834e0d283460cd83260c082fa0b882de0b482c20af829a0a5828209e827609c826e09682520928246090821a08381ea0628186060817a04f811204280c202b808a014804e0007ffdffd7ff1ff37fc5fbf7ea5fa87e8dfa0) else (if page < 31 then 0x87321c9871e1c6870e1bd86f21bb86ea1b986e21b686ce1b186be1ad869a1a4868e1a286861a0867a19b866219686521938646190863e18e863618a862617f85fa17d85ee17a85e617885de17685d617185c216f85ba16d85b216a859e1658592161857a15d857215b856a1598562157 else (if page < 32 then 0x893e24d893224b892a2498922247891a2458912242890223f88fa23d88f223988e223788da23588ce22d88b222b88aa22988962248876212883620a8822204880a1f887ce1f287c61ef87ba1ec87ae1ea87a61e7879a1e387821dc876e1da87661d787521d3874a1d187421cf873a1cd else 0x8bde2d78b2a2bb8ac62928a462908a3e28e8a3228a8a222878a1a2858a122838a0a28089fe27e89f627c89ee27a89e627789da27589d227389ca27189c226f89ba26d89b226b89aa26989a2267899a264898e262898225f897625b896a25989622578956254894a251))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2108 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 60, refAt (2048+i.val)<8952 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2108) : refAt i<8952 := by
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
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3898, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2108) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3898, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 289822725889269641 26818285018612142 179516140609277462 179655709769143630) (.w4 296648110748405258 115199396093435261 206113193513262770 70588670401643962)) (.seq (.w4 194716253135374802 296782830882458910 284643397783983873 59924927935744542) (.w4 25125530840796685 74943217467197994 63126374957911430 37789985047909382))) (.seq (.seq (.w4 42294448004205402 97745327447409726 115336439804135994 268605976987107342) (.w4 188805106837554086 99714376849497138 179376597018676662 183454921877557158)) (.seq (.w4 179655709769008686 15132292998693974 126456479706844694 236756407775731942) (.w4 115197102662425310 206111625850194798 288583420339361334 296748866135202906)))) (.seq (.seq (.seq (.w4 296608102933007094 218498848472237142 194716253099070442 183454921812942898) (.w4 179655709769143630 284087612034982118 92115205212119279 51582988948544846)) (.seq (.w4 200062353559588522 123503844202452762 42580905157007690 774406256002066) (.w4 272397539712761858 131238899761486994 120687874662537282 31882897481733530))) (.seq (.seq (.w4 121810122629816486 242283234949666398 238905006837011890 97745327435745870) (.w4 115336439804135994 268605976987107342 188805106837554086 99714376849497138)) (.seq (.w4 179376597018676662 183454921877557158 179655709769008686 236763837896526246) (.seq (.w4 115197102662425310 206111625850194798 98736404269962806 194716253135374758) (.w4 277926953729592810 294079462354783921 141098375406093194 294637537772639326)))))) (.seq (.seq (.seq (.seq (.w4 294677966191402890 259455952955318389 210200327567380306 72976641995640478) (.w4 193867468658247194 296084117009272742 175543885148395489 43704378334057358)) (.seq (.w4 26815888203781034 174875381053590674 172197597826847578 169242011784123138) (.w4 166849405760508606 163190123686204018 160516025504961034 190352295724519874))) (.seq (.seq (.w4 156153021627699598 154182636659216710 152212251690864910 149819658552676570) (.w4 147567777131991182 145315904301764690 173605101531762702 195560703797170162)) (.seq (.w4 118717494078019058 13166164403883490 42297943931424494 352395636966446) (.w4 32729989538578446 170363930230326182 222580678051699762 177827672903720010)))) (.seq (.seq (.seq (.w4 141939235399865650 159672481024118714 149678122240775578 50455362621739394) (.w4 123502916496330618 179375583385820054 38920304469938994 113649157604708214)) (.seq (.w4 140954510953481666 239571539643536370 74100849694935266 195141463398351614) (.w4 49612939005597110 139122982242288422 259174714099957766 124483509121522982))) (.seq (.seq (.w4 259317345836930378 273105200191966598 61293317299839214 2885181061271378) (.w4 296044315415092430 179378598413667710 127016556165272558 139261284509622322)) (.seq (.w4 209352784392949626 218502533529275830 103092785123493914 52848505326209770) (.seq (.w4 193867451477853878 294641557753630630 13863156075629291 3870283134344022) (.w4 255513121336132758 290977766027106426 2889136489832586 2611561578831618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98309269782462974 123498728786953754 218500867220506046 122939678735406062) (.w4 127016556283497942 139261284509622322 206077868707090298 272265632720948662)) (.seq (.w4 194576245701937542 179655709850539422 66641324662102139 265223960824449274) (.w4 47219474009227982 124064199939919678 227503414834824410 47500399336823354))) (.seq (.seq (.w4 71569222468774 26819479017693194 54397184790826834 254813750447509258) (.w4 98309441499766950 121671808589563290 179516140500361098 139408108046454182)) (.seq (.w4 289998586388480906 69314821601528555 4013064981650878 134475999420288830) (.w4 121808848120512526 253968711251067814 190916259349209266 127016556217832750)))) (.seq (.seq (.seq (.w4 139401300583322866 32722842625934811 291827048573900614 52714107163967694) (.w4 187959161332501830 236794657525927398 179655082606402942 123500970818474986)) (.seq (.w4 188946578678547194 265681447899567350 136448733734174969 215261705933231634) (.w4 4017978416107246 70400960430334 6974423448493966 210191814670622886))) (.seq (.seq (.w4 137993925771071134 139405956264957862 188945839933948810 64108152978083254) (.w4 51722609717218506 193867451477854134 265684819524521894 253960928779764633)) (.seq (.w4 284260016220216894 120543529314748161 193449576920684491 11611708264357986) (.seq (.w4 7248438302932998 39058456379196154 264803436483090555 131663753626197194) (.w4 137996549948250670 284227275508488314 135467222049947722 64109441427774846)))))) (.seq (.seq (.seq (.seq (.w4 51724795896071618 218500867184073622 122939678735406062 127016556180609982) (.w4 116602956043750890 61156552635123186 54396738020117114 213997422166968571)) (.seq (.w4 206111634459789086 70300035519678714 194716253135375742 213152885606226775) (.w4 208080756767526518 42576232205326666 775630302151698 4292641757528066))) (.seq (.seq (.w4 257346810481939498 135461024412147598 294074999952317270 31880041394540458) (.w4 294641557704609658 179660073480560690 290030721396708334 70160255784782149)) (.seq (.w4 294672850801069194 98341868363777341 265680777883749213 233243708402109161) (.seq (.w4 139125512094288298 45669695197224318 47922225067661458 253961796317413710) (.w4 120687870379235510 103094460126662126 241615294397613506 130255034468861873))))) (.seq (.seq (.seq (.w4 206533078069350206 42017611609743458 256212604004139814 18086972844608890) (.w4 121530504296336774 7248042930013066 262546255017838863 259449622089768294)) (.seq (.w4 27656390722294770 136451645915856950 277471077228414226 81557797567794806) (.w4 139260932489545122 69455528952137754 140954510952957362 127015645520403390))) (.seq (.seq (.w4 137998590099783886 110973753796364559 134476776872287650 4292607423876486) (.w4 268457139383500802 117453540878650998 179378598376312690 188805098149186918)) (.seq (.w4 51865331525290010 51300934121096638 2886091434558894 241583816540880954) (.seq (.w4 193871656379158042 179658072055025574 67063527474958162 226517801518042942) (.w4 44973098865205346 211460593747114 248618098 0))))))))
def a0 : List (Nat × Nat) := [(2108,189338453063857427401487740189394889166943941232255072),(425,874563187870720518500510214660591004003706424933639392509007581648025739877990464),(1908,57224036138702395881186765288452436338537829843723126831656296936358149619729),(1974,57450717126048793415601723988056687389169054600404352586830649293001198141457),(2103,57450054457289416362737707351904147641681464747852130418135579365754752221215),(2107,1059748007151513287056218685597),(374,785590983440396875904671746413040997729627220523157855182018913060371075185082375),(2019,356561189869418063061466619911),(1522,1020139065046797755377851277452),(1566,465111330503453022760272495133395413191947823462283624776556609626118),(574,36558212244352388455486496490535346204),(1749,189338453008105564405161137765482459218627173278638108),(2060,12756505310515884856986995318116837421384234837397190062915615),(2093,133595711893285250153160861),(698,7707939608950868006267336054505525),(1887,9736188034436771653198788888305760),(1514,7707939608950868006267336054497333),(1716,1775310729730264751824360370009799605917638006768179171804151408390630329086047935072368006202138771014688775),(98,121235946748913270015933429018789977021895743044173830),(579,1169825414343281874507813206175944880411913216881561000347941939519692821854584223544005867461426141517332511),(1896,8759576689031648213430389949245548398759822435727984859396167972863559482058418261972069771234788663428588403278981871263750)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 231306166066290081 188664077189579266 2040781657675006 27656390957957326) (.w4 45675965926670390 13863022966014794 38915463905746338 51722609733996406)) (.seq (.w4 193867451477854134 2040781860704166 179659321664540186 121810402978209187) (.w4 70499744160082 12462425523555410 102390498020759598 266912892350438782))) (.seq (.seq (.w4 81560030990110502 259449647831777486 98595602235464402 179378598503845218) (.w4 188664257581616486 64109694955754746 116884380403173726 52848720074442178)) (.seq (.w4 97180796977743798 140954510953743818 127016556283499506 264801301907282643) (.w4 294079604306940878 127022955674665310 139267370609348518 23014742468169142)))) (.seq (.seq (.seq (.w4 124906966940588530 122654986923738998 36382008720563678 32440001803387214) (.w4 191197734355141538 179655705462377858 107738376480689574 74347068360560366)) (.seq (.w4 54715411680397258 48210159642149133 217932724464058654 24285014268773650) (.w4 25693346915745834 286752840880820050 139120147629022414 123358231789637358))) (.seq (.seq (.w4 120269020942241266 223705358130024094 187677089347345442 243830028709729482) (.w4 55523870694119262 284081908157192914 185285153326172954 58057982956475642)) (.seq (.w4 116885398310422626 97603868436661698 52426795371660722 179655705475876302) (.seq (.w4 217234881580211134 1196403981615214 259314674390073350 139122840609557914) (.w4 221594712523867906 179513387364189902 31880719866990062 135463708752413182)))))) (.seq (.seq (.seq (.seq (.w4 180073661658209483 16537168368435202 137993886875713962 2611561309478090) (.w4 242139821785678334 54959945596603930 58759479837134074 140954510952957362)) (.seq (.w4 259348140805526514 36107740871466065 7811323627110758 253961796317413710) (.w4 12634872679961934 42579964490744981 70392604460382 14989047184163314))) (.seq (.seq (.w4 63265239864381266 2330765061981826 17804432602504398 265645842654236530) (.w4 187817942861029414 239190317419404874 259312479511055018 122939670126463730)) (.seq (.w4 284081908159548886 185282091248323354 218502533551429438 95493531972339314) (.w4 140954510953481666 259348140805526514 257339045338356941 34980891738050074)))) (.seq (.seq (.seq (.w4 289147538582182223 37374399662459070 218639521547881906 134481213753592674) (.w4 187254945662049314 57070801924332002 119839665788623502 213851410274916686)) (.seq (.w4 241580032909446814 88173649288694486 51300586275539610 188945848520607170) (.w4 248473614139462802 140955262705145662 100002654968288242 139260932518780978))) (.seq (.seq (.w4 217799370110180051 45671108179597226 136448136776844626 51581923717615442) (.w4 200340813333596586 246931673663215230 123500025899189962 99998287053264034)) (.seq (.w4 55665321053979730 120547141433496910 213119656343701454 87046147412264274) (.seq (.w4 117451504999272306 274516208657171730 139260932453112682 54400521906492750) (.w4 51870056021821214 249888080207877858 121533489312765342 50742519806204387))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22876857904175055 102390497885618530 214417809193901438 121810617728437998) (.w4 213998409937127850 54397184698686406 19357951522082330 214978783480843678)) (.seq (.w4 217228315549173874 207803147258889542 117449172882626614 200207514833980914) (.w4 284081908209880450 51583431320994898 206111634451535414 218500888645278654))) (.seq (.seq (.w4 31881291014934354 12462283765877183 97464900547969654 222860928892603826) (.w4 214419518611066122 62421240181626430 122514640164030578 87756354702745626)) (.seq (.w4 122939674427458442 119416946521082870 141095192610937798 102951132802257906) (.w4 72978493056290038 34695259289093626 138000221952741238 259315112322604586)))) (.seq (.seq (.seq (.w4 194717941118607410 241579607669675418 119840902850715179 200059913856556586) (.w4 194578247246224586 241583524746433950 223703803347246635 12603304616725138)) (.seq (.w4 122937965000067826 47611571212717410 226096203133158734 111224701158753470) (.w4 139121981580184634 136445787394087194 121670279770216342 16504149620756342))) (.seq (.seq (.w4 48067369159295466 218079079739884694 179512214767738118 141095192595336662) (.w4 289181133766988786 139122591480224185 184579894018646042 239192009489977070)) (.seq (.w4 64107667752163002 67767400686881894 51862823217727086 200064629912831418) (.seq (.w4 185286660999420386 96054987461302682 271697855436230170 122938497655183426) (.w4 107738376480691610 38921541514758938 284080319137779574 179658776328344910)))))) (.seq (.seq (.seq (.seq (.w4 27095692590358059 122656434214864854 16396512268294627 15130673722890638) (.w4 269589773686472902 36382953643246594 11752329758049038 353443608986090)) (.seq (.w4 32863202200059918 94372021698894478 140954072985701814 107738376480689574) (.w4 190916233423948570 34978748513457486 131664054264988390 78744989312128127))) (.seq (.seq (.w4 138001703792480038 121816029529441318 289569123953741550 79309820434782278) (.w4 123363708104284374 97743751295339786 57915544555162262 96900881121871330)) (.seq (.w4 186555278407697850 189080899529152054 230602508748788986 127018514825682194) (.seq (.w4 191903856929480870 241583533197690414 121674226749604946 122939678735406058) (.w4 284081908224038298 241618709118520090 98447455907286201 51726788845177978))))) (.seq (.seq (.seq (.w4 125332649892846486 15129783836183814 112527123228986778 276485992267584762) (.w4 51869458988731594 206111170551154106 123497148179486262 2612317225025662)) (.seq (.w4 194573454113047038 141092912048182686 98734862252704854 179655705548361058) (.w4 218679542156302402 218638619689945945 99997273388419830 249887702061092102))) (.seq (.seq (.w4 284085288349274022 89160632807364679 9500039471795694 279012601102401554) (.w4 36669810354233338 25411893413872586 134478340409069394 57075509202062726)) (.seq (.w4 116749046002029678 7108860271069846 123643989052294586 102246977146134262) (.seq (.w4 203017961034421498 96062177236556186 218639706375786010 250165191308154190) (.w4 197107242 0 0 0))))))))
def a1 : List (Nat × Nat) := [(388,1064705511587919918007967916174),(89,166134738527055190543192449811102445907283983055585287),(1619,10245456172270011983745565300894888437747457993481246231224349),(1842,57676845913022631190128258834455935052567691372844466587567378534593464959040),(1523,93547158666606403611095524405163774272961189586944017),(1606,23020524220719687860137111768513433007523337895944),(2054,188584499947655677912907609780425157678238185369706530),(1656,2636208137229096244305648112597982442914175548607766724671),(1311,472482615330343165490278585602456339622202171864197442820723766977332361872818207),(1716,103678539225085525727360021888951727408372915119462256137495396383),(1930,42374274414507626797964784921312575622),(1553,859452389930791059282249004662935318787325060213803890963227888582690),(1800,1262776220732522235818667368623),(1503,78813595607172496181635736821723951005565375015473106717435729835826408139372353760747203302672361070528553233408004)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249886782995502973 179655705462380610 107740489604468134 241619933007257482) (.w4 193869427288644257 51300384421776622 239326910089987514 107738376502845494)) (.seq (.w4 353305280612826 277186608662383338 179375785361480754 226945828371931138) (.w4 50737004887344318 277226126750977794 42010258587981797 217369057208369278))) (.seq (.seq (.w4 179512214991344702 1484638335369274 16825931666625534 138415541002240470) (.w4 2885181046462770 288306227612294350 16960325501884491 37366505609560470)) (.seq (.w4 140530558980915570 288307421549235962 242140775088590234 2330764064951650) (.w4 126601288582628770 126453017804475942 86346119359303210 67204077185338426)))) (.seq (.seq (.seq (.w4 187958633064107378 123358678502673894 102393847953034462 58761305213442786) (.w4 54961135332691194 52433375273617506 195560695090185650 52287745849626026)) (.seq (.w4 248480361533605294 179373642111587718 107738376480689574 188945835693246938) (.w4 211607612095012546 289992646555405586 218820279579250598 110974879045719809))) (.seq (.seq (.w4 102952266855680862 110834248964967130 63966788380854854 194716252990801702) (.w4 120545251609611758 140567255351366786 230464206381586461 42010258389139810)) (.seq (.w4 125749918656692350 140530121094238003 179378680146105406 123638942344090606) (.seq (.w4 2889295367183426 17952557425302734 125752895187387274 107740021475317834) (.w4 277047511993616858 241579491699138562 179655705565399834 203443337844596618)))))) (.seq (.seq (.seq (.seq (.w4 51581880855890590 99997273369807734 95637331935399835 92395735259351686) (.w4 279050306711128634 113789830824004829 240030055216025070 51581889423804522)) (.seq (.w4 62704811031070330 102254300284127602 96055687551192986 218501408358729258) (.w4 107740029993028994 117735578483362586 207207445101615826 194576756774079570))) (.seq (.seq (.w4 51301793151260062 51865331537085870 132054128677815742 2894041428072754) (.w4 206219636880514254 6966963099082086 132086361343463086 295627012065263674)) (.seq (.w4 218502533551428594 42433642426114050 37366058747363594 2745448328791458) (.seq (.w4 126034292852854310 119982739768544778 91553406338795186 80294097993012994) (.w4 240030047803082614 76633888331472898 123080901642882438 187676561110932110))))) (.seq (.seq (.seq (.w4 269867666639885518 52848771656779666 103093124421979386 51300414466754658) (.w4 51722588239889858 121674226800466838 194716253099200422 99997273390779862)) (.seq (.w4 185284496424503770 218785275653463746 128705247007770859 128290954722082978) (.w4 121808843994372070 11615019648751954 254523754134175870 2470823821115586))) (.seq (.seq (.w4 125749918929453406 122937879179891698 239152355049800786 52146140775126678) (.w4 140529502606396170 129412026942950058 99997273477679338 188943671121742298)) (.seq (.w4 218820460025552578 110382355016523945 115765073237577182 110552851292686398) (.seq (.w4 52144804999530598 91271080930118206 194716253045197090 88738038082637294) (.w4 115054847822368018 120548253757409850 51864910769856227 204709220299640598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181067267886090646 134193747053710662 190913454695451718 4715678938502482) (.w4 191903315671580686 277149750417363946 112104348079950106 63122728523729478)) (.seq (.w4 64426551809215762 111824041297382257 86348992679317270 119562021893246362) (.w4 121810634784837350 221310080664406250 4715064523555842 135319110086362386))) (.seq (.seq (.w4 253969458569348002 123500025864330090 120686697841628138 99997273390779814) (.w4 250166484151110106 192042159226553902 31885839520305066 281267257145067755)) (.seq (.w4 115899703443392882 113647121817603290 102953035467000158 51864734514612954) (.w4 200064629850441146 99997814621148570 80258523949108498 141098001671200518)))) (.seq (.seq (.seq (.w4 75648668882277362 278170465551582666 281301762940409854 53130534555420585) (.w4 82404584804386250 13024571063242246 213150815266996730 140957178160418318)) (.seq (.w4 288304337718678514 42962084459512534 13025091811739042 16543009403507738) (.w4 15131245059180674 126878515825673490 43279228065874278 351845884429650))) (.seq (.seq (.w4 32863202141077518 61157974447038338 218497920756550266 122938497655313386) (.w4 88738038082637294 188945835693247762 183460166109304062 179655709769008686)) (.seq (.w4 218785404545994082 67169937625782994 264096158445799654 115904642498102982) (.seq (.w4 116744321529482458 51863832555883066 121673664171148730 107738376480691610) (.w4 264130780101282266 97323866850266905 264096905638387882 117733585667298618)))))) (.seq (.seq (.seq (.seq (.w4 140957444461107922 97361825771099122 218497920713301785 241579491595198346) (.w4 97361834267320370 124910845330394177 91271385894947922 97604585751121150)) (.seq (.w4 51300397249530422 74382058326132838 194573290721445838 99997273390781854) (.w4 97638331315718618 110734193557966481 110553151852847085 30021047348956506))) (.seq (.seq (.w4 16545290084224426 9781468304444950 183455617745489282 34977124886971110) (.w4 493515380693866 36381742650033062 32721476790980078 179375785211796530)) (.seq (.w4 179655709768095030 278734313249742187 9226391033681574 32722456032903170) (.seq (.w4 218498719593339954 117729960697992170 190919072397333598 288306227553047886) (.w4 34977124886971110 67204588168846699 74382023973603458 195139848442156854))))) (.seq (.seq (.seq (.w4 102249318008690058 116743389466922142 67767400683866990 200064629724743106) (.w4 126456479433039210 194573879174302794 99997273390781854 188945835630332378)) (.seq (.w4 191193576701498462 97604418311622570 241584353577605194 264980174402297906) (.w4 83285302395997869 121669884473444417 121951707478269683 209072512045616518))) (.seq (.seq (.w4 2745298179134554 110693893736956646 95638199410695922 54819938302101606) (.w4 13722431276647926 494155362534858 32865766314806526 187540238990118110)) (.seq (.w4 224552377239934158 83247412167380410 194575056049084482 88738038082637294) (.seq (.w4 183460166076271890 191904234815819074 97325455927218090 95775019883339115) (.w4 187256947228478686 96060373201656046 97356856320007530 0))))))))
def a2 : List (Nat × Nat) := [(1716,11752113849545071596963387838645594460555584546724746533027871),(1503,12857067688113769603064109562268512974658638670254349105578118),(1454,7649731251861052274679764976295691416409668010817908304045301184027764613608556863495),(1612,46140659442310231625026005831702531547892087912204716073716196440166447013894),(998,9756470439506951432505087237447825),(1982,9107433332190097978938775196295313),(72,751386006629935688494833635628895461425338),(1671,2372494682498385247962007243102707019182433720853123563584),(1554,103678539225085525727359981054734943683799790209534085720711643167),(2090,318541684174343778389696201082408027791499),(785,190835944368597969717620047109821935527259281623728192),(1976,2843651303500568149820266358602985767089307712),(1998,190835396115911297570605827966312825654974164126228544),(1876,12857067688114500487707665473217579464925042361351767109713958),(693,190835761491320633453637294085728189971227974151438400),(786,18636376184629056192518088851694624162071550500871),(591,23020925736223787488911075902905063226469597306887),(1980,1064700371992993099449107595403),(691,1174414092340849324310654233478594638730041515808825929464724722321533804967088878752709263312133165548847135)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 218501627369163469 107738376480558502 117735578483362586 114883652740520658) (.w4 86767472856073658 97358750380922918 295939660187504117 295903500713134937)) (.seq (.w4 295481949635283662 140956886283521430 188945840019149810 210197504557162178) (.w4 92114260301907478 295902895194442146 271702283401235730 188806008732716966))) (.seq (.seq (.w4 204957054025143546 51300487449089826 115900884444448186 279019322919292078) (.w4 140534467488188558 140955262799781418 99997273390781426 16505760217893338)) (.seq (.w4 36662633494938030 4292628686372870 39054732492217918 141098306532609690) (.w4 115056458578891762 125474667194420418 110977833093664234 121669824363436782)))) (.seq (.seq (.seq (.w4 259701574686676378 29767097652287118 211108380607270 276627408200597998) (.w4 126313087654888414 264942180974398990 121810634895329690 123080656715455306)) (.seq (.w4 115196754607934682 92115669079231734 51581872240789598 112384989939702822) (.w4 140954068727176954 107738376480691610 185284496242576154 119424213688587510))) (.seq (.seq (.w4 183459856889611822 140530688006362446 284087470250334282 257342501687759858) (.w4 82124212732141734 14003777410633230 126315626156071030 16967657232171807)) (.seq (.w4 14707069680813074 126876037631902110 121816738047528446 114217171469666858) (.seq (.w4 92116249039932638 123640888036099514 194716253135379818 88738038082637294) (.w4 141096966638603538 183459856889615346 284087470229098394 116745282669353682)))))) (.seq (.seq (.seq (.seq (.w4 102251890692523450 77060812438183846 183453014977481386 188805106826022810) (.w4 241578606848450242 289993423819836186 194573329569749058 272123820638836126)) (.seq (.w4 254812972966019074 120828612150891854 65376538445549430 279294746328996563) (.w4 70160255982046598 293094699473374986 31884413665476690 179660073338080794))) (.seq (.seq (.w4 38922765422890406 123501400326604186 218818278189898646 296050222307680365) (.w4 139263999007198746 249886993454667582 260127098512808002 50459867840321866)) (.seq (.w4 8233295667173707 273104744842332538 121529151279929154 259418665132169022) (.seq (.w4 2744641131184322 8941119161565926 65798751010488322 291257299579248862) (.w4 51863991603236510 248473223297961398 249883664869692806 179655705559898178))))) (.seq (.seq (.seq (.w4 218820459913088422 2894050168737433 179652591716474062 248475804720105590) (.w4 290139315198302274 2894057684438438 259449634951332602 292525410142850914)) (.seq (.w4 122939670288335754 123503535065860214 54960216346794902 140954510953481666) (.w4 292671524005843954 140811754905608358 248478424570208378 292560379810748482))) (.seq (.seq (.w4 129412027086736969 122943050425896546 290974845463076987 218498796937093322) (.w4 6833685158794226 26106888112117414 34982180331654650 227783627058913482)) (.seq (.w4 4266323353867250 2893672179630082 136030700297323006 140951135179837102) (.seq (.w4 178392846668370930 110698656755031246 295341517119754014 218502533551431750) (.w4 125722775703326630 129552807372726382 65656050782380234 120831803348289366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204422637632725042 121389822511088978 231308128753745930 181064282800325538) (.w4 253964515073920326 191903960093367526 38920304461157678 72979055880375734)) (.seq (.w4 140954510953481666 11722635449013234 20899862785885442 137293150075028214) (.w4 267895855700577650 3736503549365998 7255881242706042 259458310781599802))) (.seq (.seq (.w4 179378920551421618 123501396016434534 209352784392821654 51722609744615490) (.w4 193867451477854134 31882523769510846 921791522246170 122653548074566270)) (.seq (.w4 217938634508534234 13581685339652530 211151355190366 3729674442047490) (.seq (.w4 17951947540208998 292527003712815178 127019558482936714 179514379457464130) (.w4 38917744606121382 218502533551427446 193867451477853662 292563536575667134))))) (.seq (.seq (.seq (.w4 259458491280990325 127022539214098186 42967075326465010 47078122231104930) (.w4 71689490865530 191902358124299538 179375759504643378 38919398187275246)) (.seq (.w4 37754144461489122 45670231990666378 255509844309508534 70383777285174) (.w4 248050095965405458 25685903978987582 40920492074931186 230141393442244113))) (.seq (.seq (.w4 13440943464189306 280282872030496922 140954072996453250 2745177867883506) (.w4 42720851263590046 17241817659016498 492605069525382 8937116134866946)) (.seq (.w4 217376968543377062 13585301556625486 125612454048631874 89160735985048330) (.seq (.w4 187819905587154770 65802075224346018 131660987868055082 95493952922656890) (.w4 51863364404578654 51722622665954554 193873473169196114 179517334566670198)))))) (.seq (.seq (.seq (.seq (.w4 194716253099200422 107738376569425258 292564730538434442 274655850966224405) (.w4 11751818682237954 191903315671449610 120687870378448178 69035737982406054)) (.seq (.w4 256212603997460818 31877129161212110 227965020816739994 8937734601251933) (.w4 125893555254789258 34973332700856514 90432218138614094 278032975000309146))) (.seq (.seq (.w4 52849046639549902 51863330042480154 123502903611430142 248478424503354798) (.w4 179655705498817926 65937516958256490 90425942088322430 210191466961115538)) (.seq (.w4 69876251206688206 259451791068038686 6972263253345738 34974238940267226) (.seq (.w4 127863936104857890 185990279664963062 179655705498818894 125471158279540134) (.w4 65656054914550554 69035853903005522 4298560248547850 69453952846601678))))) (.seq (.seq (.seq (.w4 258888836821353950 189080903700514226 51722588306216178 259450532595433670) (.w4 138561973834684222 129410661134700206 218497276666648910 120687878921720810)) (.seq (.w4 66078958860045674 206222561647331146 7248528272596326 131238680703336530) (.w4 135286671389167258 2894041578013182 40857979869790270 126878705050915790))) (.seq (.seq (.w4 34973474434518522 269872515791653386 188941661083208954 248478424503356854) (.w4 179655705498817926 290732059403292142 254523861507440765 2463453896179794)) (.seq (.w4 128283287964950694 290697231539572214 65656050722217986 218779713718257494) (.seq (.w4 120828607856189322 213997820542558258 218496812619864318 209740913007727710) (.w4 8928432030814 0 0 0))))))))
def a3 : List (Nat × Nat) := [(691,42374274419459991418074677175028916384),(2102,57903029974624654882792135904461676002699911209836436125586339150435425992735),(1982,5192928284428645707115465254076606),(1332,106758201644375063293574498867053976897248244407129689671627081521269929197632),(1965,152669193704481231486024673866791215744365942416744455),(199,27040010627870286117250717249970370375099116224519),(2060,1434584210149544872671210158859263864248574246271932710943),(1716,849330889892050643641802977109798675515897848868033612636225100070919),(1618,1272640748392343177985952161826),(1452,849334592427979563715935311609243009887022490127794825361468822790151),(305,6957782662588804814537988549148031806141826361611979942064257096868896775),(290,3825081486812022246063875111300514318319846763663052805350761278712339876890324213785),(96,1064705511587919917458077655182),(1951,6212319935796627136485774698128395292877126679430548733361550262725238791),(642,149674759537294877769490099100625984910334911775473675),(1554,12656071682749697964765622686899301747446260400958925982416927),(1599,39099763048874335312368103957107895584504853651500),(2078,856067993661328681720715206399779016191973304601770509606428191481882)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137993925530689657 51863991459191038 241579667628955362 218499204883749962) (.w4 194716253099070442 181062427380094046 250161858604110854 279438417101000042)) (.seq (.w4 139268594568728090 218785095207161770 280989149575028859 11751818682237954) (.w4 120690146563653642 123359540860654926 254665183228139910 136451611482854826))) (.seq (.seq (.w4 87049853912815166 213998409937127146 119419446213415914 55667159301692358) (.w4 65517177096703862 135461977939054198 211851431549319 137293583872229926)) (.seq (.w4 89299974437543454 74381963833576862 137993337239309698 139119778277394283) (.w4 122660724980784182 47639805196042426 211129855319126 4433379063955458)))) (.seq (.seq (.seq (.w4 66783655720714362 229900796918830278 225116933524620566 64107568870526110) (.w4 75368066891581466 200064629724743106 107737599122542006 119558641966452206)) (.seq (.w4 31885569012469514 65515295960010358 122939670217690466 120826937127933338) (.w4 250164530002206770 190916233636677166 179658080543642958 289400388723606610))) (.seq (.seq (.w4 70300705726467510 135460405959132486 285776229962547202 139260812140285818) (.w4 209495891667815962 85359586690533398 221313443631269954 36384804744273390)) (.seq (.w4 265501282524397902 280286458328187810 179655705462377858 191901391673560422) (.seq (.w4 66745856698551926 231306273426834710 75367152054501762 200064629724743106) (.w4 76351743176281526 122940864128288718 250166484222809498 141095158377285166)))))) (.seq (.seq (.seq (.seq (.w4 107738376429048818 228492902288622595 203014340245392882 280287321852674050) (.w4 140954068727176042 190916001625083302 38919398187406670 85392554835772386)) (.seq (.w4 122659835938409693 125608210530114646 7113541992644862 75368487795493242) (.w4 206111625850193798 184578012697007670 100001022813998858 65801791752047606))) (.seq (.seq (.w4 131668894808869546 218499200578035834 122938497655180674 120826937127933338) (.w4 284080319075655730 141095188441929014 254075279184042058 270006308187996742)) (.seq (.w4 70529849695610 191058774976698698 254806762449343822 179655709757346798) (.w4 131519412844142075 39338324950196150 107039344779004890 35683243325982746)))) (.seq (.seq (.seq (.w4 181064283021184438 50462165856095558 126034460359721866 194575056049084482) (.w4 250166484157535646 141091872585618770 293481088674632690 291265124963518830)) (.seq (.w4 70306615602122286 121674226733090934 65939200638394250 218780731414612286) (.w4 289998521906828274 127728030385610235 83254464360025610 179658080543639382))) (.seq (.seq (.w4 270048905834334026 117026990652595837 75647974145070646 194716253135374430) (.w4 223394472288652782 183171277804733858 47507004988522638 280278710222783694)) (.seq (.w4 179516140563013462 191058774917582758 179655709769012530 34973349632476242) (.seq (.w4 5002999140884311 6407092869991910 116743221943534802 51581837818658822) (.w4 200066897428414722 282252801737037546 125890480052831202 278733973797277182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107737598992916570 83247412172099054 66078254446872402 55667507241361530) (.w4 218782024371212202 179660073390381122 194573329472361450 218820459913090462)) (.seq (.w4 52709906794616337 72976264034721418 51300934120048066 179655705475876270) (.w4 32722842625934811 291827048573900614 52714107163967694 125611805508833138))) (.seq (.seq (.w4 138001751174611706 122939670212577714 123501022331735530 188807632192871318) (.w4 115200302350537978 249885326940505538 236757249492062118 220469486829111694)) (.seq (.w4 284219905583546450 115195242810245194 51724795934213570 193873473227265854) (.w4 98731224521966474 140955262585603914 125330420724339698 11612300961023451)))) (.seq (.seq (.seq (.w4 292563910315809842 4299453589815409 120268737227063326 127017604052484178) (.w4 2185118411329446 66256190752496846 87187142476238629 209595966461775258)) (.seq (.w4 291819188787283330 121389917081377906 87194147827030602 122942749505814782) (.w4 26814200412048874 6975433004744766 115199400410812242 140954510953481666))) (.seq (.seq (.w4 248475804720108790 179374183277468606 37761738062369778 212268262556742) (.w4 239187160404133250 236794657532744918 125332211778264946 248475040113823158)) (.seq (.w4 218501339611469046 51722609754967242 270045538438813062 24285014297346721) (.seq (.w4 122514644353875970 291824621846994426 2183451912900214 6975433004752854) (.w4 179376429470384890 52710207443504550 248475040135974778 218501339611469046)))))) (.seq (.seq (.seq (.seq (.w4 51722609727966410 179655705528046982 4998794451261351 130255988133403210) (.w4 65798987027383222 280282584274108418 190916259415793786 140954068701615406)) (.seq (.w4 249883235355792370 240705196239818166 6411306168554854 9077570146599834) (.w4 4996887366926590 85642358826405746 112808323418885530 98449642060975594))) (.seq (.seq (.w4 8796245707883155 240766930946818526 24285014297346721 25403574286352386) (.w4 130253252123493114 259451580571518798 135461024397992038 51865279951607718)) (.seq (.w4 248478424503356854 249883428646622598 140954072985704514 218778034226140146) (.seq (.w4 126001738221428786 126883227653439686 295200650751975634 179376597077008570) (.w4 125722784293261222 295663300360478886 240732197533844145 39055471223836134))))) (.seq (.seq (.seq (.w4 126456505314380986 237357289660943866 51870790334742722 98448632796878074) (.w4 294783678249108926 179517334514506646 295798840986505126 294922366907390353)) (.seq (.w4 256502265177768058 51581107722848186 86773515912941130 179655705462376566) (.w4 186410628109503846 188805098149449314 185990700628645114 258572075619390878))) (.seq (.seq (.w4 70375197316846 17950233849561214 2887242492085334 125749012423836554) (.w4 295627012338028086 213008205174736722 52709876730893298 213050042659444810)) (.seq (.w4 92396267835295681 4017862663015742 128845301860473170 19352050242391542) (.seq (.w4 79872448099582710 74668425285668242 277606991549368890 72834079075665338) (.w4 238341142043756562 29491055784299898 199988974 0))))))))
def a4 : List (Nat × Nat) := [(1619,2475554238293273595807649409722627709047226375),(474,6526946311724365191215648643243574829577743918509755310235961838885977625602201665550),(2070,53590464533424517928408676451107251297734210739265522177968689073197381082469834902724615),(2005,31334460341060014330055533670465184293143682291809154092000262420651467553448177604730905),(1554,1544930625335656489839553550587465995598133057600618774559),(374,852704586665294456732866486643835984279003849172811642908323304718367),(2078,314471227685137859986541723655),(470,171142518501259859958248232396426289326978598589469643453671661574),(619,25944475379148939764396208295246926997752268398604),(164,208991785037639890423855800949517447059521730850211442768600047628),(1710,47135167409065703577522606823326060298205984399372),(2100,57224036138697459216839834851538039379329422128327499158006527705116815122439),(1513,12756505310515884856986995317670624410103898088070350534623263),(2095,956031963245963957267147845287359340950608907945518468941114674088351789198966790),(1525,16675769111070572537915637007938842723948673928564021922996802934106622631582134157010546570579188589548735663523907610480081220847269142226596408688651)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 21463328315088061 294915409006755882 295904278042315170 2462994207015110) (.w4 127868570429752202 188945848680910326 65938221447058678 128849077048510294)) (.seq (.w4 99997565584741542 218496559335279606 140954068788252034 194714066905928690) (.w4 52748050557898090 199354830537426289 254101692016827482 265509056457674066))) (.seq (.seq (.w4 49750863200722098 351845907759326 32863202141077518 292530619850884190) (.w4 119421237267340138 192042159226690502 48738141212315562 26819478857387506)) (.seq (.w4 137998813233087770 225116998007067926 70300035519682498 125332211778260350) (.w4 35682435955234130 115195590644404090 123503436059708574 218500888645276766)))) (.seq (.seq (.seq (.w4 70718993237219 272545999551796266 139408266885140234 130256224279662506) (.w4 21991575924835210 19351771888287762 67065156393180702 18087041508118254)) (.seq (.w4 233420879005552006 121667689684606330 190916233605092330 179655709769012538) (.w4 22064477537373814 139119718091135345 76071973485350638 74386950351424902))) (.seq (.seq (.w4 78157781598966 213997460809515634 121528966581651890 250166359600732226) (.w4 141095188441929014 31881016216982514 11476858083839514 257338628623237122)) (.seq (.w4 137993779620945474 75368487757618210 200064629724743106 99997565543976374) (.seq (.w4 127016925534817270 65515304492534518 120687870404005218 120829076021513638) (.w4 119421357563125810 52707888215953322 94371075536822154 51300397250844386)))))) (.seq (.seq (.seq (.seq (.w4 230042157145720858 136446612069615194 289007054419854778 6966507949596026) (.w4 179378856259423582 183457258339635110 191052839334907202 179655709769012530)) (.seq (.w4 70302084259056298 85959297271531642 114737984474652705 98030887013387506) (.w4 99715514934433338 194716983249406586 37374574660390378 172619775929681042))) (.seq (.seq (.w4 170086565563536194 198234097593029474 117873666051608434 252980911849280178) (.w4 106613756332675742 115196900647310038 185286605163008650 206117789235217858)) (.seq (.w4 163893836898438278 161219730127262238 158686378025095634 156715988761908514) (.w4 154464120226255186 152493735257903386 150523358879617250 148130739970838690)))) (.seq (.seq (.seq (.w4 146019613219033186 183316821463466838 230177972631701890 4996423550308134) (.w4 265501355803345126 13440943414641870 6966507947233106 292531423053942110)) (.seq (.w4 139408881060349530 179516140536533862 124626729021804454 218780250429264030) (.w4 191900588514679750 194716175781139866 143908490762326058 190919072397332466))) (.seq (.seq (.w4 141656613636739042 183459057926737842 127017591259206018 141090674376122534) (.w4 142400003790931418 235808571686849729 94367915565324942 117307748218768874)) (.seq (.w4 121529151281729507 121817086056894459 494851133604330 8937116240117762) (.seq (.w4 39054736972259326 184018477374050058 72981035851652130 34834828411735286) (.w4 206117789128000962 188805111050475062 117311734037159806 130256889932614426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294074858215901006 179373642111585950 289995537024617894 284080319075653706) (.w4 141095188441929014 142392496188098010 278736576611686025 186973247461329362)) (.seq (.w4 86772257407177918 75366623790565494 72978493056289646 206111634497670346) (.w4 218500888645276766 4294003086497219 131243250800335090 255090466660359862))) (.seq (.seq (.w4 129695078176591538 11439287954244490 272397750165636478 276623538588554278) (.w4 291399677828865778 143063485976873754 122937879179890174 191052839213143134)) (.seq (.w4 143100323942438194 115196900640758601 51867418957386946 296469809436235202) (.w4 126877545205008758 57210963962429638 179376596964548238 183455119446054298)))) (.seq (.seq (.seq (.w4 106649314458408270 289012165474323701 289042668384359518 262264771263797645) (.w4 17241375269133310 774062662549894 9640794977796110 25409415225999626)) (.seq (.w4 2753200856440446 88743492708533334 125470758759374938 143068631364602838) (.w4 142357986020362066 55667507241354466 52711788111925162 218503800564291658))) (.seq (.seq (.w4 290030257526349706 246649567432744701 23433562869927618 49609971110445738) (.w4 133208850961995626 179093923843213726 209352784393079570 98588614243321282)) (.seq (.w4 218501403979357078 219873818908364510 16818948092133378 17952896740822730) (.seq (.w4 177966404689002570 65660491672916954 132789911266591826 25547653220566491) (.w4 240036472986338574 77062478894796490 218780477999089194 194714066918376858)))))) (.seq (.seq (.seq (.seq (.w4 218502533603202022 71285215107024670 52426795372185026 140952505336137166) (.w4 295482443643032562 213118419539396426 778138676168030 217791798055869770)) (.seq (.w4 121810634975151990 132786599868832482 240033754336533022 211602634290695882) (.w4 115905557355629406 107737255422528730 133912907932306926 130958236608700622))) (.seq (.seq (.w4 179093910869446018 99718182128260062 75507619063733142 116884659576047130) (.w4 51300607702533570 52285576862827950 179655705414669702 122798944503699322)) (.seq (.w4 31883275374990327 30756628054347178 17381081959957326 26106887857045982) (.w4 133216886927071166 122935383669416022 179094026818098138 58060882114710966)))) (.seq (.seq (.seq (.w4 128147399513146818 120548112132018086 49469966993690338 125186496278102494) (.w4 122513175469294330 237357826536970798 118158117558225646 178811069940436702)) (.seq (.w4 188806923560227814 115200302350537978 128147399513146818 30792778933407654) (.w4 8515376141238541 126179604385693766 34980565177139398 133915540718292682))) (.seq (.seq (.w4 88738579256122870 30754970269326890 95493952986090850 99714093462264990) (.w4 193873473022397878 182472606965239354 289995025909224418 179655705559898178)) (.seq (.w4 122513900512578982 180499992982652546 47927851628822898 492591946727558) (.seq (.w4 279153811058131866 191902937891150898 179516140510713146 64109694902274802) (.w4 249605582917275122 242142566240946962 225019418 0))))))))
def a5 : List (Nat × Nat) := [(1812,12756002587618332238648518806238917098637018115947064241389593),(406,344185718522375999603467345949),(801,23112604133773652521196483230574025188086679429210),(1022,1059748006708782420438331564172),(1392,191585146768091544677141147009771949154547691848745099),(2053,348491518001455494213293562808797802807435),(1277,12175328519692063694858),(2060,21376970561586989055144924310832337700686332952607),(1716,6224093131017988880174222871236693841708249187255297656573596597858050864535898280506700273824731391210110547569728316921414325536653319)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 206675349074415341 210054577580739562 109430679439475802 140954510953481666) (.w4 138986939231704050 139266412897048382 17522661303425747 42714530167063794)) (.seq (.w4 61298557207118194 61330494682369906 219902830213923293 26811880977400234) (.w4 102531024862747319 248475078767484670 130219232836262846 61294863469059042))) (.seq (.seq (.w4 286752720794881874 2604839907957966 76916913720332014 238624665801133446) (.w4 250586708129158994 54961135368211954 99714093427656478 95915873274891702)) (.seq (.w4 138984186299750206 218502576515780254 122939678735409034 81278700974743602) (.w4 23996332450712022 92260542652547790 233311791174583746 279153188372028645)))) (.seq (.seq (.seq (.w4 26811881170865790 119560716293836322 72975533960927922 189084520062977458) (.w4 273102674601645306 140955262705145662 121528824974742514 273138924348180598)) (.seq (.w4 88594981229628997 277610960103736014 72834074819233798 109286016272894542) (.w4 26816253406287102 95915873419205706 129130594908313146 179376597099943078))) (.seq (.seq (.w4 121528824978412526 273138924348180598 140389598262270873 25299567205097042) (.w4 125614163411804081 246646646735701934 19355517193487678 228628554510175582)) (.seq (.w4 16396641117739406 25544315881455690 135745192341603598 240458865943842706) (.seq (.w4 103091823045188322 51301629916284442 98592368172664258 209348592376679186) (.w4 179517334514506646 69209663668293542 120260563922649261 15136313193202346)))))) (.seq (.seq (.seq (.seq (.w4 128708352305464058 85078446869386866 242142622028991898 51582241595923402) (.w4 254806401811811362 95915873298618098 129411958215480890 218497061821288022)) (.seq (.w4 190775496065094638 493107355523254 33425344655066022 25264382792237058) (.w4 253961796317414074 289991465381467470 77202098372452234 25266663510314282))) (.seq (.seq (.w4 61300026223429450 118573689984942799 201438118464917046 235242855669763462) (.w4 211602956356750762 88738106913259534 32865491561815706 51869514750954354)) (.seq (.w4 185847622299880178 218500867220506046 65659520974787562 61299845840313242) (.w4 633685100303694 273105023924246622 47781121654104118 262686983746289994)))) (.seq (.seq (.seq (.w4 128705251299235934 128288278801353074 35678338679380706 65659516572077666) (.w4 54819203897564058 77200819624150458 194715991125329614 129129920567908418)) (.seq (.w4 25306233193438874 88741581409550625 52146067695143706 206676358268783182) (.w4 118574261059520658 185990279666013754 65659980608511642 61299845840313242))) (.seq (.seq (.w4 25544316058377883 496229910381034 38633443619314382 72974159445953106) (.w4 222584088231219090 118575446418851250 288865273297440182 193873473239850570)) (.seq (.w4 179655705462380610 96055030345828170 85078364018673806 18198655941675474) (.seq (.w4 19211128884894050 253961800612512234 69213516253698230 23714621167174325) (.w4 7536153873154478 128705251316008878 129556187630083666 203443338829826842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95212370579883098 215402640868838018 261566384065676722 129414230244133866) (.w4 185145841904324182 96055687320638602 218503362476705322 194715793537437058)) (.seq (.w4 284087470256883530 19352118943909582 82121074055253806 91131799350348246) (.w4 125609743838419602 291684296704597042 211460593747330 140393463647372558))) (.seq (.seq (.w4 138281177344442574 76218204100167686 65657790138748286 179659321659686994) (.w4 634326103917263 23723168130733386 261601280441255182 23010594397815353)) (.seq (.w4 136726996110475634 119979213607079822 121810635028634954 187962094939211530) (.w4 250585806101482334 28366586231065590 25551673124651338 39199610319077802)))) (.seq (.seq (.seq (.w4 25269768777441346 179373813709471802 185852265308294566 248475044408790454) (.w4 218501339611600118 54959945646278682 240454278844714234 65655616766544754)) (.seq (.w4 51159642589830042 284084102902257030 49477165353771058 228631848862548446) (.w4 250583555454469210 135745420214996466 272826946372308294 285210775996801042))) (.seq (.seq (.w4 25264073613838478 92959192194289554 64108230291818474 51300414448797298) (.w4 51159672712529346 218500867220506046 248614776963272614 259451430505881650)) (.seq (.w4 213400555911454362 28360118071400598 45532354906882378 7251934383643762) (.seq (.w4 216106117893130286 86626129771302474 122939670127386678 200204847649851210) (.w4 2891786629354662 221456301654769722 45536559848555510 88738522508919546)))))) (.seq (.seq (.seq (.seq (.w4 49618780186282778 256212604004139814 128711753879454122 128288278801353074) (.w4 2885180811844322 122939670217690614 186412286094018378 21603849804942942)) (.seq (.w4 128423132091056678 233698501511544838 68756742082200246 205415050848046450) (.w4 14989322071377166 273105024124649678 128285272330803882 55522676695308942))) (.seq (.seq (.w4 58482634810395982 54819676310145610 113367601023485722 75226753857030802) (.w4 51583122076141538 212868786281973170 206678763524396286 118574261059520658)) (.seq (.w4 186410744079652410 184723599373309094 65662450252847794 121674226676997018) (.seq (.w4 194715797796626314 99720126607630386 248475637110737898 218502576515519878) (.w4 248614777057091227 140957264036437658 8903517940552690 2885378597913982))))) (.seq (.seq (.seq (.w4 26115198845124802 127019717158174790 206679412110724486 51724795852688422) (.w4 209348081317252074 139263986188360598 140954068727176126 206711864773776370)) (.seq (.w4 50316437450067853 248652237682839026 99715798530596341 65935665887355087) (.w4 202176989129021646 134765162514814818 135742104251597034 6970725561344054))) (.seq (.seq (.w4 352202384547634 32721738813343046 253961976819154946 191902358119456542) (.w4 122939674476221746 92261006496697698 12318810198576378 109430000827039814)) (.seq (.w4 140954510953481666 218501339611337714 61300026223433458 8515414888324747) (.seq (.w4 74588557877302 6825856473178226 12314605649206478 120545341877849634) (.w4 140245974676868534 275108188159940614 0 0))))))))
def a6 : List (Nat × Nat) := [(1716,849334593331900626758533299314288895552400036259905746048396717948935),(1709,1557144186893362354853128929703347017030881620936970297350),(1940,1094414559713287560784730366106),(1858,134122984570720583667157566553196750305171642450895140665950322694),(2052,157162057658815157565797989252368999212565007272458159422596825094),(1958,189338453063857427401487737709887553413892899733045312),(435,1434584210149544872671209712646247445276092760059252301852),(1468,849334593331900626758533299331987566803058978191120447210379832188957),(1954,4564260246033788267502963664072335236857114886853239620675631908643112996911140249999992082898948)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140954511161492925 218501339611337714 61300026223433458 197809514278723211) (.w4 204002822669536894 47921396149191990 38633834300899338 179375785304071218)) (.seq (.w4 140245691010190774 50180729477046479 24980923511145386 97464693225259714) (.w4 47506511044480910 86201713892458750 121386554227367006 239187160389190306))) (.seq (.seq (.w4 179375965580629194 25685659013155602 120543336155123070 119556709233926102) (.w4 96055352343729858 26814243300641650 216388168410006798 249324218486459430)) (.seq (.w4 8938280252014830 219906601195208854 45531208267402534 179375411565363962) (.w4 25685659036487078 119556709233921938 66080470642267842 103093549758876330)))) (.seq (.seq (.seq (.w4 88742165630060947 259452190550858706 138278230890324174 66078602543044290) (.w4 109430000964668074 189082398354901874 51726698567767286 218500867220510526)) (.seq (.w4 61297483505536934 281800031911354418 167130854817341074 163330865469788790) (.w4 160797504776770062 190352295724519874 156293767706120586 154323378442670410))) (.seq (.seq (.w4 152352993474318614 150241875312840926 148694304104977062 147849904943469254) (.w4 146583310496895718 145175987151639314 172900898694566722 143346644648005634)) (.seq (.w4 2467267724254438 179514504146256222 163753756497875386 146020966163879078) (.seq (.w4 142219585104581942 141375130069701566 258011324653049114 11611824189539214) (.w4 263398419287049290 128704645726805922 204987800558313526 174590165163773262)))))) (.seq (.seq (.seq (.seq (.w4 176701296240300914 240176300081354218 196120741731176034 179375261205990846) (.w4 113368614682432494 109989179735082518 203439383098231670 95919094499969666)) (.seq (.w4 51583315378770582 77198131104779298 218501060438462038 34978941767849138) (.w4 191900588514545246 194716175781139866 34135272876184135 5004283292484506))) (.seq (.seq (.w4 286338196176178754 186412281724472930 190775496004273122 69005292969989454) (.w4 83107765416562038 207239338401536230 99997518305889126 121670258336796142)) (.seq (.w4 194716253099200422 107315262001583270 50850157031131282 51024196487808202) (.w4 774406464800094 280419718287392770 128705216938967282 260299497471287242)))) (.seq (.seq (.seq (.w4 65939351097770054 192041325937624918 179655705472996686 75226251433809138) (.w4 95919094499970286 92818510366181962 52146389885324342 51583315378768938)) (.seq (.w4 77198131104779298 284087470217825878 218500892945356022 120547347581043682) (.w4 70060479515657934 207238466382399349 203579042727136626 8907859954306434))) (.seq (.seq (.w4 2892688630023550 6829446937117022 230465245953165579 8938280252014830) (.w4 120547132879470742 275746958166787042 23721025084916150 11470846209099130)) (.seq (.w4 25685981261398018 203580520052362826 123784606138568290 140954072913873746) (.seq (.w4 185990533130030502 107315262001581662 259449768090996310 43137591832843250) (.w4 125194278780213094 29484544725682498 34136741563532714 9640520100544554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 26108000246235390 122373945782111806 185003107194967018 129409188015707278) (.w4 128254070352838718 1343901822420994 70414082442054 230461565160456446)) (.seq (.w4 66080088531861586 2181639470386538 103233964988374222 72833323205987038) (.w4 52145303237495126 109286003387729338 188945848637527970 95914954136294646))) (.seq (.seq (.w4 129130594974895402 206681396336596146 179375411699193922 120550508737793382) (.w4 2889002427975374 28640446322778210 492600652535162 23715020577768362)) (.seq (.w4 6974423712858538 135745527349059778 216387708894515094 95493725300267566) (.w4 188941661076262090 123500189107819766 271702717353887166 218500867220510526)))) (.seq (.seq (.seq (.w4 122939678735406058 6374761295711722 8240498208736590 65939243592646798) (.w4 2748154175753578 245806495426742830 88462365585772094 188801696528272738)) (.seq (.w4 185990700628645114 190775496087246238 292531272918925547 275388293107221242) (.w4 216105950381542233 118153075084823002 261285506021630139 275361638384601506))) (.seq (.seq (.w4 120548326987599342 54822940508622314 86770727329566282 207658625812439239) (.w4 4720282912228162 36663273247939774 8937116125954062 40500895375889386)) (.seq (.w4 180918502989830841 206398138982538430 295200796711650430 99996693561282022) (.seq (.w4 210195340957122630 66078263231450614 128704645892738410 190775491767632106) (.w4 120687874662534530 107318023667387814 224970440760038650 54819474431872286)))))) (.seq (.seq (.seq (.seq (.w4 109284233920448722 109989179735083594 222157469049490294 185990700628380326) (.w4 209350954764539294 206678484306828954 8277177485559502 1485644247531557)) (.seq (.w4 8514706100649986 123638671759183350 277610960103741102 213294022421060426) (.w4 122373945782110582 118152800226186218 188802267821315210 185990700628645114))) (.seq (.seq (.w4 6825834960721310 8514620201279543 125749321657818234 86768434893887150) (.w4 242006853852532122 120689064318272250 186410409068399970 114913832307856630)) (.seq (.w4 1310565366825154 179369974247129926 180924652550327654 258886611985439418) (.seq (.w4 295200796711649706 231871426718141770 99997672767424338 128713175627538618) (.w4 259449626361405494 58479576959615210 54819676330461770 95212370577000470))))) (.seq (.seq (.seq (.w4 92817964934040194 109989690829505978 188806120444070946 200202004305610898) (.w4 118155510411365974 61294855010721434 179516140597614658 289995537010724774)) (.seq (.w4 94367529142486735 51581855184128658 194716253033663518 188802666095809630) (.w4 206711113296057586 136446783893997317 134481406839292274 135459834810795450))) (.seq (.seq (.w4 12458177673234570 231872590757430170 98592720420413562 185847622294899474) (.w4 250166827806036970 179655709769012538 138981196871043730 131661782428223022)) (.seq (.w4 11893612703029055 222195136073373498 136444997152217849 184015303484441546) (.seq (.w4 94682204057308578 122516147638699781 39199408492714746 203155600791277430) (.w4 28218907978957594 8268329588818766 0 0))))))))
def a7 : List (Nat × Nat) := [(234,6389273498796846113451630112784415),(1446,874559116833667960941731464298106324574240301521783404864917243431957379194863728),(578,1416267480233520168330504067178481761344651275),(1956,36224039033432224254735808661490475015),(2097,129364397782697048079179916),(287,528065758611663171307197239583427016429667028794226001631371699323834415217491976),(1839,699643477884762120956747997644033175420939),(435,175120142840520614339747279375762627597179291999420447),(676,82583198170592171470651771215548629131),(1468,5530933298427142746017652496785052375668621408),(1487,3551858469655387549481903150634846546325543459001539671817216345980328080657359257617),(1578,2819569386185851242140643054682119),(672,763350759957776047522739463431289831317918952703719370886426403682341083897241626),(1445,11375358680655374813513104324557583599137889145102733551466513804929900572),(58,395892022670403951768477140781528222912528052356464647)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203437488976758101 130255434054306618 34692879860695394 185288482125712774) (.w4 61012628400966978 118294104654810782 141094806179224650 51583199452271602)) (.seq (.w4 206111634451535414 94687083264676958 253966997554791365 32441032629617434) (.w4 70383804285730 42720908013667670 123782359857172262 200204873487686342))) (.seq (.seq (.w4 51863721070103170 194716253126858466 192042159159972958 139122840620172998) (.w4 250587352419077410 55664603753420530 138986939242321986 141094806179225650)) (.seq (.w4 209386448338093774 254384008824160477 122655269327969330 254664487440555094) (.w4 191056614573015162 179655709769012530 184021340916780438 203440203482602202)))) (.seq (.seq (.seq (.w4 131661782354434810 85500417735888370 137293583936849538 49335205054185842) (.w4 47500356166418438 12455566340986518 134476235712954590 186551258180815554)) (.seq (.w4 185286669589486482 70583125412087342 138981879800466930 139260803604225098) (.w4 51583199452398582 240171098770970166 183457606099078302 123504793402283422))) (.seq (.seq (.w4 122375264123690046 119421241526654286 122654990091916266 121673943389769094) (.w4 239048209591867195 30053838241857638 494086611338086 210615100919971842)) (.seq (.w4 189932600076082246 121528017516959290 51864064473636410 182050046675584442) (.seq (.w4 254386779068367862 194575056049084222 191054784892966302 141095192737813810) (.w4 70583585013961714 139404315596883654 206676611699383250 61292874927639186)))))) (.seq (.seq (.seq (.seq (.w4 138986939242321986 76499154131460146 2610031478936670 289993836290576138) (.w4 273004212485820062 188519633138158473 54115924552779350 131665862697881114)) (.seq (.w4 138981196871043730 61299845622079538 188802666261354562 49477113844569330) (.w4 122655918942522850 109008196343107014 200347938828125938 107034328178034158))) (.seq (.seq (.w4 51863330024655198 104078540359404314 200204830558327970 119421701123802734) (.w4 141095188441929014 95915873315394546 70583585087751726 62594993070868166)) (.seq (.w4 33847565905894685 774071242522778 4855587466838022 121812430265450622) (.w4 250166359718697598 141095188441929014 107315240546014194 130256421732682406)))) (.seq (.seq (.seq (.w4 121816068102717595 122654643168808346 77444940502126 272117890162952858) (.w4 187113666932704706 5424503068235030 118294113257331786 62561647065631554)) (.seq (.w4 65374506932047478 61018031403632454 179373642111584214 55669311130244078) (.w4 192042159226557750 139265227310436266 138981544752778910 208475736053719090))) (.seq (.seq (.w4 17527325596517726 2611415293302366 121812430101348782 141094806243318398) (.w4 95915873315394546 119842221240682030 253961856634625095 201928585383969742)) (.seq (.w4 122514665933970569 253964472306308670 211460771747550 88177622229915242) (.seq (.w4 239049317737760250 104079150244758978 200204830538011810 55665321105627202) (.w4 254811079033034038 179655709864563694 239078626803651562 239049034447392281))))))) (.seq (.seq (.seq (.seq (.seq (.w4 139404727816101898 206676835141487906 95915873315393398 284080319174872942) (.w4 239082019762538190 201888801260772401 29907564561892374 11611205714247694)) (.seq (.w4 283662079399761962 218496718237144342 194713998241240042 192042159226557750) (.w4 49477530430311078 254806040894577750 5422647596356886 29910549767195938))) (.seq (.seq (.w4 239046311261964098 107315240670531410 139263762798938790 194715793537439810) (.w4 284080319016017970 192042159226557750 273001025620086698 91411294455401013)) (.seq (.w4 253932909554108482 212096462816218 201465845581283330 127297137896918406) (.w4 179373685039762090 5454774001014094 84375592678787397 194716253123839426)))) (.seq (.seq (.seq (.w4 230601494085864854 183455067817970418 210053753190519891 65656192326243422) (.w4 225783698157012678 261704153719179526 77900770428784254 292524443700887906)) (.seq (.w4 102250069615905658 99715519361261418 127302639642413690 179376596850647026) (.w4 55665321095139238 179655709769012538 140247061154565526 294215861982004934))) (.seq (.seq (.w4 272964385258145486 91796193479827338 75226697982085686 121808835259207414) (.w4 2604023826812542 123080897218285090 55667159301688706 20025490168023506)) (.seq (.w4 25967370136257166 58619219169185526 63263762385276242 51581889417119850) (.seq (.w4 121674634730605218 59746191671398054 69879317680818090 51581880816437018) (.w4 91834022293998150 131943399060867362 234680253802383011 220746868790203402)))))) (.seq (.seq (.seq (.seq (.w4 250166363895300598 179655709768357170 76633384754970698 58620963004157686) (.w4 287741679751990910 38211690544043086 492591946727558 32863202141085818)) (.seq (.w4 253968561066284286 99715519310797674 140109841277061754 250586712362391378) (.w4 85079954211802610 131943399209371334 140954068727173010 119421357629445534))) (.seq (.seq (.w4 179655709769008686 70588180581649814 103899617265393546 248333598333535674) (.w4 5421668286142566 194716983158704086 272969028113729070 137572941483770011)) (.seq (.w4 121812408620747042 201472739212591786 4715124635271866 32723594199367690) (.seq (.w4 246650198659498918 191899334298109642 2607863363732570 179514950864408098) (.w4 140250389803242474 11577787823363314 34698489121408334 200169475375961422))))) (.seq (.seq (.seq (.w4 182896743624542142 140386463094473134 183457258325481538 195133723881837902) (.w4 12459251304043950 123080416223894722 140246911022337810 134723090047634978)) (.seq (.w4 201472691868470342 32862218567746026 123504681788441006 277049805509301498) (.w4 140954068727171006 39201246872929838 195273430578037462 259027727544156234))) (.seq (.seq (.w4 135745063634931626 131943398992453802 127301338416881230 47188203582065322) (.w4 17241804974261438 32721481075327366 15134861544719270 261424168980382994)) (.seq (.w4 195277098584706342 123077865000468554 141095188431311850 135742087091786738) (.seq (.w4 131943398992453802 138278862508596814 221843426366005298 102951046943149202) (.w4 94367529018395482 47786537458963550 219481201891672394 113267300689845882))))))))
def a8 : List (Nat × Nat) := [(1807,3123773356495318471634644587733002),(1445,3855208780549250759198475257689259507594362527862974669116433302215380427701215372580446366179356),(411,149916247450678124403622000),(1809,3825077783049090057366609837246352604130604764010552959413591229880215203986341642257),(1434,705101288258653118381298734966191721766943),(212,918983922886045617971939000615674097600880230247610635852287969667539921142890503),(1939,12656071682749697964765627671991063766229788148250762912456732),(1698,348488692174891115379422886621376144326720),(1492,23204148715955314205422329844943952568561798693010),(1300,191584050474607957510993105571018547402137420220686432),(38,12656071682749697964765626841223566400657367583371350237241372),(1299,18635562143449246051801202381006906245403207892999),(1387,103678840581152133415095657123008204382675882450782989574383853596),(804,9620795657459005651225890047005701667606542045090764750252831440730309568999827544540105016403525887459554746375)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140393420697701521 140954072985704514 179655709769012318 264062169030397842) (.w4 113226597272458322 191193576721553474 113260497523511210 47222952858425741)) (.seq (.w4 13722431292774182 32863202111324170 221908614337336302 29349927497171273) (.w4 253968612545206366 140105563388713122 250586712475111318 25549813509066226))) (.seq (.seq (.w4 65663017073312858 284082900303023962 141095188534203370 5426723558065870) (.w4 132223783112840623 95215218144380746 195276883692293098 289996262947094682)) (.seq (.w4 55667159301688642 47049836910151374 238621590601138918 185847622393469802) (.w4 139260812208314434 121245911194180223 76494701398524254 140952307713253418)))) (.seq (.seq (.seq (.w4 141095166967094214 289745458207069170 289708916532380985 200059913865726046) (.w4 4293066817215102 139408258520383490 179376236185328594 183457258339636206)) (.seq (.w4 139260812194287530 95915873315397198 284080319174872942 87442007108159182) (.w4 74383501437110262 269586402086295378 120400932075143502 240176274419286946))) (.seq (.seq (.w4 84374815171872346 51866018694366714 104079150244760346 200204830558327970) (.w4 194715789188728430 190916233483326558 120547141433496910 138981196871043730)) (.seq (.w4 70583585087751726 184016299759012299 72974722242912286 135461900638947990) (.seq (.w4 26110968108746178 245241178947128730 38633890327233850 254813943854727170) (.w4 101404970409856882 120825824667048914 179516140398780458 183457258339635110)))))) (.seq (.seq (.seq (.seq (.w4 34978748513457466 107315240670531446 55670526554081958 289749972145348490) (.w4 71547756938553 254806041124741130 179373762400554874 34978748513457134)) (.seq (.w4 29874223903867610 137995798321892714 95915873315397674 289996262822580078) (.w4 55667159301688642 289751634505172686 96057220611906753 5004282300829098))) (.seq (.seq (.w4 103055939724050778 111118283737205870 29909690617240398 202170937681317774) (.w4 71689490859322 179516140570353594 191901396023579742 140245974612774826)) (.seq (.w4 117026569583495891 224552377376250302 107737599125031770 188664369224683414) (.seq (.w4 122940864269063314 120543357606761882 47076692046551887 250587382483853242) (.w4 39198081533021682 284087586115879654 141093633653150698 34982107213792974))))) (.seq (.seq (.seq (.w4 293833021672984466 47082859622242509 47499815247741154 57209791436358862) (.w4 179516140570353594 141095188442061766 130538300417053682 117026569583495627)) (.seq (.w4 269902198320339390 115758639416674165 116744007960303362 102670065852156634) (.w4 269870239426479546 107737599125034634 123080446239379350 65939398094691558))) (.seq (.seq (.w4 293793194232711006 121674226702288854 194716253046378406 284080319137780830) (.w4 179653274475238714 140253748590480738 2470848788144178 123077865000468830)) (.seq (.w4 97461889923320267 97500175016985338 115900244482264321 224552377299442110) (.seq (.w4 99996693668105050 188943052512627702 218503272343344370 55667275315613094) (.w4 141093612093246818 47044197586506738 288582222056064326 140393420697706426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179516140450028498 25685659091537834 43137591828647826 775531554735414) (.w4 9644287055693078 204007908131804174 127301041801862374 88175723745576786)) (.seq (.w4 138275366147132114 284082900212719774 190918037429231666 272965841247997866) (.w4 57217538484838442 211671051083378 70723082977814 122656421453700590))) (.seq (.seq (.w4 121528966790586266 75508928888905102 123781672631077454 120825150337125274) (.w4 248337605538029438 107314690749172758 289717085634103974 179373642111589966)) (.seq (.w4 55670526605987750 191901391673565066 273001025620086698 123077865140719137) (.w4 183453319934058378 99718799666286446 115196776035715930 188947132829730234)))) (.seq (.seq (.seq (.w4 98735888877688054 194576245649115558 138981875546789278 203155627667660563) (.w4 280279633650981886 212014644397074 4011149418758146 123077865000468830)) (.seq (.w4 119421357490639850 179655709768096710 12323361972912206 140387996384693794) (.w4 70588670391820522 194715789278906834 179655709769012318 296326924443393606))) (.seq (.seq (.w4 61299716844101514 272969208574709022 288582681851502527 179516140358016090) (.w4 179655709769143630 67204588168846971 74382024002439298 116750394615205086)) (.seq (.w4 67767400683866774 230601495150265786 107737598992916214 285912427654877078) (.seq (.w4 231169646298600698 121674226895884050 194716253046378406 191200547374044254) (.w4 138981875543248810 61299506528456358 115059001228763186 86773168029632606)))))) (.seq (.seq (.seq (.seq (.w4 265083201927448694 218498706802547114 250166484222809498 191901391673558574) (.w4 127300664009756586 107034328315894187 135742491018333386 195985351396623810)) (.seq (.w4 289013479817025250 179376596927973334 191901164043703706 296502309384949674) (.w4 141094806065324153 112387398386291698 40468639022287598 278734132719717862))) (.seq (.seq (.w4 51581352556825846 283659412296113190 99996693668107914 6974226008050678) (.w4 2469960806109018 66078263093563006 279860522402385258 121674226749345054)) (.seq (.w4 194716253046379498 55669311119761458 192042159226560394 272965841247997866) (.seq (.w4 191903328798286055 352296853346731 136445134559052426 67204515257061102) (.w4 74104796755462282 179655705408636994 20865031768575514 21751696519136470))))) (.seq (.seq (.seq (.w4 352005029436594 255231624883929090 22873585004518942 122373400107882922) (.w4 191058774857946090 141095188442191154 22909001344685042 32581452263267377)) (.seq (.w4 11614581558543030 15135922190093494 22874053298554142 139404616182990658) (.w4 191054823543869086 179655709769012530 22908713569160682 55664376097216613))) (.seq (.seq (.w4 16396512268681363 131378958875558582 122514622870781958 217654019935109450) (.w4 242006827906040238 129689674981117594 65939359560961682 179370626902591306)) (.seq (.w4 55669311130242406 141095188441929014 107315936317740018 122654989939477866) (.seq (.w4 194006986399620574 70580849184800778 2748592474885470 135468235698805782) (.w4 119421232918630266 209105029207361070 0 0))))))))
def a9 : List (Nat × Nat) := [(1576,3780319337047021036561679580725133125261541410),(212,47136104165596593927384090404669275530683272577032),(1917,348491517697169828022848078388526878670987),(1939,188590164225544005107367376780695905390918078396907551),(1988,12706325283262015959828276145465707548048012463799508134330432),(1950,30907370471405428832612374045882834973),(1797,344185718522312924469605408794),(699,5192928284428202944723100555239614),(2105,179610698165782937577923937168487062518152028852863007),(1642,209635041830148728445865081246515019726855),(36,129968417871567402573357195),(162,10495539635190073102925708943699581617903506140880746449230329518193870974007488742773993274676796107093847919980275222962204),(1485,29394486120545583913067243150142481037914597422970258101137939540319610220309835891597156063125938180)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120544933856220981 4996183231338295 57213759840657182 250166484172742290) (.w4 141095188441929014 49469576165954546 2463118849809082 127723503499546246)) (.seq (.w4 89867593019360542 242001605296982426 209067555500392594 124344815831027042) (.w4 54961457452489738 75507305406205130 195698529180650062 186972929505693118))) (.seq (.seq (.w4 189933897216365730 57917163874096366 107319376558495474 125335776543967910) (.w4 191056966744350286 61296774800016942 179516149187549250 61335210512289126)) (.seq (.w4 128145101729373829 61297629491564238 233949741137076274 72974052091955322) (.w4 92958689507477278 30436353436485042 123638882349154314 123779705699245106)))) (.seq (.seq (.seq (.w4 264656853323809650 257907024462938546 191338093816905794 29203125499925826) (.w4 47781332109198418 252695253656213098 29203125499925822 273001025741462734)) (.seq (.w4 100986236912737793 116040350622327015 239895379120562406 135461496898916178) (.w4 284086160309689990 259456373778091366 103092166707189062 51865331535120102))) (.seq (.seq (.w4 52146205331490238 140956074453960134 249886078781690866 236194982400822942) (.w4 256353337221645478 118713164533796322 3167557886480250 125612458263514986)) (.seq (.w4 39483808423516575 123643460811429678 102535131003819262 96334873243227982) (.seq (.w4 61293317338236470 191338093914426754 51159642562172226 138843380102136638) (.w4 56087035243464730 237214615071689402 193867477248445130 218500433328675638)))))) (.seq (.seq (.seq (.seq (.w4 267864421880634302 82689920933103174 44262955992157530 164316062249063014) (.w4 162908412484718926 161501076254560618 160094710687273366 158827124102861222)) (.seq (.w4 158264221423047114 156575405891719666 155590286421725722 154605184131732034) (.w4 153620073252065914 152634953782203042 151790554621088454 150664697663132390))) (.seq (.seq (.w4 149257374318007058 148131517359395650 147005651811373922 163753417219577318) (.w4 222722729822720054 196828569501242090 148973760534616462 125187419717046638)) (.seq (.w4 10485258571812282 1345168759917918 13722431276647486 166704557832208434) (.w4 31038700036627506 134475625785001130 17944573078867482 15277879670672774)))) (.seq (.seq (.seq (.w4 2330039255630946 189933364592317234 179378598463080934 149678001949053934) (.w4 31601409616974210 103092166580836554 69455743761058786 104358408883865910)) (.seq (.w4 51583152126625234 29208687602501046 52146205331491466 145599599868577222) (.w4 143204781845188634 141515871853154258 131667662211977138 100420031329535058))) (.seq (.seq (.w4 119141325601050482 249885326940505538 138843380102139814 94964911902888946) (.w4 2043822579980273 185461062383766194 214554917325570633 89302126120075898)) (.seq (.w4 214593649469099422 134474676605098305 57496841057148122 243550022566354350) (.seq (.w4 217798322121676754 270292056657171862 191479192082650090 61858337476903810) (.w4 122515641010687334 76351751950502314 73964981516734110 194430581987543086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42714444217649990 76357227896966950 125609396038206990 119841555614337830) (.w4 1900800084711931 2323227477744690 185428781417438342 94931647334514894)) (.seq (.w4 284080911825177382 223280989674083306 191622008195186778 64107697687826282) (.w4 96618182094949234 51722609774890142 51159642619315846 52004093323188822))) (.seq (.seq (.w4 179655705523590534 38921541448179762 4292606207692662 89163286989311366) (.w4 123781681388395638 75509375597484502 51722609759947634 52004093323188822)) (.seq (.w4 188805110984510247 135465585716038022 89160916184012326 100420031414738074) (.w4 31599249237282178 119136588210700378 52427899178780098 2044943487534542)))) (.seq (.seq (.seq (.w4 138843380102139418 27654973585069042 45675965760478446 230743323574862262) (.w4 2048564278920290 65517177089493682 38916207007827730 179519335992201078)) (.seq (.w4 191479192143727974 259450450991711106 56092739019019590 193867468658248378) (.w4 131665403013438398 123782054928222295 103093335035680206 125328311829203762))) (.seq (.seq (.w4 15271419828541855 32866337472453682 31314106248527878 263115565715489862) (.w4 102534971913995366 230742692262645626 179516140597610894 3167557886348646)) (.seq (.w4 179657251725181758 100841556740214634 237214615071689402 218496537710627530) (.seq (.w4 200594058576075710 54537496924854950 123781681448688054 247072832078419406) (.w4 103092514529938818 51863939917744946 52146205331490238 218502430537745862)))))) (.seq (.seq (.seq (.seq (.w4 259838317796727742 38492173393265998 139408193866636598 260579670958083334) (.w4 245098019072319370 191336917061539206 259450450991711106 289993831908709702)) (.seq (.w4 260614662073813750 243409263639071521 100841556565760470 56685848151655874) (.w4 183172111098905961 49895573774469066 496298520150022 223844150142239610))) (.seq (.seq (.w4 252695253448072502 125611788411277178 284082333324609098 75506553886544878) (.w4 52146205331491838 98734016246252998 120682492953561174 96617250065811002)) (.seq (.w4 249885326940505538 65517177039294374 191622008290614510 183210508262379370) (.seq (.w4 123781681280391433 121670692078557958 51722609759947634 52004093323188822) (.w4 259840117382125634 38492173393265998 139408193866636598 135462497676889350))))) (.seq (.seq (.seq (.w4 4292607324914174 183174052549033986 127017290579902522 98735300325738310) (.w4 179378598422972502 31601405372075366 191622008195186778 96617997570477930)) (.seq (.w4 249885326940505538 253927905971212198 71315814679538 212027539784570) (.w4 257909339441534026 179516140369282018 3167557886481726 254496516526244670))) (.seq (.seq (.w4 123639058222875982 139407412381031734 31599249237286314 191622008195186778) (.w4 231553943819588594 116041604827387354 51865331534072294 31000098028062142)) (.seq (.w4 216683276731490 191338093890706606 2182322304652610 182751449244933295) (.seq (.w4 258327454515662010 102390300418577602 29208872314934254 116292285982906966) (.w4 192640315090865638 0 0 0))))))))
def a10 : List (Nat × Nat) := [(2060,2609493476756224249895620643335578958866939935),(435,7849797656602415740459824482328721),(1953,197473403762306432968284783790934839591316726267054458783089811467),(1939,19915257005913078709493478828975738666676339884063),(2105,12866243796347993054315687347114994119349917415806415085336158673874452508),(1524,859430584886091935102449817893877103763902256998273845672102510936084),(713,216712803830914427547815381937816366399834790740240580237857039214701097581718025747810302172644490969099),(1639,2372494682315507962460461815427815743370674975839479906400),(402,2372494682315507962460461815432768108138354300590436368480),(821,87529604441822043716580405588110429573826022903908054724137729100285334306820),(533,98742025553119662368915520923004815496741154344875242185520570396),(1851,280426568192329294189064929772682946519051),(1301,889391355181644111510645679462346955406169410039517190923964329956523796322312204),(620,4315542687433677043287313277333471129425428626),(1835,2297254444803852789008090080735044881243815947),(1847,63167336895792470476431679283057971635294749998661523323160716877048428425446040411422731),(1368,217232213710945845195654260610588338910260380243288052298663829530)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 267330874279269729 215681375748293662 138001042399628086 247070250824567218) (.w4 140954072985706378 223280989674214718 103093725678207066 51722609774889778)) (.seq (.w4 52004093323188822 6825834989951042 191622008410673014 183213875375969266) (.w4 252695253447023789 179657251725181018 27691859712709987 180925542555255025))) (.seq (.seq (.w4 232295108117073358 120548326808686014 255898836340506686 122517560850320762) (.w4 188805110953086730 238064043829690610 8937674560048570 137996794800963586)) (.seq (.w4 139404062152528982 6833720446883170 237215328100220990 103093158801902282) (.w4 52143336099613898 52010419767805362 31602380149556654 193871729395832134)))) (.seq (.seq (.seq (.w4 284085288414678890 140956074440594410 91376107023569906 47469309003893106) (.w4 26817499037762942 227083710760685398 241443315489902350 100841247322998926)) (.seq (.w4 72975203123006322 51863330023087546 51722588239629738 131806574411449754) (.w4 218498887139397514 140956074385809290 272964513060721650 140956074529459974))) (.seq (.seq (.w4 238379603606052046 238343165164326681 123645329016560334 97187389925693750) (.w4 64109072103311954 51300405858863678 51159664079340994 218500867238462910)) (.seq (.w4 140956074385809290 191622008170939266 121813885219738610 92824235627842122) (.seq (.w4 38915124610539086 129412026936138618 3173867188589734 94933283523075278) (.w4 140956074440466314 221734121679197170 84941488808204214 56087185619093450)))))) (.seq (.seq (.seq (.seq (.w4 88455738442188314 51865481769979538 29070153518485146 272961546465248702) (.w4 193873601860142490 191338463046467670 126034327218228910 94929452443963042)) (.seq (.w4 245098019072319370 75092299984998310 242426317500484235 235390770269588706) (.w4 93803887654017682 75507838009412858 51863338813819454 267613912556047786))) (.seq (.seq (.w4 218498887131927942 272998251130985270 269164481857392273 196828443786971506) (.w4 239890590210397646 97186487982555962 92256569786305786 51722614009300426)) (.seq (.w4 218500867197050298 88738815502654262 179657251725181826 128708253728670523) (.seq (.w4 1760384891028530 35543966108811278 264656853323809650 257907024462938546) (.w4 84660902957088834 247488060917746250 185145841851239990 29203915916776622))))) (.seq (.seq (.seq (.w4 191615054857568346 179378259176133954 289995077413180398 75092119517465050) (.w4 186832789012520527 90426162203101947 39479882791721430 99295875101821618)) (.seq (.w4 257904593526917818 51721918178198978 3031772353338574 191338458900530050) (.w4 131804504107191982 272964045956122442 121674226708318682 245098019072450442))) (.seq (.seq (.w4 75092299984998310 70164203067705995 188101415061620854 96343338632285966) (.w4 51159642651166262 96617997370722330 52426795372185026 140952531105940942)) (.seq (.w4 136557114185815026 47503010682439958 227792148265763322 29380151164867582) (.seq (.w4 48069014146193249 70383815164982 212027531527338 39337315794092886) (.w4 225817004553437639 38212704213342734 32862746844794610 128991382250004226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194261442775420310 26955423281776886 198936101362014026 15977353561573122) (.w4 29352289716995062 139826631222035550 62878495238852490 80717143632451673)) (.seq (.w4 47922633282228010 34692879688204298 254811083357492298 242881992041239534) (.w4 63543798590805833 56795808041209666 101543186637458758 29345684285099450))) (.seq (.seq (.w4 241439299700720734 215120908187541394 190775521832410186 66361559185036266) (.w4 118434859336404870 92255650605368762 58760476280948338 51159642619315678)) (.seq (.w4 267191717271767210 108022540037983026 51722609771879082 94931028755944838) (.w4 218500433328675638 75086046609869266 192148422178442914 211971707575086)))) (.seq (.seq (.seq (.w4 123645569601179054 2047099620365458 179376596964018866 29382887199018918) (.w4 291543241225732549 2327732715585970 198934160120120139 123223357109114002)) (.seq (.w4 29632708327446322 77061143017226306 85082376809939778 179519335902022098) (.w4 131804929251544562 64108153016616018 51301651421399922 51864842051847598))) (.seq (.seq (.w4 75086347102651838 52146205331492198 140956074453960134 289993531297174514) (.w4 81847652206942179 209914102208333942 127159260887848990 128987933271726146)) (.seq (.w4 79307694364888962 230149781569472918 207804427239358894 241439299498350974) (.seq (.w4 66361559185039366 45529765239917138 118434859315695498 251823354779209558) (.w4 61863036266417582 86351251883098318 47506373614047018 4292903579878566)))))) (.seq (.seq (.seq (.seq (.w4 26811881220538370 284085288382304086 131804929251544562 139823882349776770) (.w4 92255650605106610 78041885845948190 100846564450698706 128991824443278786)) (.seq (.w4 117732391666260790 120691246114736778 218361628571506659 293930246699025734) (.w4 180497016496920906 179375407376962862 17803718826233734 130393465622693094))) (.seq (.seq (.w4 258187090856970518 14567779822536002 179375411439534258 122234775722856098) (.w4 120404625775034547 34129998607620622 39345098040344578 190775500416031478)) (.seq (.w4 139828173078861110 122376737408749450 38041718390589810 192184202233578830) (.seq (.w4 182366164703183282 17807460618931953 41870770921741846 33464600778572726) (.w4 227791439638365557 33425155662087546 182331792223442302 88462189638917326))))) (.seq (.seq (.seq (.w4 139828173078860786 179937141740081034 242878693457725582 229621958998689093) (.w4 123223082149806842 185288271670742798 31882549603536414 240175763246091690)) (.seq (.w4 113648358763339178 92255380053101362 51863330023082010 193867468657591750) (.w4 128990175258021538 245098019169835074 125617058304561062 94931050220291934))) (.seq (.seq (.w4 250872322388494422 212109139582018 260441553376182286 179516140366404918) (.w4 3167557886481726 253933270254289726 39477821144111182 30193768267448322)) (.seq (.w4 2047696765525058 102531033629265454 191338093816908466 38914806765393218) (.seq (.w4 493584320600443 35825346774107098 31601405310997482 1590953624141914) (.w4 1540106 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1368,2297254452779504732313059310611576182869843997),(196,9411632335323021079442864693583952),(533,12053469916152302535268007925171486266692035442489653587099679),(1301,9087153386073633136048294402957376),(702,17562435386788256776348),(674,862821972189401625562302781070299347608408518703290620008710069805084),(113,6957769212237164434983539473753867493167196441632959987046406388202094604),(208,4506086600223128326322611070030795827685076874918408394722196842348223530162862899176501495816198),(210,103678840581136411949746898915676288204889747410366493102111285254),(1528,849337062040798273194379556218192298146997715183342583317770956693532),(1630,59685831014542049741130903317395325721676431379764834403454972993248275541903145523470347),(1782,2431061653208070843775774010110189537880956939),(11,4284683)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120401919869386789 225814384799718450 31322696202257266 264657390165757694) (.w4 182748833381948570 250873152192715938 38920918546194322 191338093816913802)) (.seq (.w4 29203125499925826 92255650735922382 96619431898056478 78040498561419858) (.w4 100846564450698706 237216719605532098 193867477248445130 218500433328675638))) (.seq (.seq (.w4 21325931110304114 45959394960803178 49898382673121018 496298542433190) (.w4 256360166424248322 252695253448066118 179372525289279394 3167557886350318)) (.seq (.w4 92259271456523070 140954510953481666 250868607114122226 52428190353428146) (.w4 193868271817530026 256355360233297986 117733474045205710 140956074343336586)))) (.seq (.seq (.seq (.w4 129521498285741042 33110876889226202 34691849098166294 7248051756538134) (.w4 250871576066727734 3167557886350314 47781332066861886 263109909168200922)) (.seq (.w4 140812085730149478 97187389925693818 103093287654328914 51300405858862878) (.w4 51722588239627714 29205410573655158 191615054857568346 66361318700029246))) (.seq (.seq (.w4 120687870404004490 289995077413182262 230746260146325590 97187407105563234) (.w4 52146995501140542 52010669054297538 65656690552014270 218498887131927942)) (.seq (.w4 234296339481303862 215155134789519909 123640531606769297 238908816639594138) (.seq (.w4 125333401565993694 113648599287008542 102353721087690178 242424097002427854) (.w4 131245033080560774 88742238662887846 97186475077077162 75508808632568426)))))) (.seq (.seq (.seq (.seq (.w4 51863338613017150 51722596829563022 245101004088090042 234263397207051550) (.w4 256394002201644966 98730180672292613 185988497364814246 256358972356105390)) (.seq (.w4 254496387842510758 263109909183006030 56650878594915342 120687870279879090) (.w4 29203125499923742 179658218029653198 52004093323188822 115582392229107778))) (.seq (.seq (.w4 76211997976894062 55943995635075594 56086837691225942 51863330042480154) (.w4 2046609946772910 66078254502448694 259449656658562410 118156270625817474)) (.seq (.w4 245098019169831562 75092299984998310 242422859978410635 100282527938713050) (.w4 243971225828134334 116885561493490238 97186474924901826 88460179416483274)))) (.seq (.seq (.seq (.w4 203162489947523214 28359512501322522 70383777160874 48063323306786822) (.w4 47085299357123910 243128149359132750 139970761661160682 234261382735400230)) (.seq (.w4 191901426129243678 179378598503849006 139823762016637934 62142050108115294) (.w4 120549138510054850 51583152297151846 289993531274233270 267725634438500262))) (.seq (.seq (.w4 235390929163328002 193867460068051562 244539815060873043 192184460074094350) (.w4 244817132562747266 282112128776211750 211971707569538 177821883115314242)) (.seq (.w4 179378598503849006 34974453484688366 211320807030198150 193867468658247398) (.seq (.w4 128991390734687030 120685293332406322 88740993027972143 123781681388391918) (.w4 116885561650386382 97186474924901826 244573238374630858 244534979028782985))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120689064330074786 139823762100522338 235385027723070622 140950164446448234) (.w4 123781680106148850 267619770953176526 284078854557339050 94931114605088102)) (.seq (.w4 237214615071689522 193867477248445130 218500433328675638 192142091396648530) (.w4 123919712858085102 254523835953119238 27662834450759874 127157293813006406))) (.seq (.seq (.w4 7673880406591318 103093158807800570 38914982877791682 218498887139399046) (.w4 140956074385806314 120543950411469810 282115615113448074 258329666556464358)) (.seq (.w4 102392516520647094 223285873115333506 113648668020115930 51864794650447098) (.w4 97186474988996030 245100252336686538 123961210972999590 225538892641410517)))) (.seq (.seq (.seq (.w4 27658809901783510 116885501409036118 103091921854728966 88738579196347842) (.w4 129412417838061770 3167484700073198 191615054795316430 121674226627056958)) (.seq (.w4 140956074385809290 120543950411469810 15137295488092810 255377177289622518) (.w4 26815969929532754 42017611548631235 259457451785650982 123219809292460226))) (.seq (.seq (.w4 206821167518648738 139971586390164894 100841556586859878 267050962603019422) (.w4 52004093323188822 52427899250743362 51583152297149902 111539942178620854)) (.seq (.w4 118150682742688338 114215400835354454 242426274552158374 88741624501312166) (.seq (.w4 96337162474165590 94936105536392618 92255714989116702 96618461252880482) (.w4 93803114437610746 97186474924639674 245100252336686538 128992576181702566)))))) (.seq (.seq (.seq (.seq (.w4 47787001388965938 295200586360888674 289884129800030274 121810635015130865) (.w4 123217215365746115 225536096633296110 121670258151462438 51865060916660250)) (.seq (.w4 52285576896513470 51441126186752546 259453861312927110 123224515702920178) (.w4 243412751282276858 241999655363352202 125331004974241718 103092514538196254))) (.seq (.seq (.w4 92960579345386290 97186474924377522 128992576062817738 55946100145980178) (.w4 51863476121829458 140950611187402174 245382160097711090 124483500320424362)) (.seq (.w4 196408173801574158 88741074734224622 253824275873992174 259449647881981378) (.seq (.w4 130394256045178950 66078263093434198 237221186502331754 104359710301690402) (.w4 56087456166513762 52145466446513690 51863330023343546 51159672645420486))))) (.seq (.seq (.seq (.w4 218498887189726654 245098019169832322 120550508723769254 75083684223322762) (.w4 86772502160643415 138703724930600378 125333401565993694 113648599287008542)) (.seq (.w4 116006657617495490 237643184146418486 215124490233907674 115196780391238346) (.w4 77055357618555454 267620505331107270 284085288362514634 118152946273950518))) (.seq (.seq (.w4 179657251725181826 85219983103401183 217513702136188310 12320734424793598) (.w4 253960821390351407 256923180595085366 261281498828836414 256775549655784494)) (.seq (.w4 92678219598859850 129556410813712974 185005113004725414 140954068788255966) (.seq (.w4 191332849564716390 3175443447481218 259449768090993470 94932918600406342) (.w4 76217529836412127 268007109366844806 253829069069550078 236426646))))))))
def a12 : List (Nat × Nat) := [(1528,9087153404207741840736763201716288),(554,48119878575009172107904999083260568738725628144399323368572761852121676991785548879347723),(1821,468780661235278864890931621212677442318884140985708080197480372372565080412487694),(674,12053469916152302535227170052970205984822457385082003579461660),(1664,717042519559869972358683227478747052756945412351094088187857894473850181753995328),(2004,3885804712439265623644687968132490354004370479292209029999635986514103223942382223424),(1737,10684766166804484386279917791576164169004688858564240914184984214243115100),(54,12656108469378922480261021200093512209460105223669508471013407),(2096,253191184796018946133279515666573145907207),(1365,12053469916152302535227170052970205984822494301092549195218975),(880,48119878575009172107904999083260568738725628144399323368816234947590473707150450427543563),(717,1094416073084198396111984410778),(1847,12053469916152302535227173708833974704847462263646076331638815),(1803,16986623335676735253716112257772623627290801499511198041510920602946930112537714484518944797698223200102665773062)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 267194019514489901 268007109357931878 215684072943583742 124490466910864454) (.w4 200202609911210182 199501057135942102 179373642111588618 31601409548817390)) (.seq (.w4 2182322278176098 179658218029653198 208084599809608154 182748803497400306) (.w4 123644113486159278 232715194575162586 200767977991640526 121810621980940966))) (.seq (.seq (.w4 253822768307051970 210193146197908054 111537644327209674 71286486455880274) (.w4 54961135360214586 51581880835573858 52004084690519506 51722588239889846)) (.seq (.w4 121674226800466122 245098019072447466 191476958644735910 29203125649867650) (.w4 179657251725180990 86770727375046486 17950118000924602 70499930017158)))) (.seq (.seq (.seq (.w4 210193146228055170 84655285072759606 88737819007322222 185988544496081786) (.w4 253825706156823694 2189366134114134 31601444040147034 120541893031040326)) (.seq (.w4 121674226689837706 120687878921723786 7389754369482802 32863258060594226) (.w4 223845915134724962 179516140451595142 35818581995099454 39766055390908286))) (.seq (.seq (.w4 191338093890049098 2323364733457730 48063147222008939 136727262584969570) (.w4 137579499909484278 212620253922046 39199674866277730 26955426404204610)) (.seq (.w4 74666814661794918 136730174360717646 91411526392024974 122373945591144338) (.seq (.w4 179514950869650818 82863437621171178 256782554743506245 82832178906205682) (.w4 39762096577385818 102534628409671746 267196639288827114 179378598431103658)))))) (.seq (.seq (.seq (.seq (.w4 191479192027861998 139547067543912538 75507618946156570 96619363196012894) (.w4 51722609771875326 237214597891295826 193867477248445130 289995077413182262)) (.seq (.w4 65658318372935746 225499770744672110 239888769144133070 77061027097419206) (.w4 88743153402977722 65657167318293458 120691065769498690 223285873003141942))) (.seq (.seq (.w4 64108741566992254 116885952323062642 51583152126100930 52004093323183542) (.w4 140950886073177478 499411376509938 260442159179173290 179374213387584506)) (.seq (.w4 191479192027861998 51722609759948670 52004093323188822 268214495085271106) (.w4 244535142229023393 218503134965210550 138985749548834698 113646413055596746)))) (.seq (.seq (.seq (.w4 129132561931634114 191622008174350246 34978748652130174 75087730067967654) (.w4 225537831851433415 96337518972836278 55951340005953430 120825158891671074)) (.seq (.w4 131944412554010054 284082333447949154 191336856927538534 259450450991716554) (.w4 103099060130354502 116885514268509754 129132561931634114 102567927295969366))) (.seq (.seq (.w4 223850768447773905 191338093816906746 228628605195621698 256916742575161814) (.w4 237641887074029330 16818703474429846 215121470995628034 2181639487031438)) (.seq (.w4 267616090295311802 120691065769498690 259450450991717174 92262273526994246) (.seq (.w4 129132561931634114 102530866059218854 232682077050048366 18513862643092922) (.w4 18788568724475270 138282418477006970 140388584622197170 131941470744937350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 66078254503626294 102530866130652522 51864910574717626 223287943096107098) (.w4 138982210561840518 121674226689838974 140956074385809290 33955211774596082)) (.seq (.w4 34558803692028114 243654906839630758 137993573462509262 192324428712707122) (.w4 123075902250226702 37085494473725002 260437851085668402 179374183322813434))) (.seq (.seq (.w4 191479192027861998 100842647419027546 97186474924901826 249886078560044490) (.w4 242141032893153715 196408208269187338 245098049173527214 64110163109550282)) (.seq (.w4 116884380358346850 52146205158737346 140956220482848198 232261084375354862) (.w4 7251530498382242 296325502722448034 223287505164766878 113647418126173982)))) (.seq (.seq (.seq (.w4 52004093323185402 124630693227728366 51863476092995126 120690022159680958) (.w4 296362267643281498 200765744546125541 9048511584737546 137993461898215430)) (.seq (.w4 200765770285908278 243974429806107062 120541867114824030 127017290492092646) (.w4 250591265011600046 56086855005438386 52143336099612770 51722614202631618))) (.seq (.seq (.w4 138841782313227590 120691065859677118 289995077413182262 47041972630392278) (.w4 88595698662313370 43566192021012482 48767036547204086 50319126297124154)) (.seq (.w4 139826966068396794 239326351725863143 229617380643768726 219902327746927534) (.seq (.w4 124483126683967718 188805111125839702 123640900915762262 267191657188759286) (.w4 77198315668836234 225363512967499050 116184549969430842 107174305560730138)))))) (.seq (.seq (.seq (.seq (.w4 237221186555547118 104359710301690402 113649088903842914 103093287666256646) (.w4 52145466462111842 51863330023343546 51159672645420486 218498887189726654)) (.seq (.w4 289995077413182262 15273636261070994 45951826341103702 32863258181959890) (.w4 179371022186512398 29203125648692206 38632503031399707 45955087181746022))) (.seq (.seq (.w4 223987511865054282 123640900915762262 267197360905328374 109426427382270666) (.w4 52146054882724658 123077869225182642 267613912555783622 179516140536534406)) (.seq (.w4 124627347576655206 191476971681941650 191622008195186778 499411481891826) (.seq (.w4 35821528435196806 129412074295991530 179376511119725734 118575635577377774) (.w4 29203125648823614 215720867980844238 55950326549910765 75507374149012374))))) (.seq (.seq (.seq (.w4 52286912582452690 218500867238331838 107175215964425602 52428065638025690) (.w4 194998312111904990 75929590859240998 185992143797422670 107174305436865710)) (.seq (.w4 191622008170944498 15272373386550190 140957264092665922 124631895831155698) (.w4 190777607948175446 29485889133648815 8936832689839330 26113639538298322))) (.seq (.seq (.w4 243130099376264430 77198315669752274 210793595427423202 210758604347476233) (.w4 249324378396362294 240170059424796074 34978739922476458 127160342968209286)) (.seq (.w4 100841556548716642 211320807053526586 99293315361605350 237221186371519938) (.seq (.w4 245095923009784522 52285576896518210 51441126186752546 51159642619317346) (.w4 196318598 0 0 0))))))))
def a13 : List (Nat × Nat) := [(282,21376736309831675872663919659851774888985241960459),(1814,19914376061135712153501505683733972238193301602318),(533,179610698165778853524136097028406916396596126787321887),(728,718712582935510466076082469673461891719179),(1426,97253640380290034856713544968913948317525057476916173350503172327415111270404),(2105,6799811758838785164539442647755103247102293468694239620543069396262367845228669558791),(326,296747327761951067472488191341367478444043),(590,104913019215956920766092981133218828383700273699286840143780773902),(108,1544930625335623033270924010432362143024249591571685851167),(1771,33897849475990321532260796035982524423),(1497,17500125354597798467949797357825278797002876119198539804740072062398622762128270935352496249985294340)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 179655705415456613 196683956961381674 265789921596216558 235389881104665574) (.w4 113649088914459242 51863364382297126 193867468658640310 77198130934384458)) (.seq (.w4 284085288311262802 289995077413182262 15273704785907158 8938340433827687) (.w4 12005811211017762 48765872621683726 260156986071649694 211320356075671026))) (.seq (.seq (.w4 121391531933503134 217933154035240786 180782816551048538 223848552358806406) (.w4 492634930873406 240169617190095714 179376596975426986 191336302760891374)) (.seq (.w4 249880301783553346 76498947779694454 196402255438878618 124627347461708462) (.w4 72553492245745134 231590024819973518 124629714058283838 107034199279207866)))) (.seq (.seq (.seq (.w4 239858353199580610 212587508879657446 1763047667604434 113649088907778646) (.w4 103093287622216454 52004084691306846 249885327100282302 140956074537982018)) (.seq (.w4 15272308967678002 179657835777563854 34692854007103539 124490466910864666) (.w4 122658809393387742 32869953806336310 35824521932374354 120687874662534530))) (.seq (.seq (.w4 3172436969197014 179657251725181758 39202049861655983 8908306591580902) (.w4 138704364893177214 6832427658844926 132367505513578566 102671753953087394)) (.seq (.w4 55946169059449430 104359813539239798 56087228539145374 84375270426478310) (.seq (.w4 51863364382820450 193867468658640326 140956074385807426 179657251725181018) (.w4 223815950331611282 35818659397043382 129412074177240298 245099814368648622)))))) (.seq (.seq (.seq (.seq (.w4 3172436969197478 179657251725181758 51865331537057091 193872704223254426) (.w4 212622989627431734 248057659440169213 128283927936306762 92823032987846206)) (.seq (.w4 31736365933723842 129411958215220090 88741474129613990 66078254563396582) (.w4 3166647246982442 120829565645036750 179655705559892402 15307493493771622))) (.seq (.seq (.w4 70456804973757 135608973142203598 12314605399507186 131804431087634850) (.w4 242005402029333254 125330416445234602 51865232738945906 52146205331490238)) (.seq (.w4 140956074453960134 138137781361775602 240034205394179943 210757659632278042) (.seq (.w4 109425572694398946 127159136150423098 52286912582452690 77200428929582526) (.w4 121674226749214290 289995077413183370 210791864563469594 98731366034644425))))) (.seq (.seq (.seq (.w4 120686650678643550 51722609759947634 210372843376153990 98734394191452469) (.w4 240696344424025442 256917060248212502 228068817374478862 131660296407030214)) (.seq (.w4 1055662176665650 256775768695178974 237219455532863314 103092106538844218) (.w4 52147115703338522 52006257985783234 193872704424314302 284082333447953342))) (.seq (.seq (.w4 140956074385806318 15273618932703282 191622008170940502 246754421557629938) (.w4 45957625506631122 6829541535718490 237215418297682782 92960076933963178)) (.seq (.w4 92256569774378022 123076516309960138 267613912555783622 245098019108754822) (.seq (.w4 118012187449560998 259450450991710642 77200944243742022 78082791126538074) (.w4 202036457867385801 34554981375344846 55239479412196262 92823204802135850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125756498578834310 78044621855460962 140956074440594410 191333081532932146) (.w4 191622008195186778 210334532332884978 253224308821002326 96202240344659110)) (.seq (.w4 240030055442389058 71430840400414262 92819201877018174 83111171436256122) (.w4 253259491954592218 259449656615700626 284082333440742726 289993277857927078))) (.seq (.seq (.w4 210791864563469594 188802650086773997 26814702827280894 253961023233133982) (.w4 63684076436130662 268322852817534990 121671434943267718 120826735250314218)) (.seq (.w4 259450450991715646 56087035243468102 237214632252083094 267191708681571018) (.w4 193867468658248498 35821373888204710 224941880322101114 268318957231610490)))) (.seq (.seq (.seq (.w4 120691065859677610 118012187449563958 51305246288970162 51864841899017646) (.w4 140956220482848190 240033908042077170 18513815272363246 18788568724475270)) (.seq (.w4 2048529749049466 121671434943267718 191622008284057510 256814943259135850) (.w4 256778483186473621 104365036070439346 75507374149011434 259451142527320154))) (.seq (.seq (.w4 223285872921871822 218502576515388806 140956074385809290 118012187449562098) (.w4 210758076111454642 234122573753257835 138137587964122662 191903968722880054)) (.seq (.w4 121673389278958898 127158676628508006 51722609718265954 193867485838642070) (.seq (.w4 268356688578547282 199502534597612781 118012097067551094 51722609736353938) (.w4 193867485838642070 89868211450845695 234405715102600142 2886825978829534)))))) (.seq (.seq (.seq (.seq (.w4 123078036930501838 113648706652543646 75507374149011434 51863330023343546) (.w4 51722588239889846 127160343096268166 120686109467414098 125332216037448502)) (.seq (.w4 66078606684917018 240030055456409418 243408791186901498 101689980240206342) (.w4 104359710263286430 56087228513062046 51300414428874850 51159672645420482))) (.seq (.seq (.w4 121674226800461246 77198113809701686 125188548399695702 128712355250506102) (.w4 223850768526147598 35818659307915854 129552695703575418 185005113004725414)) (.seq (.w4 259449656447015582 179518854930568518 179655705523588454 240845216438093654) (.seq (.w4 235109282403650366 109426964263799402 51441134738146746 77198315604608462) (.w4 213677783080831974 74385850935484614 71427357175121462 75930458441975358))))) (.seq (.seq (.seq (.w4 247486965701085222 185145841850846710 101266539361408174 65662226772724186) (.w4 210758625869236054 121674226689835442 120687878921723786 17950207071985714)) (.seq (.w4 15310667371053130 121670258135468097 7537204887128182 211851439702682) (.w4 26811880999028098 134057923171258058 55945292786074987 140952445028860338))) (.seq (.seq (.w4 133490472037585906 183173614441366199 51864910608403294 52146205331490238) (.w4 234295085437617606 31033619096732541 179370987786017842 242987329197675838)) (.seq (.w4 132645093588534610 202458627284206498 178812453059232566 38914879928603618) (.seq (.w4 132615403524129894 242990216583907606 211108424385702 180356038396806006) (.w4 168002642 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1848,849302501121511458885626003201785916465686966115708967515295710396428),(1602,1007969698081488531586547079802892863957455846148195029098442192097756675318005764),(1550,18635885504254624177899574277857169726744807292940),(1799,23386713743379231619190384575579982899052721258592),(1663,1551066595271629278629465644880712656759744313615486894214),(1703,104502245721309827856252776429371974370252752029255505521107058702),(719,289611075931013090082853108560787406321931431248666758),(533,21376970557502935267304784230058941275135906431007),(108,2596428236965737206659903341748241),(498,129968307128049266192654478),(346,23203568820339288061491909796259710955383947550751),(173,1449260873015664979141859258666260433690304083008328032490819854557215),(1664,87529604438460689985190826661090741635900286540501090993868812400084302692416),(223,34230156474945618071588894796442869774),(1281,444688216416745829121325380838809516300215782392696798560291870685175309813440526)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 39618562944209925 180394349600375682 16397384164245993 130960289513806586) (.w4 91839889247373674 179093910811776006 133351121793647698 133631209450439550)) (.seq (.w4 211324757415792338 242987329197284046 132645097883501910 202451793991238502) (.w4 50455577300636634 204849476701029243 48595681387023694 352666247693702))) (.seq (.seq (.w4 253969402734644934 31314634504736442 133354235729090170 134053997449643090) (.w4 101548159309550570 284366273643742806 120687878921718130 134053997449645626)) (.seq (.w4 133773334287946730 17352074948185382 26114730467328018 192464693758328910) (.w4 31036668651965770 24425103313014490 35818899866715498 134058975495003562)))) (.seq (.seq (.seq (.w4 120687870465087554 133354235729091382 92255650765411646 84374428578678386) (.w4 108017733915052850 58759479837133982 51159642619315678 179655705414669702)) (.seq (.w4 38922765434684290 58795377250209494 183173837594107729 193867468658248254) (.w4 140956765834907358 133631209532888050 31634820192866002 116184790447495605))) (.seq (.seq (.w4 117727873452805346 218496743937346010 133356250014621578 113654371751368906) (.w4 193867468658248954 179655705365253690 50320745350071943 183176676650845546)) (.seq (.w4 102392834325026198 83109578079011834 118579376383131734 284080413510142098) (.seq (.w4 191336685012980714 103093025695668426 51864794660277042 51302218353673662) (.w4 52285576896513454 52004093323188822 179655705523590534 133915630941315122)))))) (.seq (.seq (.seq (.seq (.w4 211622757107798 3733595747189210 88741074637621366 232713214512667062) (.w4 133633185134742374 75511128015048066 51864713047903090 52146205331490238)) (.seq (.w4 31740214395340230 253928674727366146 634308696413930 16396430658174978) (.w4 179373981247013606 9538961469936602 204006816995016957 133208850943508678))) (.seq (.seq (.w4 120686487444724478 88741868245847774 55946211794295550 129830425382158406) (.w4 126175154869704566 66359742307829586 218499037387754858 245098019072319370)) (.seq (.w4 223285864407962562 51441126369464018 99292009637022046 51865331535121378) (.w4 75087360785843646 16366573270405030 39054736770925034 86765398281618110)))) (.seq (.seq (.seq (.w4 26810704359263642 77060339856120542 179234648300920250 125330201652433890) (.w4 267197412471541474 51864910634879794 52146205331490238 123082413432833478)) (.seq (.w4 118154604131327414 267654186535816910 122511985769119985 26810704359267450) (.w4 133215417927401542 263537511920377530 102390296156506258 92257497560457098))) (.seq (.seq (.w4 134056063400217758 100846564624502410 51864910700678502 52146205331490238) (.w4 140956074453960134 128148151354332146 133743966333636302 171601277092960718)) (.seq (.w4 174167862533886766 175153153802568922 176419804083852170 177264267669476242) (.seq (.w4 50600549644047286 173886490637964154 170649433914151738 168538298571494110) (.w4 165019775460905626 161782710146241082 159249349453877734 157278964515148190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155167833438622058 153197452765237550 151508542773596406 148834453183205574) (.w4 146723326431531130 189085267497652402 145457934614729978 144894542325682734)) (.seq (.w4 39620736339743238 96341328525856774 239748018796433110 3026824517062622) (.w4 267614350712313686 35824981649985162 284083952571981226 178810662038606826))) (.seq (.seq (.w4 253684895640785986 141515871853154266 142221032468059074 100841556521325510) (.w4 51865060936320570 191336221260580286 52146205331492558 104363515780466118)) (.seq (.w4 92960514868970962 140954510952957362 133494990350129354 267724981506089010) (.w4 188490853732387130 121669884682901030 4434689040354303 39055200630407642)))) (.seq (.seq (.seq (.w4 133630320455913150 65657128668698454 31738011122994538 120689064318926934) (.w4 72976461655512026 51863476054591586 52285576896513470 179655705414669702)) (.seq (.w4 102354524281048350 194997783949937838 237641887183477482 87330796304271502) (.w4 191336221260581338 116885346765314646 92255727962884074 52004084690781642))) (.seq (.seq (.w4 193872704223249846 75087523938242106 140957264182844214 269414218113553394) (.w4 294501846631779774 122656936842174474 102956776494402226 265221370996918966)) (.seq (.w4 135602895805811102 31886015706893986 179516140536532862 261989287932661670) (.seq (.w4 127160592252867918 283556337321055558 131804796057230529 92678425833834862) (.w4 247212951110748750 179655705468671138 75121333868500294 84234850895464773)))))) (.seq (.seq (.seq (.seq (.w4 183172437487977914 70582549911111366 50320079631847123 91417148638825882) (.w4 112104648866077218 97041962199747142 52427886324157014 103234102410151370)) (.seq (.w4 123076383348296558 275220102020926814 12314605659167766 75087523936797666) (.w4 183455617684408786 139967699452368762 77199995020055878 284087470253612310))) (.seq (.seq (.w4 137432861248101887 130397391115454754 230176542522671786 2611548445671854) (.w4 98588477002551054 131801076620133050 92677605324947466 92817376475684206)) (.seq (.w4 247212951232646570 179375609176198582 250167338871231470 127162177094751542) (.w4 191618306150172818 265115422825189290 296325949357366693 72976186658588098)))) (.seq (.seq (.seq (.w4 200201274269829138 194857042074999030 267196433331592198 102952807878040098) (.w4 51583100625685294 70300035519028594 120686697877933438 141095179871130718)) (.seq (.w4 261985190479074290 109326513741568822 92396276425230273 67065676041358238) (.w4 232009943636183510 134616006777833762 16402894590119278 17241091839957390))) (.seq (.seq (.w4 32721481075327366 12463018109371302 191903513450714190 77199986465903954) (.w4 25543933629367034 138137983035838342 188666593023595846 266213113320643454)) (.seq (.w4 51302076635220778 103234085230282186 182892122296748910 183454999136901186) (.seq (.w4 284086615398747606 270149824433430538 179655709768748938 182931030372327474) (.w4 109286681956261521 26819298609009742 284087272708443990 270186649588407530))))))))
def a15 : List (Nat × Nat) := [(220,1523418836442917343102948499368965494529816362221668007840157403324554),(67,2230308660043985421099074312733263261304348684),(1902,7068247703686869394319889372949258622404564785339638665800180609065811982),(767,44032532067416588407797321538555704129135626535052),(1741,2609493476257682527747166043708366854874988575),(2014,862822794941625102108364758618664476570651424653028223886967823663135),(533,7068200517608605659018989150361385739226601021837857420021846715842830343),(948,191585146756952062608998766060405354773645820563644480),(1883,474338907426611245459996555822440511287990264809960608355581300836122171326054431),(1919,17500125354596928015656972499028382857496512460151793425160255823210446486840418470685449281664589831)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 179375407318507005 191617971028957050 289995077510172586 77759960050081279) (.w4 72693345882277750 224833908121345986 267195789060283666 91834980167260910)) (.seq (.w4 61018662861211722 121674226733877714 191197476532981670 179655709787234054) (.w4 92114986146662350 102952545872054890 76211010196276666 88600567981377950))) (.seq (.seq (.w4 134619576005626134 49053957704975574 71569226532166 26819479017693194) (.w4 96341328483127126 51583100628175866 54397682872687986 294079509698776846)) (.seq (.w4 139545482495591306 270149442266795302 139971380250353546 179375407318504782) (.w4 191617971028957050 289995077510172586 202170937681288703 265501514452632890)))) (.seq (.seq (.seq (.w4 38632442741327174 34980986316332986 65656050632691322 260440552852622698) (.w4 179375407318504782 141095179804415866 92823925232604146 133492336114341026)) (.seq (.w4 134580467182670934 57495019991013698 58478395856979542 61157991476823694) (.w4 183456996338502386 54117243042073934 18648496787588735 237073564222424282))) (.seq (.seq (.w4 58484103780309314 37507818443703666 288582222056718870 138134663286300626) (.w4 121674226670305506 191903513380327334 211463550356886866 77055465055781962)) (.seq (.w4 139542759486332182 141095179804413834 35685089047319538 41870852422312082) (.seq (.w4 88455665436525078 285771685742182402 131801725415399390 120686109393879266) (.w4 139964611268122490 119843453991720262 261807156696385678 200629443747058930)))))) (.seq (.seq (.seq (.seq (.w4 75649743716687246 51581880815389662 103234085353489926 247212938345515886) (.w4 218495193453365934 183454999136898434 270147960444226894 141095179804542026)) (.seq (.w4 245102331316999154 41871186278326322 246930874760626178 38920368849882550) (.w4 179655709768748926 113512113798022783 74351908773103962 51582589537687478))) (.seq (.seq (.w4 70581712357759658 221840759299574226 51588383474385326 88596712303692346) (.w4 43562421039729046 269443418450893934 288582222056719686 138134663286300626)) (.seq (.w4 218496602141035514 192042159179111658 55386655023240174 139826953177335950) (.w4 58517093440886086 51582512359611805 130395784999930426 123505978759250266)))) (.seq (.seq (.seq (.w4 41870852610399034 70581506199192086 138137983021812178 34982154558447546) (.w4 139545482513813154 7955501460819238 38640684854872206 284082333374815466)) (.seq (.w4 261989287928992746 289993861985015118 179658883702527302 239325673139510783) (.w4 76211010029952370 294079509698776846 179655709768750970 239048227004128627))) (.seq (.seq (.w4 70582141945842034 125473924227995714 265224055365503122 141095179918182874) (.w4 81280092556989426 265083038791697142 92817767298828874 99860800918067534)) (.seq (.w4 179375609176198582 77198341437460390 120544367000227710 117730789582114646) (.seq (.w4 179655709768752406 239894232342627603 52146703414267134 75507971095594434) (.w4 240277623680731230 116748930105152974 109536285159787114 196406339752234030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51583461501900014 107175190205373102 199501014213233711 75084843862658094) (.w4 183455617594234946 265224055365503122 139825402767543838 141095179944271126)) (.seq (.w4 270154278456859446 108725712146827351 52146411371043354 247067802672498106) (.w4 2470849702861682 107173888870383966 218503044667476114 250167338910814118))) (.seq (.seq (.w4 117735578483363718 191617971142729214 289995077510172586 108725712157575255) (.w4 102812066082789846 75225761679215362 116432190247602270 196546768244245938)) (.seq (.w4 113510889827538382 125474139029308858 77202056572766682 225364122832277374) (.w4 232717655601255542 77197783095122802 294071057210350822 75087137328139938)))) (.seq (.seq (.seq (.w4 183455617594232350 191618357678774138 284081328389427114 245102331304021266) (.w4 64534783869034546 12598837850736270 98588476849199994 179375609176198582)) (.seq (.w4 141095179845046182 99892111116538866 94792881127101593 61015291187758522) (.w4 120299012622321622 27944141896226421 28218856439350326 15129282146141006))) (.seq (.seq (.w4 220895465919677782 92960291730687394 113367519399052746 123641704116981202) (.w4 136588857145625818 79168576151688654 91416182201192206 116747834929780306)) (.seq (.w4 92115548820147302 179373642111584350 191902018672070566 117735578483363310) (.seq (.w4 138138111907011862 111715864039200070 201045600433019273 58197028137272930) (.w4 116461862947194342 196405163029758242 116181062418372150 119840679428296066)))))) (.seq (.seq (.seq (.seq (.w4 57529912479778958 21463280888513113 47501378368638786 218079681230999282) (.w4 123639431983078662 102394672592783562 102812139192388134 116041613282183734)) (.seq (.w4 124488413929215442 135601349620471258 113512152595896994 63968360377551558) (.w4 138137252925343766 99860925356772698 140954073022137858 191197708545758302))) (.seq (.seq (.w4 117729617102968146 55382218266582526 261991504034859150 289993861936120914) (.w4 179658883702527302 83390687944936215 70583297178927874 125473069471960470)) (.seq (.w4 70300031358766219 274798155948951994 36384379582617530 91274349325517582) (.seq (.w4 78182369873693222 73397428483983718 247494623627772834 218500630938979766) (.w4 191618391972580738 125472953525933390 73432136095566298 4996187285035713))))) (.seq (.seq (.seq (.w4 123078913094254938 199497672748899054 218497018768591726 122235991293627778) (.w4 130393654706603911 75647948396370670 67909250531532198 243975366041996150)) (.seq (.w4 121673664162108882 131801725311455142 93101020558856070 98874753596725846) (.w4 203162313818737410 32441109930908886 70383777153870 47500369096147750))) (.seq (.seq (.w4 42721702581960710 247072810622846370 75225753137253474 237219034728176362) (.w4 51583461402282694 135604738298677126 91276475437484394 140954068727171622)) (.seq (.w4 250167338851177566 88740847069631798 139542407334528550 131802897800430562) (.seq (.w4 99858730645263686 270149201708123990 284080774441409814 196402288765541174) (.w4 237216054023230886 67802593647725434 0 0))))))))
def a16 : List (Nat × Nat) := [(274,23021159902222460614463087886510904537096684896287),(1706,737774379585227213696999999333235812548762),(766,190088386281114103406304966303968309048229985686503563),(1919,23204148705064782798485966906874301784679636271135),(1884,12856767283066789635440323640868676050066232782165079748763665),(825,39372055198116499129030788608480581664574887379078),(1707,90392676324579831005560804983516291206),(779,12806832476801936923955012934071443298346943025246536778006662),(1653,2642213897416738979662926761674209547378988361117217210480),(1913,104913571600913377973769569783607950438399744471312648774491947080),(533,23021260281437978644235785094713895348379574599711),(854,105324043739496108336353730203665498614372107278629207045758304320),(709,188590712389035857919767814881784885924918222867922975),(802,330783313312610869537040594741668712398376145498144831),(521,474342074361990489026087235036222642220280490201766820109593997697058293871271965),(1912,2746420599944061870036077640530134355052248957207307616287),(481,8409132877213095698422813823669625982771965040621246720730626480908082282818962194478)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 52427675884652421 92396985094309322 99188458121136698 239890087687425189) (.w4 196406095037663994 199502573258085834 75367787705863414 116077072597719106)) (.seq (.w4 87615677242872985 61997550210848710 79168378448446966 91411784223755674) (.w4 99857270293334786 119421357471764390 88740469065192774 55382218406563090))) (.seq (.seq (.w4 261991504034859150 242388187943082806 269306795393096150 96197344138697710) (.w4 55382553255415254 117729200485893974 284085288433551834 289997590008631206)) (.seq (.w4 179658883702527302 201466253724392959 247209141474761590 257342755989690058) (.w4 54117702506319390 4715786064301382 351850222132574 32583556850319374)))) (.seq (.seq (.seq (.w4 253963630298727330 185847622263970682 211462377830683818 191197708527279382) (.w4 120547141433496910 103374625332168395 92536489927838398 247032430502939202)) (.seq (.w4 218497894967610034 237221190713641655 52427675885964154 91974772629243314) (.w4 196266112371493434 102957626949834486 100736463118863150 114497173233669525))) (.seq (.seq (.w4 81281827874377194 63263891375328594 61017687948200490 236798209436485590) (.w4 84234228007242946 51582086985615526 98729214334274350 284085288294222246)) (.seq (.w4 118152946313531302 141095179804548374 55386323126948850 86766807183068702) (.seq (.w4 295063864666947934 121674123669340358 141095188442584954 75930703447657758) (.w4 140954266322668110 127130176362714098 77196864113023938 261986603683089798)))))) (.seq (.seq (.seq (.seq (.w4 296222711273035078 52428470457539437 215117382033801330 275361449523216386) (.w4 127156696540972634 211463674875025474 141095158377814982 296190039435449330)) (.seq (.w4 284087470253612542 213570729965297271 85223114279291458 139653291589568470) (.w4 18650236417279390 18792713403697694 186836696515183782 266489245346629050))) (.seq (.seq (.w4 86772789918109098 12174967452925954 275361703062998798 213573354114588866) (.w4 179373642111586174 191058774943667294 118154977840272690 55383859108322582)) (.seq (.w4 270147475184098934 141095179804544358 284086100200854514 215125628413452299) (.seq (.w4 54255901762587206 96202115851422586 274371390764949514 211463674875025474) (.w4 131809696847432990 191618361853150922 245102580327845802 127130176453943346))))) (.seq (.seq (.seq (.w4 77196863987458214 284080486531277026 289997590034713958 179658883702527302) (.w4 43558889431866878 82124518620988158 108546252245371126 102673751073297650)) (.seq (.w4 103378924574285226 97040806867962666 52144805000055690 92396967952582074) (.w4 247207861545273914 4011171004092202 88455665436787302 138133851267210618))) (.seq (.seq (.w4 6968861493493762 252979894015303454 130402257297671770 65656050628365986) (.w4 139965298445190998 140954068788254786 250167338910813542 191197704231785798)) (.seq (.w4 118154604131456334 289997074685697534 134617918141662923 221309784403542362) (.seq (.w4 274791129400017326 135604308880330582 221028751606481930 358481794111458) (.w4 32863202197176334 247494409029487182 179375609176198582 191901413082861478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125471076661137322 74209522147330522 115482309962962402 236798115047741898) (.w4 114914467883326038 63968360377551558 92536472747705810 98733943089334850)) (.seq (.w4 183455029273889190 240281368858004766 232326121971979814 221309831481327941) (.w4 227083693525500018 190914086091955054 199502564662086867 88738699477716010))) (.seq (.seq (.w4 222021072870542310 117026745762122926 237220237184142198 232288798732782278) (.w4 251887627870869570 197140336978631341 8514753381466369 115478865259593842)) (.seq (.w4 12320356557724526 235107726440104134 52145548082616582 97045737495923574) (.w4 184301756151040906 215120989848804342 250166484244961278 127156696621321502)))) (.seq (.seq (.seq (.w4 191622085699899042 225396839870598118 109571335416255606 51581880864409702) (.w4 107179283312347714 127165295065501566 88741439727671362 61156119007137442)) (.seq (.w4 289998264391638526 179658883702527302 222016873341819895 199501340603651534) (.w4 75367787705863414 93839428447833474 181762481271800661 8521372143255818))) (.seq (.seq (.w4 281017792652840294 137430971293303385 280982767137523974 211460587455494) (.w4 191901400263498918 122236356357330258 221310072074832135 355951868053794)) (.seq (.w4 15130278594287970 246931673703186450 180074679566539990 247068416832376250) (.seq (.w4 120686697841498178 2750237407777886 179655709768748706 15130450411952439) (.w4 34840454960054290 191902018636551166 141095179796938830 68759025944335346)))))) (.seq (.seq (.seq (.seq (.w4 56933925484174062 124484788908530670 222019381623986726 117170047391176102) (.w4 58197260043225714 103234102410675666 51583251083106614 138135036801387114)) (.seq (.w4 221032363777132954 218501588744869858 191619689016921474 88738592200396714) (.w4 270147475234691718 55383859102555414 217553642245004278 134617918069213097))) (.seq (.seq (.w4 208080748064607866 11611948782526258 2745573116674054 124489904226239186) (.w4 235528402388192430 123080691146492766 247070414099385470 235389400158248358)) (.seq (.w4 111819089372714534 75648532529876206 72834822143937222 52144804999529938) (.seq (.w4 91974764077450682 218501588629391938 211463674875022722 88738592211932494) (.w4 61156119007137442 191622940419890686 251851425648807850 74351217433975606))))) (.seq (.seq (.seq (.w4 103236559131969638 96197344153902062 119839661606768510 121674226793257974) (.w4 141095179845046182 88743230707799026 245102331316995786 26673968653377586)) (.seq (.w4 265930710657862782 91550060531879106 96757373297952186 86905401207229110) (.w4 4292633096295462 284223131031506594 31884894734065214 76213608522911502))) (.seq (.seq (.w4 121810634853124238 183454999136900266 191056988273317754 179655709768357170) (.w4 61153146918866206 289997074685697930 70499947812011 123504690402889130)) (.seq (.w4 2468732336672678 224972433586428787 184160705176733762 93101355465644618) (.seq (.w4 112525637089823066 107175310495778774 200064333534758871 75930733454236194) (.w4 52146072014359806 185830430 0 0))))))))
def a17 : List (Nat × Nat) := [(704,184720743608583340250793178772839067528198443164690057642086809696),(824,1833381698464744534038219481316690049372584103175239648251207752990854),(1919,2810212436698972002470187503308847641707151391),(685,407092514745094736627672376302825571059201496824152144),(684,5006865788421749702696034558954210628805476448),(715,3334900385401609535940662487139982277379730205576057110624),(1682,10304583253831150192992143489433788),(1517,191585146768099712949085321208221686868023179148877888),(573,3456895931677204298000854862676596897901436950),(434,2832513181897502625611723221581496003213131807),(1697,190836766273693574861088201622903056043944225147019328),(1650,740496804450945590454542211480150516809862),(1676,748701298385424345557371250184272907354254),(1400,740496804450945590454542211480150517039238),(1322,2609493476257682527753815135716247315335872543),(1756,105324395263323272154018098074750561710626186173908630994098987015),(501,105325098507163221047653341550540859440027259978061429993701949552),(1417,126888967303295401788846545858796365909259551415913619196223698326521621037102)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 239472037135060021 121674647574743946 199533844805257690 235389554753214753) (.w4 75930733376903430 109989677983270322 197104426643954326 88740585083704438)) (.seq (.w4 199885689627805842 51582512214510786 122516121879778786 203155627637545602) (.w4 30329205791857662 29766839962246942 4292628686372870 247208669028358322))) (.seq (.seq (.w4 2471880510343314 66078254503497378 61153146840616298 191619916770512158) (.w4 119422212301852586 218503800680027230 179655705462382474 85783173555724339)) (.seq (.w4 135463481379196754 279441891697296122 133354248654757902 202986123369451166) (.w4 262096633135306182 637061772542770 36944726781394954 208930378544124962)))) (.seq (.seq (.seq (.w4 244672671342071562 259449647831784742 65517177067084598 179516149036289694) (.w4 133352053833665994 51722609736353566 92963044730016966 120828878319453618)) (.seq (.w4 11583139223503954 6833677377798150 137297337925042338 122655433488801806) (.w4 65797045885406838 137996983606250154 50461869532192614 179375411547936834))) (.seq (.seq (.w4 122937986499417070 139404551930186738 270149296300558434 51159642619319702) (.w4 51722609762047206 236651312927907687 259168091286603138 139120542730624530)) (.seq (.w4 137291470979143246 122654780651282446 123784404251248710 138981197003557910) (.seq (.w4 276482483355066214 179516140446357570 107597561617257706 75509916791938954) (.w4 51722609767943026 185845449002387346 51159642619319702 249884893231912326)))))) (.seq (.seq (.seq (.seq (.w4 223394210472596710 43278222969602630 36662126454048082 254810799714665498) (.w4 179516140511893686 195560725302119447 123785920530912847 138001996027993602)) (.seq (.w4 218497100368647442 133352053833665894 62137278353313658 187112069217192602) (.w4 92963044730016930 140954510952957362 236691015793054706 2888793083813985))) (.seq (.seq (.w4 131663796779418506 68893098859201331 244821161045170679 127016556053463098) (.w4 212388306682186 179373998557568198 119840902702734899 205689890295979570)) (.seq (.w4 122654780651281938 259456781839829062 118713259102637078 188380841366327150) (.w4 107599747754429898 58058468241379022 119135961147836190 110834175889573314)))) (.seq (.seq (.seq (.w4 185845449002387346 92963044730148026 140954510952957362 125613953108612082) (.w4 21604662845276979 22737692175966018 130260793968885922 179376597060754146)) (.seq (.w4 64109995543041006 51722609723901466 194434541905056966 188242796734253650) (.w4 233555423194062898 51582099923342746 179655705475876278 139404671997123518))) (.seq (.seq (.w4 49757460434814667 211117004233806 22729742192149098 61159275706908834) (.w4 270712748654658774 74524243210997106 280001444364224578 209914209572427194)) (.seq (.w4 200903643037371682 179516140446357570 284081903863403754 75507434306473678) (.seq (.w4 52426795372185026 92963044729095630 140954510952957362 289995339507635186) (.w4 28820250874285554 10768464436203325 354001952901194 192881855348412142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 182756577210602866 244679594845869874 127016556053463098 124204516575219074) (.w4 38918169795562918 193201456788610254 55528238629849153 193200670755591538)) (.seq (.w4 31877129387318553 289294181694996787 137993367290708710 291256298729703494) (.w4 245098311139787746 55522947114408590 42010413014519322 211108390830886))) (.seq (.seq (.w4 122660987007605854 125048580802549106 218499192062411858 188382606561447298) (.w4 133352053833665994 119136588272570230 79307153137011354 187112086397585298)) (.seq (.w4 92963044730148002 140954510952957362 125613953108612082 272086645373734250) (.w4 7107382871004942 36670716388900866 254810799715583002 190775491767638198)))) (.seq (.seq (.seq (.w4 139263814376297450 74352059101285738 107597523062822162 251146587114610203) (.w4 122939940722383618 259169542967827203 5700562167857746 236091326481761494)) (.seq (.w4 124206311871421186 2886679779676026 121108678452903994 51722609736353866) (.w4 121673041340208518 20485062566972402 219198898167160366 5277928736097202))) (.seq (.seq (.w4 70723110241534 179377838329102342 2888870277616622 259449768121532474) (.w4 35685544311362546 65376581287878467 120827388042350198 221880464016379762)) (.seq (.w4 135464043799846678 179373633383761882 219238076780318414 127023063152787605) (.seq (.w4 139404272777102890 51722609754966114 101826667461547194 193165812817270870) (.w4 139268375581360946 51301651512497314 179655705475876270 284087470258066662)))))) (.seq (.seq (.seq (.seq (.w4 22736067811711042 137995819732107426 2893118083106062 259453805472710806) (.w4 120827388032393230 28359263191897074 179518575579694466 20872333266063054)) (.seq (.w4 67487815412286086 65801044432194930 211765754138138 259457825714674886) (.w4 219206062078631950 120829028705832818 186696909157106482 75508499509613730))) (.seq (.seq (.w4 51722588239496626 284082333447951750 179655705462510570 122943045974168806) (.w4 139404732210289598 130259681816125287 271559677499740018 288727147293118110)) (.seq (.w4 289289650461154678 110834193090545734 53130177893566350 103654751507909198) (.seq (.w4 140952307683232634 55669311130111334 179375407376962874 12883186222433270) (.w4 11758278407685510 133356464684990474 139405964873112426 38917731710050335))))) (.seq (.seq (.seq (.w4 139263814338546990 63234604973756282 131663594744778138 120690984062228238) (.w4 190916233501806286 270571954205855258 131663895405467286 127015924702052706)) (.seq (.w4 179375407376964550 187114740670858230 194573346682508478 47926859536472130) (.w4 11758278407684226 133356464684990474 179655709705968490 182052369220210162))) (.seq (.seq (.w4 54114760661208734 57070028759305542 139126641655224310 271556787064474914) (.w4 63966951652264610 75788711632635346 107597561571772506 141095188315967354)) (.seq (.w4 139267280280032242 252132337817813910 32338271323623118 40187246668221461) (.seq (.w4 122655433611743038 276482629162436674 122939945005424670 284080318970792946) (.w4 179518442614363470 212022115111212010 8829560229302 0))))))))
def a18 : List (Nat × Nat) := [(761,12806838606784100387503639556843812722476504463436995619766384),(2060,318541684113486636687000955154091953618975),(1919,17710027355975130407055),(773,343025896080414070770612486648932595941383),(1427,10953065754639531386550562411634784),(1681,57450220169974479573281645923555381104459189634101843502833977427550460706847),(1661,1247918824308831409097219039369),(1932,51230303876758929044690797799417783149525981887002465711474305537944351043941369817161734),(76,151402791708147534478029525653026547226936829731556714945729093638),(1741,849330889892050643641802832154954885208839154414433867918262311051271),(1926,76771638774607383400372380422483861646),(2000,856077871158520802813757736054421823707161412279621238928738787500038),(37,2119552259755360047308206135304060649121892510994253695473329829760128108609702324153142594379782),(2009,12756615650194827200984802104032413840538627440129237792063519),(1929,46770918386115664909405844640264893448721346854919),(2055,117604116936255755837225717199485077810868697238603825574976519078955290994711118174369342661241279416883877926658055)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188244016593182749 219484324351902854 252132337817813326 289993385294761678) (.w4 139405965005098922 258465933043605535 131661919724572278 79197161987726)) (.seq (.w4 282816288789562386 289993385232109434 61827573700300494 119558165167672670) (.w4 279438301323136778 133356396043509926 289324968067536070 189645812213553929))) (.seq (.seq (.w4 271978939379943486 208928905473627502 2048160609802270 101545974325779662) (.w4 139124940851186346 200909170674173010 54959885539674706 250586682226575458)) (.seq (.w4 51863330023345650 51722588239896166 179514379599943046 188382872849682342) (.w4 107599747754429898 133356396201189258 101585913050369910 7531725631455905)))) (.seq (.seq (.seq (.w4 52147450721535254 279578171090471302 107599554479726258 123498844757367742) (.w4 36943601453570922 54398829682170878 268880369643200267 72833602373229542)) (.seq (.w4 251323629964824438 271277055758369621 54680257418566954 251288359634143298) (.w4 39907610018251930 15834210955630470 11753042742412462 38922890038415114))) (.seq (.seq (.w4 127022053848580106 123498204775649134 190916263551503018 246931617984484662) (.w4 141091494644096686 121674226714479938 124206578159522802 284081903928937894)) (.seq (.w4 139263814441836594 101585913050369518 270149145980241985 99997814540012930) (.seq (.w4 181908763749948563 127024557697474102 38918161357932074 125615855655783246) (.w4 11759858941369490 36944709532581890 190916263644173386 124204516575221046)))))) (.seq (.seq (.seq (.seq (.w4 120826185457012430 116885398310422626 92963044604184002 272156862673520050) (.w4 206533391632367949 206571131662570570 11611948999311669 179516140574408710)) (.seq (.w4 5706436390915430 1196404180189298 254524668961292290 36240803079455574) (.w4 193449576920711682 7255447643297098 137293631108743226 89300657259482650))) (.seq (.seq (.w4 138982025753464222 179377571898793106 133352521986282478 75509349825187310) (.w4 51722609774889842 92963044730016954 1237197589513650 7252191948774329)) (.seq (.w4 135466135472115038 244676141464361774 2885181051575590 124206311822656394) (.w4 179659321890508198 182720066786758350 71023760841046 22729278546575614)))) (.seq (.seq (.seq (.w4 34973332556156754 131663663503575526 65796775365906038 101827818632840746) (.w4 1200102142709002 84375038657764558 284080198694013026 289993385231979506)) (.seq (.w4 282815034553994958 131633041471901034 189223183100872426 115901455677980742) (.w4 123078041216818094 95779160338664986 52426937107942654 75648712878917066))) (.seq (.seq (.w4 271275251938166878 190911530383245646 55669212399473974 119418643071436766) (.w4 101545785331225990 139268375581231898 124206316130602370 249888260619570162)) (.seq (.w4 265364551425560270 114492216747429278 52144938202237030 102952623270987194) (.seq (.w4 140952307844587110 186832840560284658 194573346682508482 70726332650035266) (.w4 219484324410498954 182748756058636622 222581816188933458 101585913227316682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131663594781083397 74383505910340926 51300770933446222 121669137131308482) (.w4 182748756058636622 57042078183920978 217095893163379370 234823989107956574)) (.seq (.w4 84234610360649322 75367220722337202 122937986500331586 70726444319181810) (.w4 138982103137717378 84268269900336410 137294979766355309 84235129927441726))) (.seq (.seq (.w4 117871892323308934 137995265648037362 11751719910447198 351850337604798) (.w4 35678080761272202 192043095521824182 179655705462511682 107599747755611366)) (.seq (.w4 133356396201189258 206218704835125094 17952278277456222 242147148769329234) (.w4 141096957903048218 39060324697183218 30020570615971906 16537726642226318)))) (.seq (.seq (.seq (.w4 30189267387090278 11611231530058206 259175882319659010 39060131416448982) (.w4 193585421340737602 46239087502366074 208365530161419298 96060635152584126)) (.seq (.w4 7248799094869326 224128584240401818 70444900456142098 179376596958647562) (.w4 107597561617257454 259453814064881546 58057235573051086 62137278400890654))) (.seq (.seq (.w4 200904343076014746 282820338818813806 51159642619319702 140951693538170246) (.w4 289995339507635186 270286722440534243 127022972734603774 64109995668999526)) (.seq (.w4 51722609723901466 179655705426728326 182720745481509822 352966901176178) (.seq (.w4 20900176318496774 130256322917761186 271978127831537486 89581462225622942) (.w4 122656416983879486 186976593084745798 139124940910826658 92963242188017518)))))) (.seq (.seq (.seq (.seq (.w4 58056518280088778 125611809779420438 273806366338516434 193867468657591758) (.w4 179514379491020714 188240073777024934 284081903863403754 282816052564271154)) (.seq (.w4 183597968897838970 75647987040061506 84514427321517846 131662546950490454) (.w4 186832690142840794 212029627007833286 123498234920239866 121674226827206670))) (.seq (.seq (.w4 188241873332278254 249882694258593226 189647262814670542 121675802942182666) (.w4 114671574618278898 22307482482573909 66640719134261258 72272890191353670)) (.seq (.w4 26814187413511686 137995385929141418 106192926872771090 17944581794762478) (.w4 195837909529337126 138982515578572106 118011981115493198 179514379503209970)))) (.seq (.seq (.seq (.w4 139404551797673418 115195938536754538 51864678692752242 51301651553125822) (.w4 140952900473128366 119738124257661938 206399354297057533 179373805178519634)) (.seq (.w4 51863793943514470 140952900473128382 179659321780404418 47780653310250702) (.w4 5003097889636682 239187336567390370 6830009527371598 136448227099738178))) (.seq (.seq (.w4 85645975187951262 89582849657604494 125330016995315518 133356688101412730) (.w4 51864678701533686 51301651553125822 140952900473128366 122658427141034994)) (.seq (.w4 189510240570674586 189364350203267142 107597523098475086 103093725721333226) (.seq (.w4 186977018265404866 51301651512495434 140952900473128366 120825713056224242) (.w4 189404143123631994 34277487835289197 209630002881430430 168530966))))))))
def a19 : List (Nat × Nat) := [(1828,5687343439220994804659673564420274530089828527),(1467,1271286772989505377334495006735557873174167558),(257,94294808008727370649028417002126809900774036764573710),(1774,99968180110209196659415411505235622912283455577480105529871215058730564706310),(2009,188589341930162215634521005180136201711681022064066591),(90,1165220496828934756890132431520751152682961619991857357692034270966084277068933574079136628989359886715412486),(1932,6074271527653152951120412538771360172758460894670924262756683969212964870),(721,1557183853418815981344862850652892141202134771757591560223),(600,104089965470887786157021302712791804987832039913996102485665898503),(814,46408029749432026534431766028596294173120867467439),(850,470636274917481306096463804593305654436957850668787364810937005226101298451177478),(1345,862822795594504996627976197759467994362393507130398986612499611648031),(1285,856067993108937595282348837479629784444448117460736297929768106713099)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 199358472796574741 193449577100674214 256500375574478850 137995841085839326) (.w4 18088901284927390 2886091565892094 179516140446354970 107597561617255782)) (.seq (.w4 133354252984061818 9077835543055774 136445654242623494 5700561995366994) (.w4 122516173437338838 121106668168609986 74524475199003250 55522947114408590))) (.seq (.seq (.w4 107597492895421886 259453247142301162 186975424908563442 73683150221315486) (.w4 138982515508450578 118011981115493198 194432493208931826 105767136720919150)) (.seq (.w4 51301118839033034 193867468657591746 101545785156505514 179655705498816378) (.w4 289998264247850214 135427748325956542 51588606784772626 276478806707339394)))) (.seq (.seq (.seq (.w4 96057104670723950 276345594140629902 193868774411404846 188241873332280934) (.w4 249888080066579914 112241726911745742 102811043895220755 51581855046372546)) (.seq (.w4 115900884444450046 186829374674111902 123498273658175498 190916263644173386) (.w4 188241869109531958 125470754552483274 116780356308503322 17944118058751717))) (.seq (.seq (.w4 135463708752150954 7251221317748326 194433051598461230 103093777277197346) (.w4 51863330103954634 193867468657597390 120826696559828174 99997565436238354)) (.seq (.w4 140957225441364806 284081903923041266 282851236936359986 262405427398250101) (.seq (.w4 179655705413621634 92822199817669990 103232539043498882 122513845540522823) (.w4 50463149205032606 76354328839135234 57671435847927958 76072853996506889)))))) (.seq (.seq (.seq (.seq (.w4 57635877784062090 193869032026081050 140957264234356402 34700421729817586) (.w4 123503616574035142 188244016593180058 139265218900723026 11758372972859218)) (.seq (.w4 192041879910285322 289993385231978190 108861780868630883 124624233526789442) (.w4 9789289222571126 127023591400473542 47922173609448754 40744553002632366))) (.seq (.seq (.w4 182748756058637702 179375407376962898 139401571114356598 57637916770801846) (.w4 118995120569517494 125609700930297382 254811920797337954 140954068636995450)) (.seq (.w4 284081903862223858 139260803700428166 123503616574035142 249886078692825270) (.w4 353306168202470 133354630869746714 84556896025252846 101550625576783625)))) (.seq (.seq (.seq (.w4 248193492159237658 276486765237706414 282815700268425098 124207626079377290) (.w4 188244016593180058 134447456230121522 31878181544593542 38918161144022178)) (.seq (.w4 125615855655914762 84516690757885182 36943601469949062 179514379575301194) (.w4 284081903862222282 282815700268425266 120121251350024054 130254381760186642))) (.seq (.seq (.w4 118714392869148546 120686199711538470 51865400265739654 51300659243189694) (.w4 51441126154634670 249883712116036998 186834713238901958 179659321776078930)) (.seq (.w4 264806007901490894 270290025037365442 209914097968811454 60450992618145918) (.seq (.w4 284082496455901242 121814234079497574 133356688118587238 62137278353317478) (.w4 185849563580401090 51301651512497342 84517167642641838 188244016557002662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78568548766392370 122512776161855642 47217824835733691 17100925610820046) (.w4 351846066226514 270428211337825694 137999298644350026 2329511039142838)) (.seq (.w4 123784593380937186 288307855313407726 209914205272739594 96055695958149254) (.w4 121674226749736630 124206582454490090 121816965663231398 133356688118587238))) (.seq (.seq (.w4 119136588397743602 51722609765714878 68193444247832430 186975463487768018) (.w4 51159642619319702 140951173847127430 289995339507635186 2885498874268987)) (.seq (.w4 139121938672720826 100001632775116622 51302647842409786 51722588446197186) (.w4 84517167703725446 188241873332281226 133356396201184714 84552296262995334)))) (.seq (.seq (.seq (.w4 190914472679902745 2745177982143803 131664054267085002 65515630970477946) (.w4 36662117975000910 192043095521821658 179657234481354062 121812365820236778)) (.seq (.w4 50462400872549738 5281472099818427 180495856745125490 47505862318293454) (.w4 70504051311822 179377838329102342 2040781740512238 133354252984061466))) (.seq (.seq (.w4 4191074221100922 47077731430499653 7389776890364870 2888805987319926) (.w4 133354252984061466 139263878670126970 921792511377527 65374957906627986)) (.seq (.w4 26107596634001190 26005127294160282 180496226308265585 43278227433128398) (.seq (.w4 211108384145886 179516140574415966 223426931623298138 16256500651721074) (.w4 493622754869250 7389776943580102 46374538076296226 123779817181085814)))))) (.seq (.seq (.seq (.seq (.w4 249602039565588958 138981196842731646 179376596975426490 66923959329952750) (.w4 186693949981919438 51301651512497346 140952900473128366 264797646792891326)) (.seq (.w4 121812172382211434 139262323964845262 284087470141022054 254489356937925618) (.w4 70375424590810 38914029350879358 250448556148067754 121813770131540762))) (.seq (.seq (.w4 51722609762045290 51159642619319702 249883712116036998 127015645520401638) (.w4 139262323964845262 284087470141022054 5243265060639730 118293962933476322)) (.seq (.w4 262550026040445066 2885180812496370 121812048028962330 185847923096358250) (.seq (.w4 51301651512497338 117449739917788590 124209464340056418 249884893231914890) (.w4 274051867965199590 50458600920648166 228634752143658482 36662641889449034))))) (.seq (.seq (.seq (.w4 8937116125954062 2181639399735538 135468630907749346 76352430460047214) (.w4 116883276561582230 259455476148667842 84516549096181674 179655705462509430)) (.seq (.w4 289998264247848394 282815700268424126 102952983974676835 114528956075019446) (.w4 181201837889621741 272539119212236554 118011981150490482 131662546835541490))) (.seq (.seq (.w4 122938072397316446 36802859826089350 123503616574166206 249886078692825270) (.w4 36943601434952878 179514736057586762 228628133707678743 269550102132885902)) (.seq (.w4 33285217049052514 23011290376111298 41307726303138834 125611805521806374) (.seq (.w4 134475862057094326 76352430466862858 137996545487997078 43278145820759918) (.w4 41779614 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1668,1563334790227614345286096887818751627806486655131720417344),(829,12806838601544616716583705704686726963542092917699807799402503),(2009,20554675179797516208773323750501383593981639131167),(846,272257797929598874045822327735327647858695),(1774,121235946737777870007696421334389372152333007365193734),(600,23021159903584254838198360657142007777990720094239),(813,191585055390801705491192169582946396086581093463113824),(318,65348402674410648798651798924747936828249044811580481982119539063726827220203842949377240241572372174174023375661101013756183916372339821057052584182195452136617329998439032881159)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15833489309893881 186970111949079282 633321018954942 37226184706424842) (.w4 182751397496423450 191197734297475254 191056962448331710 179516140446357570)) (.seq (.w4 249885348482847974 44863899195084494 7251998649817505 212732726039085406) (.w4 127023883267670074 133356688104557926 62137278400890654 185849563580401090))) (.seq (.seq (.w4 51301651512497346 140952900473128366 272016125370242034 13024099670492405) (.w4 43283583060481842 211108421894622 179378680146107486 212761038371361774)) (.seq (.w4 13020376115384101 16681212871380818 221172706039497466 212611831759330) (.w4 219627655993294850 212730247922652542 122937986562331630 51864339421662698)))) (.seq (.seq (.seq (.w4 140952900473128382 138979461729554290 179659321783943234 20337873813343950) (.w4 208930683462812910 71741026539714 286760541944217606 44720477405909994)) (.seq (.w4 136445697199767957 14851548283345510 42150879910238570 193590327459780802) (.w4 112661723249449170 2325872981118802 134478447583626278 76352430532923146))) (.seq (.seq (.w4 194434546280237738 200904845668323186 117869950826121810 52428547780578046) (.w4 52292332831180210 259455476148667822 234824753527721898 140954072931964994)) (.seq (.w4 124206582462616562 289998264247848358 282815700268424126 116426456341482986) (.seq (.w4 112246511623802098 139404225408470278 224695678910533018 34832887006303978) (.w4 135459843286040654 76351214982991518 119139860969097030 191056966744348854)))))) (.seq (.seq (.seq (.seq (.w4 107597600331600878 120826958534872782 121387275574347599 193311016967013534) (.w4 182753162701635894 36669913269345390 774406240404378 4433379059630086)) (.seq (.w4 31878271624085626 179516140449111334 2040781759384934 32968988396428494) (.w4 206532988043597182 137993328548184490 135466985926626434 40325531765246914))) (.seq (.seq (.w4 124206311871417730 51301651553127814 140952900473128366 259453435993724134) (.w4 206217940325307378 106186656281067946 253405061295968082 139403533894752558)) (.seq (.w4 218502181363189886 115197458987421094 51722609774889842 92963044730149486) (.w4 141095248441312690 2046438332632998 121812172382215526 76530078942043342)))) (.seq (.seq (.seq (.w4 125611809931726701 124204709684250750 133354252984061318 9360337947625599) (.w4 280707223581431906 6825834888500206 110241205307645134 111397113026250990)) (.seq (.w4 178244098911735266 125049504026009386 236937757250620862 194573329420851266) (.w4 111538529244745194 238059057182215246 201328995208336570 226802716747437290))) (.seq (.seq (.w4 51159642619319702 51722609762047206 179655705426728326 138982403693288382) (.w4 2327608395340367 44691421818195354 117870741151095438 139401674290040306)) (.seq (.w4 131664161762774766 77337579942517038 186972087684237126 103093124442166678) (.seq (.w4 51159659760389322 141097250028979646 125328101440030542 133357401066899810) (.w4 179655705498819518 107597561617257702 59997986492063626 18655772429851374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 186693988575551074 113121576744289963 113085791087299537 121253624985093802) (.w4 242710485354351062 60589303429924934 106893586367448974 52146072026155962)) (.seq (.w4 94507385998476730 193869032074185602 121674226817375922 194573368135322982) (.w4 188244746649144306 199637430779152027 279443257507775802 50461087814192150))) (.seq (.seq (.w4 129552695616668754 284080434989174366 282817465507058666 11758372946253110) (.w4 352425713665362 177968414678385690 60068573051425774 138420879820001125)) (.seq (.w4 249183761409052474 5145605010557398 75648476709722382 55669250867924414) (.w4 276484712287635422 123502895012843430 188244746580465846 107597613078612646)))) (.seq (.seq (.seq (.w4 36943601468640642 124206311870108746 203689905385313618 84093348745124698) (.w4 224975573185269322 248196236634559894 121669390602799782 222584968746049418)) (.seq (.w4 182748756058636622 124206311870109010 75648668863406130 193869040619816394) (.w4 225012415480274610 102105428021280933 122237911194865202 68190098463721546))) (.seq (.seq (.w4 52427529833745266 194431685665686978 189650631237242358 99996693717781726) (.w4 140952307642994158 107599558836687858 190775496147148682 633522915839414)) (.seq (.w4 177968414678385698 60068573051425774 51301118942578753 121669137131308482) (.seq (.w4 126038278587714391 63971371309272390 55670182897452474 70442229101169278) (.w4 177825100206772134 194576048193475522 124207626079377474 279438411913204966)))))) (.seq (.seq (.seq (.seq (.w4 257519850433351190 202599953277851017 75366499179365910 193868774331849458) (.w4 188240103740345174 257483453792619506 181625472032902578 224695678820876490)) (.seq (.w4 190916233539424166 218500888661398462 222583036010761654 182748756058636622) (.w4 124206311870109010 137154242441681139 88461549591662430 35678471683246550))) (.seq (.seq (.w4 36943601441642590 263430824994083914 122237232681779729 20484148791149294) (.w4 38915352240917914 179653944391048266 182225294201394154 182188563485363877)) (.seq (.w4 51300766653816418 278732895712773562 70442229101168174 179655705408638334) (.seq (.w4 19070739318115314 36662117877612926 218500888661396978 11758278454480310) (.w4 192041879910285322 263393828176204738 222578169747148070 179519516293013350))))) (.seq (.seq (.seq (.w4 26110649329098634 254808600702946826 193867752155317210 257481393282026326) (.w4 179655705462382594 212022488809278450 188240159712548250 352202557954142)) (.seq (.w4 177968414678385690 193834085018571758 123360435170379462 127301278034233306) (.w4 224695438360251466 107599292504676446 352202516275082 177968414678385690))) (.seq (.seq (.w4 117730527636165614 212029656999988518 222580106871248282 182228713003486666) (.w4 273665976701748957 88455467846799206 120683974760269250 194576048193475782)) (.seq (.w4 132366251465578562 137009343131454899 72416844491984742 64248254787684454) (.seq (.w4 193867589123900938 132365757509995954 279443257589436190 127723563534589642) (.w4 212026586173214626 169711682 0 0))))))))
def a21 : List (Nat × Nat) := [(317,102033536486435045175627567236511961933270932736193044517711265798),(286,121235946737762897417256351892369873332424196705361926),(888,686092665962273253152607896302927386181846),(2009,2509115622533876490324541860550218409782542367),(803,152938488262285146101334202),(422,20781268444227494994671763685115059638095942448075819684441057411523968203115406264163492987448508430),(1763,57903057605211514965301353558676730865861785839350363785057488052144606273543),(1598,12856963460457236463827117105628185487428664308333399979901024),(426,862821971435983892083056325813162286706971546885182941920375456653319),(725,35352724951994746846446727024548351362751391858784),(1829,2810171598660738850323761699370927683650666503),(1596,3825074076345047380481580072407697397860564339778599931745583188597771120378630103047),(1871,1557204060962503778388773317387849522695223958032374554631),(786,256695754173515533491576762219007490030480022799258956505434444081894453409648407772846612487),(1294,35357615228734064300220311961555204967681398218424193377316596590445545796599699363200499424087507776413816379958805481141795593015292846087)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 179655705408640057 284081903928939750 42152340406078902 192041879910285322) (.w4 289993385231979458 118434189301583346 26358655866832554 47078135297278534)) (.seq (.w4 38920613791998118 125752886510296138 117732468964920930 179371760829402410) (.w4 47921473622056806 182748756058637042 124206311870109010 263394106122018866))) (.seq (.seq (.w4 91134926162959694 273670581088356346 248197344731270098 74529186908146830) (.w4 92538641740007898 106893586367448974 52431579977156322 70863024094512586)) (.seq (.w4 102952623186709118 121675914799551878 188380811265380262 191059771443710962) (.w4 352202516272434 177968414678385690 218500888661398510 188240181191183798)))) (.seq (.seq (.seq (.w4 264238475261222962 220184606112153946 47361903619676390 254806410327164218) (.w4 179375411512148954 13441239783904558 219481231929180574 36943601441642678)) (.seq (.w4 179516097562219594 127297434149887319 63967995473501526 75367220722337202) (.w4 102110964171087602 179655705408505810 194576048075377650 125613952990910530))) (.seq (.seq (.w4 118438634592737522 282818775440362770 284084098746093002 254805521199177315) (.w4 140251240320533466 273667424217269366 121668647666654526 284081903862223850)) (.seq (.w4 34410455696608694 182748756058637446 124206311870109010 118575167253585970) (.seq (.w4 282815244987993362 38914888378915059 140389941868168302 125611826976725234) (.w4 107597561614896094 40744789484969866 192041879910285322 289993385231979458)))))) (.seq (.seq (.seq (.seq (.w4 70728573416081066 242563338796108242 117730446102041870 219484066700659162) (.w4 116884565200014922 52427529833744734 93383225620760002 262405427154586202)) (.seq (.w4 185145841847834006 121669390586287242 188382872849682342 190919033955355634) (.w4 36943601441642678 179516097562219594 130078456759782858 12463628119121494))) (.seq (.seq (.w4 177968380260850978 287042446297041887 127582392340385314 63966810004851678) (.w4 103654734327777870 276484712287374198 212026508864331366 219483882127431066)) (.seq (.w4 36943601441642678 179516097562219594 135883185445833695 31885354290185366) (.w4 254805521199173399 40184833105527770 179377937068658454 4575254829274418)))) (.seq (.seq (.seq (.w4 36943601468638162 179516097562219594 207559403476028910 77477570113641741) (.w4 33991971129986398 179933568321915062 41306880205852014 37367239942805486)) (.seq (.w4 254806410452076506 126878730667885530 207521320086474250 125611822656588314) (.w4 121668647661800414 190772949082641386 42152340209734970 14567457474020306))) (.seq (.seq (.w4 192041879910023170 76635279870858178 187112816562997394 218500888661398722) (.w4 188240181191183798 130542333479783391 120690404242824810 36943601434957106)) (.seq (.w4 179516097562219594 123081283794542187 28078316742710954 127582392341171746) (.seq (.w4 112103871440821866 52427546992774062 103374848492242378 273813221239098230) (.w4 190775414446690214 36662117877613742 194576048193606842 188243183281051714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 36943601468638318 121673037079712842 192040093283978226 127723417604098947) (.w4 103656993541655846 351983346584542 177968414678385690 76635279819346926)) (.seq (.w4 128250299436173458 129411958216269574 60026894644087774 177971185032175498) (.w4 215822503962248875 102107317872560218 107599554479720402 215859054131875150))) (.seq (.seq (.w4 91978672525351141 122512608578836594 242703235379431514 135319664169131082) (.w4 179375411547934490 352425733593270 70813285811226 177968414678385682)) (.seq (.w4 106934105134142446 224266925072517181 92255195361251050 51724143017658330) (.w4 119841255012371842 68787799017719338 54117565110881941 91973711933150894)))) (.seq (.seq (.seq (.w4 70863595347183026 122512780393780614 254808544868375290 140954068636992474) (.w4 47927907375977458 192041879910285322 55524729632003010 243027127480814250)) (.seq (.w4 132226858198310717 63966951796056102 75230103891412402 70727994664749150) (.w4 17810707667034014 107597523115379678 212023957574192462 188240159712548250))) (.seq (.seq (.w4 36943601441642590 125613639522128970 125471085329061878 77059253221005494) (.w4 140957444423884646 14112196573598706 47359665963336926 254806418928632186)) (.seq (.w4 140104730167935962 118433858516094866 179373641963474418 107597561668898726) (.seq (.w4 191197704231523638 40744084891566414 14567457474020742 192041879910023170) (.w4 77057432206382018 125476101870126762 289993385272083446 106928925519021723)))))) (.seq (.seq (.seq (.seq (.w4 74529186847070709 112100113402234450 58197260043226190 70862916721121530) (.w4 276484712287636346 140954072931966566 119841255012504562 186690629887395370)) (.seq (.w4 218500888661398722 188240181191183798 81986606113590766 57779583053269270) (.w4 51302939907261918 47360460605686342 34699567143912762 179373642034777862))) (.seq (.seq (.w4 47927907443085222 192041879910285322 119841761810387906 242705811367889038) (.w4 52145191568743110 120403732430128570 179936609073044034 122512780368216462)) (.seq (.w4 242984710424953894 121668617629928470 47926949675733994 36943601462740142) (.w4 182748747468439966 212026504603833682 222580106871248282 288304870387289546)))) (.seq (.seq (.seq (.w4 179655705367091190 284081903799437994 16681084162048979 204284499580884758) (.w4 51300766621965910 75367220854851002 138558215732923222 188385926530008018)) (.seq (.w4 76203634920434 96055030183035922 218500888661398722 211041608514866614) (.w4 36943601445442494 124206311883215946 77060361372634498 135222211496185766))) (.seq (.seq (.w4 43700328129560973 39196835809270522 140108312186002506 215825063746408338) (.w4 103375518565604670 35683651399124634 140954068636995054 190772949082641394)) (.seq (.w4 47921473622054202 36943601477026950 182748747468439966 124206311870109010) (.seq (.w4 284080452120551474 123786636590817126 122655420711374694 276339649880591006) (.w4 193869040655992798 140954073073655474 177965837703123954 257396150))))))))
def a22 : List (Nat × Nat) := [(1596,1094410026241464005925325217946),(426,1544923889091888870473011144888362830057701183220393172999),(1533,1440714192313008428109296169622712786080393980789082079328),(759,12656016499440753626914907298966065314921880040739533400301575),(1963,260769826126186359016121175062588717243721536766221106373393664401155663944483978683617632263)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55524729722181813 220297787961969322 22589765098608754 88596948435013478) (.w4 121671267588440594 177968036682339310 140808915880709454 34692008032633475)) (.seq (.w4 51582241799315115 242704914737730950 107599554479720410 207770459281229354) (.w4 88460251502314198 276201360507604838 353306324570022 218500888661394458))) (.seq (.seq (.w4 220223282194091446 47358858509484625 7530853840263514 88454785017515878) (.w4 215821627849378262 34698510482741126 140389941880226898 125611826976722214)) (.seq (.w4 121670820748009134 122937879180152742 177827642838027250 24559050555069754) (.w4 15833360468739410 36943601468637726 36662117877612926 182748760353735278)))) (.seq (.seq (.seq (.w4 124206311870109010 60026890389758002 271096032810704778 219484066700659162) (.w4 75508576863981130 185990524445722050 55523870543118750 36943601441638058)) (.seq (.w4 177968414715483210 124206578159521154 282820832894716914 126875393486653099) (.w4 293227530026385823 126496616026541578 17953012960528137 47499123568348682))) (.seq (.seq (.w4 255508916551615658 179516140574678214 51863660746706278 141093633666516414) (.w4 132759521118327794 291159563292443134 45537122527026285 140249127081938706)) (.seq (.w4 70446502684200662 124206307612888442 51722609717218726 194434541905056966) (.seq (.w4 193867451477854802 188241873332408230 5700561935047791 63441647104233074) (.w4 244819275643553789 7249868560079558 18647805283600138 18929851487683754)))))) (.seq (.seq (.seq (.seq (.w4 259457468965519690 72976070813881322 51863660738184990 141093633666516414) (.w4 121535572363777010 213146928305832479 132927745352472682 19074016458116810)) (.seq (.w4 291082345144584038 51863441705736930 141093633666516414 186834687470277618) (.w4 211765529446247 130541929637151366 66643278938181446 233560912364505002))) (.seq (.seq (.w4 90285845524319606 74529186769734102 179516140571528022 194573368135322982) (.w4 69455563373219314 59322446970947474 118436645960353210 194436203982036582)) (.seq (.w4 51304945797368402 107597523022185902 75514293509496714 140954510953481666) (.seq (.w4 60033289946730410 12463734222982566 138560281388850106 277504625432006166) (.w4 291678781774433833 277464776490557206 202879465541932394 211460593747114))))) (.seq (.seq (.seq (.w4 179376597087231174 122937986499417070 51301651512497314 141093633666516398) (.w4 130926936044278770 133915785627899582 64109677712184682 187112069217191654)) (.seq (.w4 92963044730016930 140954510952957362 192921656849141674 259449622096583349) (.w4 127301338281086738 122941585749249750 193867468658247194 135781974547959718))) (.seq (.seq (.w4 81383341465470685 131949313107231714 133634130121920346 90008983425455466) (.w4 135743457244941726 125615572245611998 64114281915026706 200910171355940378)) (.seq (.w4 282820652341726594 92963044729096290 289995339322557874 193867468658247398) (.seq (.w4 179653235820531622 17947922128670054 141093083990920714 207802952902349810) (.w4 41870852454944478 46233083320795138 35680705220510110 256495582247554571))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223561725740915502 179516140500360398 31882575292337510 133216921285072235) (.w4 263956954193661662 231027001943066622 88596995768785606 121528970921053598)) (.seq (.w4 194573329508666890 72980743680757234 51582099862128414 200910171355940278) (.w4 185846157723372930 51159642619319702 51722609723905254 179655709721564550))) (.seq (.seq (.w4 280001451932355942 41841347110047634 26816682931848574 218503418407879970) (.w4 181344005566960626 23432802571427535 45388069800313642 179092540717602702)) (.seq (.w4 233557721212195814 242703411597870070 122937986500335682 125615572343131122) (.w4 282820338819206418 200904343076014178 51301651512497314 141093633666516398)))) (.seq (.seq (.seq (.w4 289995339442226858 126495872908035551 125893546864741929 208930683538968102) (.w4 212388322154118 286758110921825478 2609525754596879 132789877099922470)) (.seq (.w4 133915802654019258 126637353506116674 2885181034142689 140108282210491598) (.w4 263993826432716322 126456526937329149 2604440503750155 126175210734165690))) (.seq (.seq (.w4 288304608336744158 77478429243678030 74102108105279350 122373404530510162) (.w4 124206582462614914 51159642632949158 52426795402594402 51863660883805646)) (.seq (.w4 185848154963510718 198126882333986730 133915785627897481 135742396510445262) (.seq (.w4 90712700921517566 121810634851027062 124209503068554718 117730742492269990) (.w4 64114556937637158 200904343076013594 51301651512497314 141093633666516398)))))) (.seq (.seq (.seq (.seq (.w4 289995339442226858 292248440586929631 242706031416639694 208928922653493378) (.w4 2048160609802270 259450532629381202 127727613787574174 179514379445669602)) (.seq (.w4 107597561617255782 118434189308141450 75507619123633766 51863660783011354) (.w4 194434511854306750 193867451477854802 179653235820531622 284607999930602726))) (.seq (.seq (.w4 121528970843327862 226482373468163458 278596234206052998 270992080443868350) (.w4 138424002200797690 179516140593811206 51300934186372554 141093633666516398)) (.seq (.w4 12703679035937778 138560208396681422 90004258834810806 120549018315853210) (.seq (.w4 288303994237815734 105766178971124242 52285576862829538 186834713163535874) (.w4 61857594423577934 242708926279386854 75508946118445198 194434511715370434))))) (.seq (.seq (.seq (.w4 193867451477854802 141093165509840806 18934674951182402 259168091290665914) (.w4 198269410772063214 11051927969009281 289569317180612374 284645313345162610)) (.seq (.w4 70445699479046214 125613957283256386 72980743681412370 52426795383719538) (.w4 92963044729095630 121673689820764914 51722609736354802 188239322185928126))) (.seq (.seq (.w4 140954510952957362 280001361845130226 121389822490906394 106474436241857222) (.w4 202879603006971906 28359885967005186 211108390830694 179377846922452062)) (.seq (.w4 64109540276507630 119839708748516286 195697249422347590 62137488852847758) (.seq (.w4 77061181763161446 284081903861044814 123780199457294434 185845466222892878) (.w4 51159642619319702 21646744810491154 0 0))))))))
def a23 : List (Nat × Nat) := [(1963,7068180300116912348834835306644812768781169592504428738504334939793907719),(1962,483242834306057793819214521741836743335965),(1569,96684692831585666245623742850826172952103342006641506294267166816),(1476,7707939609857672992883858328739885),(426,188589341930162215633912493263437620463060461876928519),(103,495232237111092732045939916849),(439,123922940128672030284464266),(1659,57450689546029524968743782281924713192190958018786795344259773168484528750623),(899,31335128185370644270616019543762310226890237176401915276638975864786549669554180243841030),(1875,1520415184130800918603928963584050819253136652749613817862),(898,2119556333827312703309176515085381618144505084380200755104276206869357289069001779528791784415238),(375,1544923889091888870473011144893323657822658171834580074527),(132,2636208135950282318447752338899970678351308797581354999824),(153,14543331731358997586328142496608003369073135066706267392574157775757088161812672691826683860991973043084913065988)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193873254106202725 179655709853683622 60033289982910514 122512482923416998) (.w4 54543136179818174 291262943159713794 133209220311745806 119561953280593630)) (.seq (.w4 18789964589598223 179517252746939806 119841255004376998 285349442029848718) (.w4 270857841202372502 52427173462347110 51441126154634702 51480219022988678))) (.seq (.seq (.w4 46233083146732193 122514730292809570 213853832858504570 179370502555503570) (.w4 68190579529289162 194575326575269850 56929909668908110 113648973035408718)) (.seq (.w4 193590318906933458 54536436184062162 241300829844216302 62141272670804034) (.w4 200905116347862374 204282768697920898 52848698640899978 51159642619319702)))) (.seq (.seq (.seq (.w4 117728487458015006 193874246185328486 60030021440704422 179514418321233126) (.w4 138556875690251643 202874367451660290 181347076481684858 218502078220665446)) (.seq (.w4 122937986554205162 273808376452422346 123780392872773406 242703686396352334) (.w4 121673689798215822 75514293503986674 51301651512497314 62144451064300974))) (.seq (.seq (.w4 140954510953481666 120687878846353322 192746800095074799 270994155043889190) (.w4 25544311764883810 13440943403896606 70946448540926 286760541944217606)) (.seq (.w4 124205135050511338 242706031490043214 134060375543974030 207803055881425906) (.seq (.w4 19210669325354310 102528297501918154 181341153573799190 140811514395427354) (.w4 77061181674815694 179655495083560322 166004985124127259 163893961451442866)))))) (.seq (.seq (.seq (.seq (.w4 162486620926186190 161220026479350518 173182382282314530 173886224336360458) (.w4 192745288404108442 208930000558560094 42015494139745134 175992235795088514)) (.seq (.w4 179378680059993286 188241568374002922 493870931219438 45816875110700678) (.w4 159812595779437382 157842897986458026 155590058788852082 153760411308855606))) (.seq (.seq (.w4 152493735132598534 150523358879617250 148130739970838690 147427920111145886) (.w4 38919943523603374 140671352440822990 134060800763564978 123784593218148846)) (.seq (.w4 204286870517517638 186830628641376398 146865502769190074 200906146977486810) (.w4 75508808624048722 117730523360331378 51863330023345650 52292333007605802)))) (.seq (.seq (.seq (.w4 193870316221433262 121674226782641194 188240073758413806 107599747754431722) (.w4 141097963083079562 142501077222887434 60028857505222598 179657204370575270)) (.seq (.w4 199645002901132571 88461184599656814 244679594874441290 124202373255594890) (.w4 128147172004140170 194431685627021662 125749008297825446 186445816829382574))) (.seq (.seq (.w4 246399892294540121 28640446146748433 24980919216046102 14989266234835650) (.w4 26810712764908246 248757425760177738 95914954214152198 107597561675189846)) (.seq (.w4 93240168832764254 2890863203259798 186447470356008438 39902992828138649) (.seq (.w4 355750031596178 182753931528307038 88738897089076014 67168210900422242) (.w4 91270539755326834 264803877626416514 244954056015544674 76633888331468350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129270743951281542 31884507951072674 184862992531653714 125749008125201978) (.w4 7251934277339610 129097103874527150 189227340734339078 280845195026435658)) (.seq (.w4 129551909687987474 122937986562462898 109425701532142578 68190158572293370) (.w4 60589114469058002 185990524445985358 210901501162132710 180495835486160258))) (.seq (.seq (.w4 128288562349284550 78819131327814 38922804231999030 128146961545364890) (.w4 129409509989617134 205408466906161107 118577937552839946 107599558774689366)) (.seq (.w4 108757245710632490 129551909687991833 242705726517616594 55523870543119954) (.w4 109425478164352334 58056170374498970 93241435794507218 190071653943678358)))) (.seq (.seq (.seq (.w4 179655705408636586 107597561617257702 60068354162499466 47084792329739317) (.w4 47921284556981570 633321019343050 36668586347266058 38915455310431266)) (.seq (.w4 182751397496423386 192043095429160170 191056962436273486 179516140500359234) (.w4 130956316790136043 126598904958746894 67204712754120858 76634326333724250))) (.seq (.seq (.w4 242703939778973062 121671293239625690 122937986562462950 125471158198408602) (.w4 104922372472114646 110832333348211810 211318934394701714 193867468658247398)) (.seq (.w4 120687878921719722 282675257992775066 41876873070874314 219906322022342798) (.seq (.w4 282672063595356246 50456286077584266 120826885610472530 186975450727255534) (.w4 51159642619319702 179655705426728326 47788268283204838 71987571154420042)))))) (.seq (.seq (.seq (.seq (.w4 74383965304979618 138558207117165306 242705915521602890 121808848091551470) (.w4 40322263230251090 127582568437587150 194437084410482398 54961135352878934)) (.seq (.w4 51863330042480738 141095248441836974 140954072931966186 124206578104734706) (.w4 120826417436757414 65937516958254942 50314955653684459 207666167980563510))) (.seq (.seq (.w4 33706832589426278 7108705602568350 351863048312006 37226184706432842) (.w4 123498234838320154 192043095588934730 190775491754530126 179375411638113590)) (.seq (.w4 125053312572560366 219765305432413786 121670258135997170 194573329480619238) (.seq (.w4 49477023800986610 26107704051964602 123782415738150566 275915933969350850) (.w4 130114735237175302 179514886320754330 66361413089168842 109425409449592662))))) (.seq (.seq (.seq (.w4 194434511715370434 188237951943641682 259169542993907315 179378194825287494) (.w4 141093161155236846 140077252191263950 205691075553070170 90145065040545802)) (.seq (.w4 74382037046069754 188380841276016594 25544311794077055 215111300350758) (.w4 179516140574417010 259449622062760142 47781422288835570 29484836858560842))) (.seq (.seq (.w4 2893027726787546 259449780998835558 189511713574851570 127440722927492010) (.w4 188380836874620450 107599747754429898 68190652513193322 52285576902547558)) (.seq (.w4 51159642630458466 193867468658247778 125472953525800874 66359742307829586) (.seq (.w4 26811881205859734 76209571253749143 259453530527172754 210195126202600906) (.w4 130153699121104410 0 0 0))))))))
def a24 : List (Nat × Nat) := [(1750,133595047882559489987436691),(1324,96684692794803528032873983537439369042712703383015551051155890182),(648,184318106236988864574686105310874521607527008320564853111530766400),(426,23021159903584254838124083650321975154182185287711),(1850,849335004708039957060043849224655805872571448224285743299400452079647),(239,6957728764089641363798235874784338622080064767398639878663677821296304135),(1561,4205735833679313150368491500180631645580449827665742677988239471653366564611798981970284345810950),(1924,99564828005686514734129816352757518831210157641996427594599489542),(924,417702707429110285461618453369904900297637629307106278500082972519443337918512645176857798579550431474428990901850191339124888554635464621998084)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 186972899595193969 188239227682231482 111536055150775374 75507223771024294) (.w4 141095248441836994 65939342425132966 218496975810266954 24700724155027059)) (.seq (.w4 124342286197653970 2463118671027874 95919201851344142 133634095755628170) (.w4 130117264907375586 186693984418994278 104923201433703830 75508808668088914))) (.seq (.seq (.w4 52285559667230162 141095248441836974 179655705498813374 107599747755611366) (.w4 65656054866709866 33749760787023698 222577426614787913 49476572745929710)) (.seq (.w4 26810948969372794 275920074431729434 75509002065745926 51728644143388102) (.w4 259455476103184578 77194587646005162 127582568437582502 260435750970920850)))) (.seq (.seq (.seq (.w4 140954072985701762 107597600268686322 65656054866709866 294075020504041298) (.w4 67167996201733678 270147878857279618 52146376979711886 280845212207482290)) (.seq (.w4 122373404371258766 122656004779609474 126883820208947971 213154679717598146) (.w4 179655361938660730 191901387378594794 5002998144271442 47078122234512802))) (.seq (.seq (.w4 129698569877523962 27095692399543574 179378598336594878 66078276027223974) (.w4 191200508728903498 9219768097899482 37225085002515214 271272627643942094)) (.seq (.w4 182748756058636622 222581816230483282 120828960146263498 247875223319938730) (.seq (.w4 136171137288832558 204007590067375550 2463123031394450 127723310221037462) (.w4 120826417422864294 65937516958254942 352125248537562 177968414678385690)))))) (.seq (.seq (.seq (.seq (.w4 193838272611685358 140950950610673302 275530843017253874 2463122965994737) (.w4 127301084777090906 43284343279394454 70727399579166 36944709729714186)) (.seq (.w4 222581914964001754 177968388917106002 218500781267424562 179655705462510570) (.w4 120829071661012198 65937516958254942 289998225548844266 921065578012554))) (.seq (.seq (.w4 135038416796057794 136171437785678818 127723310221035650 280849064749502178) (.w4 120826417422863746 242738995294177110 9641434928579437 6975424404194118)) (.seq (.w4 31877129161212898 38917813336346470 287922502283591955 255509844291945301) (.seq (.w4 8937116125954062 79031901787724682 90426282284744766 90849744769714038) (.w4 121810634852207118 115764437706673578 99996693561284234 188380841404465426))))) (.seq (.seq (.seq (.w4 66079938112458186 68189733384554314 186975463487768018 194437084578645074) (.w4 188237951943641682 75509229568984926 141095248441836994 24244453824335782)) (.seq (.w4 8515337460843902 6967289537695206 99996693561278534 134056308220694154) (.w4 242704219049759714 65656054917434354 194437084461467746 188237951943641682))) (.seq (.seq (.w4 51722609762043742 179655705426728326 66366296571419379 219798784692258646) (.w4 123778623187785809 249598835436486910 6828695477623690 138696882822906850)) (.seq (.w4 138735876952362902 25690864425438965 76631650488877250 131945379044068778) (.seq (.w4 250448556258299426 259453792566446554 65656054917434354 242708505433278290) (.w4 186972899405405694 188239227682231482 111536055150775374 116884045347490726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193867468658247778 218500433328672682 133637888212503463 141095248619703206) (.w4 66363208416564526 289998225548844266 275497912494432138 133913723833878846)) (.seq (.w4 14994835788238754 76213578586328858 31884894721740166 140247211492052218) (.w4 6827346818958786 259455476334264402 99996693530873770 127582830432026694))) (.seq (.seq (.w4 218502898686299870 284081903915044774 66078275972440114 260478537366308682) (.w4 128145273577346225 38914888368297139 74385730548472790 29491399499909238)) (.seq (.w4 182753489353900114 1478862704673638 8937116125954062 189643978183606514) (.w4 115900854391084290 129551909687992110 116885699051984050 75508808668089094)))) (.seq (.seq (.seq (.w4 93241435794507218 128006679158784994 185988501549813238 66078254627624030) (.w4 121669390599259998 188382872849552370 289998264247848394 272401279606955878)) (.seq (.w4 122660819384962583 77060009229092354 352202555067050 177968414678385690) (.w4 179655705475879918 103232539048222310 103272924686524082 126879065629596557))) (.seq (.seq (.w4 283100967703087990 186834721703791810 193872360673576926 179655705498820274) (.w4 273808608363877786 123500975170456862 352202555064450 177968414678385690)) (.seq (.w4 135358069941670894 93526570121496933 128710366680647642 135324740960588966) (.seq (.w4 36943601441642590 177968414715483210 182786603485434862 122373945591274089) (.w4 86908412037860759 17947943646236002 210191814895666298 141093122498170358)))))) (.seq (.seq (.seq (.seq (.w4 54960216262644722 185990524445722050 74489227472737510 70445166943340442) (.w4 56934672837708194 55523870543124142 107599558774689102 129129877730397519)) (.seq (.w4 128000812342775354 54961328603335414 72974159445952610 93241435794507218) (.w4 185005104373896598 182751934514664578 118157477500489638 183735803063932134))) (.seq (.seq (.w4 86946293671466518 99996693557873885 193977515445783538 86911933901901126) (.w4 61998370724977490 51582241594869270 212024168149882050 246932356602732210)) (.seq (.w4 94509529201313326 140955262705143106 194573368072279026 188239996555300330) (.seq (.w4 283941418843739210 129551909687987318 107599554536611430 51301379774975262) (.w4 112664033984584298 26819208430291318 288726928091450782 188241869071784118))))) (.seq (.seq (.seq (.w4 178001567477468618 92964376102638997 90566878113893234 237496094342842874) (.w4 118154866041226670 90566139483817391 112244218008374510 120826739494819046)) (.seq (.w4 75368436257033707 105911847081548618 2463969181374118 132367600001679562) (.w4 271275251985616430 186834721666695430 123498273658175498 252137040984478658))) (.seq (.seq (.w4 141091494644095850 140955262705145722 194573368135193586 65656054917434654) (.w4 129515686972557138 105911562546550294 129554289136569942 93240168832765178)) (.seq (.w4 65656050683155862 118152405089322838 188245060330129066 93103781234057266) (.seq (.w4 92115626081719486 77062426186455106 205308806411127334 2744881405165805) (.w4 135600787138217050 84796928869601066 85112054906423666 205304494246794953))))))))
def a25 : List (Nat × Nat) := [(924,2576148302032094382058983911563271),(192,15970516281092684617733979686281415683900108598003753476939814),(869,133595638178369848693088410),(701,1020139065231148087681026834580),(851,11872446247247282224219544870192824014616158940138652627521042394224050188),(617,1020139065231238177815717453963),(1413,10344660323755616533916964063928446),(1264,1569464772390843733365211234954503149280870353383297638407),(363,64306536327624857403691868093156810913),(920,694218070121004555874876484787886003044424),(2009,306288528141342335941605435720662667231263),(1327,41016244538748647415488336117167104612622425800800),(604,19084228482757397733620646015346967010240186695910113543536671),(1458,474341847542968217749622240980335199530816367053705027742478825734706638904360991)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 63968029832844693 127164998796248506 211461754917953286 120582690875055382) (.w4 79453993899854017 278310747687945658 26955109593976642 287042205935406862)) (.seq (.w4 136588195724856994 47078135227548230 125611826997036114 211038563254998730) (.seq (.w4 125474169107582806 119421237267336578 123502980922809622 26529297919967566) (.w4 36943601446617538 252132342112911982 191618357478102906 111958975197453162)))) (.seq (.seq (.w4 273529259505945198 63968029759444126 188382872906171834 194958558963238878) (.w4 93100715618800798 75367229312271810 55382553231657055 2470513558654338)) (.seq (.w4 139543171889693022 123076623754796402 88738579248257902 253123040778325898) (.seq (.w4 70869320665472306 75368715552886198 179655705470637290 248719459272036230) (.w4 26110560165107338 281833119233281470 2466185367195518 139971440409772234))))) (.seq (.seq (.seq (.w4 65655217404710562 37088015472854870 140956619901439878 191621626159895538) (.w4 36943601439282482 9257280364944382 139545100460953357 191616446257105014)) (.seq (.w4 186835580777826451 191617773447092318 222404100091743670 131804538359185478) (.seq (.w4 88738265838061094 247068416869076874 191616253156726850 188242139559169462) (.w4 77198118155259814 262834984237210902 184439701960826163 105912293854217658)))) (.seq (.seq (.w4 139967690729524342 131806088945148070 66078254637714974 9221911357230442) (.w4 352202354919518 191619920991683610 261984997319449598 253124071780718458)) (.seq (.w4 188242139604655974 179655705559900210 98592565794742323 248475091814647490) (.seq (.w4 95915873459150411 272823639346319214 359220371853138 253962380463114042) (.w4 248477952123798974 249884893231913026 254811078972082974 139263814376166382)))))) (.seq (.seq (.seq (.seq (.w4 85786991918613843 70300035494906338 64953862198036871 194716252992117570) (.w4 231303662055491375 279721872105604606 70300035553364602 261421085275234063)) (.seq (.w4 76072351350331446 34694018035554242 279722048321947074 54397184665390930) (.seq (.w4 50455362645724938 179376596961657938 194573647365477358 125471720790889886) (.w4 60734086886921150 249425818177572534 230007854341229546 103091827484460702)))) (.seq (.seq (.w4 64811196131116638 260863224832530906 121812400275787190 96061885006415362) (.w4 218500605112159770 194573647300071334 38916971451454878 139267370674360174)) (.seq (.w4 289993638512494270 51864909709680522 188523975339874038 21322559663872066) (.seq (.w4 138001330093099490 36382159238398974 70379525833486 253967749178393506) (.w4 179516140446358378 50458218662923958 121814663589037467 2470403037797150))))) (.seq (.seq (.seq (.w4 195416934014852870 75508808661405098 123503436220532162 131664161672856986) (.w4 254806685364591538 218500377541547346 249884888972725634 55808352039669454)) (.seq (.w4 100140476203212682 122975322807799478 227791083113874757 95915873459149603) (.seq (.w4 272823639346319214 65098465099187470 193869659091436994 125471222654114710) (.w4 179655705559898178 132507401279970238 115865967455313970 65094655536338142)))) (.seq (.seq (.w4 248477952056952258 248510507944183346 239187495626149401 51586394866130122) (.seq (.w4 133350623696717622 89444989699559286 55808356395717778 248480000837621146) (.w4 284084102902254366 132508174379718722 74352205244604466 135463549906651086))) (.seq (.w4 65240353739048394 226242120456670634 121670438516103822 89441729771015886) (.seq (.w4 239853053198011382 116889091994224338 206111634452450462 89440376985687450) (.w4 249883427543419894 138981557679752274 192780026 0)))))))
def a26 : List (Nat × Nat) := [(454,23295369904660501820704906831649919959869886128262),(535,130270243592684178398314630),(393,1064700371992993099448906293387),(548,5517325503942852153164167891189767),(2060,37388675488234885282322597956907696159),(459,1483630803426989359444878219895419722048026786811549409310),(1987,94216134657916717565968321402667261669928041140057187789551452170),(885,3825062958947459231420858757701584134540707427382298501703699577440460310212432240647),(1772,2854823455002367892166497963726920577205756000),(1339,348488028311436472883844991815769782485088),(358,50212248236930719377382818454152127540503437934593275772176667034438735216669),(1736,2576175539132138717453917152886813),(891,12857049284697257860825536292888479430732565837795595175657536),(1765,191585237989289778767971423295786211446123935451627646),(276,104491308562346863873557284547728079889037078059708214244513998427439646351367),(1470,78813595602585499086358759004477499804208923712339503644946622669733386744781767699786983486238275134401665760231428)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 31 then (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x28065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f690a0203240607f48e7b1b80355c5478a8e14fa29e05398a6214be293448b08ec119622d83fe87fa0ca6193032505fa0b94161429e053b0a1813ac27204bb089010d41ec03d307720e201560018 else (if page < 2 then 0x28865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a029404 else 0x29065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a229444)) else (if page < 5 then (if page < 4 then 0x29865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a429484 else 0x2a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c4) else (if page < 6 then 0x2a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a829504 else 0x2b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa29544))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x2b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac29584 else 0x2c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c4) else (if page < 10 then 0x2c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b029604 else 0x2d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b229644)) else (if page < 13 then (if page < 12 then 0x2d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b429684 else 0x2e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c4) else (if page < 14 then 0x2e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b829704 else 0x2f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba29744)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x2f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc29784 else 0x30066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c4) else (if page < 18 then 0x30866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c029804 else 0x31066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c229844)) else (if page < 21 then (if page < 20 then 0x3188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a1313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c429884 else 0x3208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c5) else (if page < 22 then 0x3288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc831905 else 0x3308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca31945))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x3388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc31985 else 0x3408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c5) else (if page < 26 then 0x348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a05 else 0x350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46)) else (if page < 29 then (if page < 28 then 0x358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86 else 0x360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6) else (if page < 30 then 0x368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06 else 0x370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46))))) else (if page < 46 then (if page < 38 then (if page < 34 then (if page < 32 then 0x378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86 else (if page < 33 then 0x380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6 else 0x388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07)) else (if page < 36 then (if page < 35 then 0x390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47 else 0x398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87) else (if page < 37 then 0x3a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7 else 0x3a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d08))) else (if page < 42 then (if page < 40 then (if page < 39 then 0x3b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d49 else 0x3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b22763cec71d8d3b18762cec51d89) else (if page < 41 then 0x3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca else 0x3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a)) else (if page < 44 then (if page < 43 then 0x3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a else 0x3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b) else (if page < 45 then 0x3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b34f661ecb else 0x3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c)))) else (if page < 54 then (if page < 50 then (if page < 48 then (if page < 47 then 0x3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c else 0x3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d) else (if page < 49 then 0x4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd else 0x4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d)) else (if page < 52 then (if page < 51 then 0x4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204d else 0x41a0833d06720cd4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05220a341448285050209f413c827104da09a4132826104ba096412a8251049a0924120823d047208d) else (if page < 53 then 0x4228844d0892110421e8439086a10c42168429084a108420e8419082a10442068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836506c20d741ac835506920d1 else 0x42a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b2115))) else (if page < 58 then (if page < 56 then (if page < 55 then 0x434286810cfa19d4338866d0cd21994330865d0cb2195432686490c8a190431e86390c6218b431486210c3a186430a86110c1a182430286010bf217d42f885ed0bd217942ee85d90ba217342e485c50b8216f42dc85ad0b5216942d0859d0b3216542c685890b0a16042be85790ae215942b0855d0ab2155 else 0x43d087950f221e343c487850efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a2873d0e721cd4398872d0e521c94390871d0e2a1c4438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2) else (if page < 57 then 0x445688a9114a228444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c441688251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f243e287c10f7a1ed43d887ad0f521e9 else 0x44fe89f113d227844ec89cd138a27044de89b9136226b44d4899d132a26344c2898112fa25e44ba897112da25a44b2896112ba25644aa8951129a25144a0893d127224d44968929123a2464488890d1212241448088fd11f223d447888ed11d2238446e88d911aa234446688c9118a230445e88b9116a22c)) else (if page < 60 then (if page < 59 then 0x4c32923950629a64738958d58b2acd49a4a52d49ba358483490a5452294a477ea0b155b25ab556896b55262ac655609825591297f4680a51145328d75400a425541297055fca4f9515235148f8a38952ba5b2564aa73529b291651d4ab6d599aaae54d8928559a22ca45768a491462287450a8a0d1412281 else 0x52eea7fd483293a5460a78d2a3243e5114974120925c55650a70556628f053dc8f291e423694b6ca0351de285054469591519a62d52be97054762a9949568c714b125b353faaaf153aa9205018a3314cd28925412924d503a92251689671513ab29553894e944f23e2553caa314d2a9ac4feaabf543426f6) else (if page < 61 then 0x4d28a9f12c029ce495e8d7d45e29195544a3d549a2a1d4b9aa4d930da670482c90d5312a9e64c8ca5f11fca8b35438aa0553f234452eaa22d2feaa774be293b5438298452d4a66529aa8e55314970d2d225a54c6096e130d264e52da980d4d1a6314beca68935625f754cc8f511eba45249d48d912e3a99f else 0x28b64818a775339a9c048bca0cd4f2266d5576930d582251c4902943d25f28274d20918d43ea5614c9696d532ea3b8))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8952 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-8952)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 25, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3929) : wantedMask i=outRhs i := by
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
  · by_cases he31_46 : i<2944
    · by_cases he31_38 : i<2432
      · by_cases he31_34 : i<2176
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
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
      · by_cases he38_42 : i<2688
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
    · by_cases he46_54 : i<3456
      · by_cases he46_50 : i<3200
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
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
        · by_cases he50_52 : i<3328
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
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
      · by_cases he54_58 : i<3712
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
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
        · by_cases he58_60 : i<3840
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
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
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
