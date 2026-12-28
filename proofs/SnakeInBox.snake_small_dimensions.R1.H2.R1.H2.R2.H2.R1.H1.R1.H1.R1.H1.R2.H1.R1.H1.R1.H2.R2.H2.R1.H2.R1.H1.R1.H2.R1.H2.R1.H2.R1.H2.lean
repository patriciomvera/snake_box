import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x498124048810d043010b04281090420106041010104000fe03740db03680d8035c0d403440d0033c0ce03200c603140c402c40af02ac0a702940a4028409a0254094024c09202440900228089021c06f01b005a015c0540130045010c04200fc03e00f003b006c01a00640180058014 else (if page < 2 then 0x7781dd07541cb07281c907201c707181c207041c006fc1be06f01bb06e81af068c19e0668199065c1960650192063c18e063418c062c184060818105bc16e05b016b05a81640588161057c15e057415c055c151054014f053414b050c14004f813a04e013504c012f04b812d04b0127 else 0xaa42a80a9c2a20a842a00a7c29e0a602970a542940a4c26d09b026b099c2660994261098025f096825709582530934249092024708e023708d823408cc225088421c084420f083820508081ff07f01fb07e41f607d41f307c81f007bc1ee07b41ec07ac1ea07941e4078c1e207801df)) else (if page < 5 then (if page < 4 then 0x10e443610d043210c042f10b042b103040b102840910203fc0fe83f90fe03f70fd83f50fd03f00fac3de0f603d50f403cb0f203c70f083c10efc3b80ec83b10ebc3ad0ea438a0e243880e1c3860cf43370c182d70b582d50b502d30b482d10b402cf0b382c00ad82b40acc2ac0aac2aa else 0x145c515144850f143850c14285091420507141850513b84ed13b04eb13a84e913a04e713984e4138c4c212fc4be12f44bc12dc4b612d44b312c84b012b04ab12604901238488121048311f847d11f047b11e847911e047511cc472117c45b1160453113c44c11284481114444110043c) else (if page < 6 then 0x178c5de17745d8175c5d517485d117405cf17285c817145c4170c5c217045bb16d45b416cc5b216c45ae16b45ac16ac5aa16a45a8168c5a01674599164c591164058e1618585160458015fc57715d856d15b056b153854d152c546150053e14f053a14e052f14b052a14a0520147451b else 0x1acc6b21ac46b01ab86ac1aac6aa199c6641988661197865c196c6591960657195865519506531948651193864d193064b1928649192064118fc63518cc63218c463018bc62e18a862918a06271894610183860d183060b1820606180c60218005fd17e85f917d85f417cc5f217b45ea))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x1e087801df877b1de47781dd87641d8c7621d847601d7c75e1d687591d5c7561cc87311cbc72e1ca87291ca07271c987251c907231c887211c8071f1c7871d1c7071b1c647181c587151c507131c487111c3070b1c287071bc86f11bc06ef1bb86ed1ba86e91ba06e71b946b61ad46b4 else 0x1fec7fa1fe47f71fd87f51fcc7f21fc47f01fbc7ee1fb47ec1fac7ea1f947e41f8c7dc1f6c7da1f647d81f5c7d61f547d41f4c7d21f447d01f3c7ce1f307cb1f287c91f207c71f187c51f107c31ef87bd1ee87b41eb87961e547941e4c7921e4078f1e3878d1e3078a1e247881e10783) else (if page < 10 then 0x23308cb22f08bb22e48ad22b08ab22a88a922a0898224888f22308892220885220c882220487521d087121c086f218084f2120847211884520e083720d883520ac82a20a4828209c8262094824208c8222084820207c81c206c8192058815204480c202c807201480320007fe1ff47fc else 0x26f09b926dc9b626d49b026b89ad26b09ab26a89a926949a0267c99e267499c266c99a2660997265899526509932630985260c97d25f097a25cc96f25b896d2594964257495c256c95a250493f24f893d24e092b24748fb23e88f423c48f023bc8ee23948de236c8d723588d523408cd)) else (if page < 13 then (if page < 12 then 0x2988a612980a5f2978a5c296ca5a293ca46290ca4128fca3d28eca3828d8a3428cca3228c4a3028bca2e28b0a2a28a4a282888a212848a112840a0f2838a0d2830a0a2820a0728189fb27e89f927bc9ed27b09eb27a09e6278c9e027749dc275c9d627549d427409ce27349c827089be else 0x34acd25348cd21347cd1d346cd193448cce3330cc83308cc032f0cba32d4cb332a4ca12bc0aee2bb0aea2b90ae22b78adc2b68ad82b58ad42b48ac92b04ab92a3ca8e2a34a8c2a2ca8a2a24a872a18a852a00a7f29f8a7d29d4a7329c8a7129c0a6f29b8a6c29aca6a29a0a652990a63) else (if page < 14 then 0x39b8e6c39a0e663990e603968e583950e523940e4e3928e443908e3e38f0e3938dce3538cce2d38ace273894e233884e1f3874e1b3864e133844e0d382ce09381ce05380ce0137f4df737d4df137bcdea37a0da03678d9c3668d943648d8e3630d8a3620d863610d8234dcd3534ccd31 else 0x45d516c457914f450913544a111c446d114443d10d44190ff43f90f443c90e843990de43710d2433d0cb43190c543050bc42e90b542cd0af42b50aa42a50a642950a03b50ed23b40ecc3b08eb63ad0eb23ac0eaa3aa0ea63a90ea23a78e8c3a28e883a18e843a00e7e39e8e7839d8e74)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x4cfd33b4cc132c4c8931f4c593094c212ff4bed2f84bbd2e74b5d2d64b2d2c64b112b94ad12b24a9d2a34a892984a5928d4a1528349d1272498d2614949250490d24248e9239488d221484d211480920047c91f0478d1e247611d547451c947151bc46dd1af46a91a74681199462d17e else (if page < 17 then 0x520947f51f547c51ed47a51e547851dd47651d146b519d4665195464515544751194455111443510943d50e942f50b542c50ad42a5091408501d40650153ff4ff53fc4fed3fa4fe53f84fdd3a84e9139c4e4d38a4e0937f4df53734dc53664d953644d713584d5d3564d5134e4d2d348 else 0x576d5c756f15bb56c55a9567957c55e957755b1561557155b5561555553953f54f953b54d152e54a9524548d5225485520547d51e547551c54695195461512543150753894e153814df535d4d653554d453394ca53114ba52e54b5528149f527549a5259493524948c522d48a5225488)) else (if page < 20 then (if page < 19 then 0x5db176b5da97695d957645d7975b5d5974b5d217475d197395ccd7325c597135b096b65ad16ab5aa96a75a996a45a896955a3968b5a296875a156845a0968159fd67e59f567a59e167459cd67059bd66e59a9669599d66559916635989661598165f596d653593964d583d60a57895dc else 0x659d96565919636521946651193d64f192c648d91f64719126445910642190463f18f663d58ec63a58e3635d8ca63218be62bd88c621988561c587061b586261718516061816605180f5ffd7f35fb17da5f657d05f397ca5f217b15ec17ae5ead7a25e7578c5e1d7855e0d7815dfd771) else (if page < 21 then 0x67f19fb67e59f867dd9f667d59f467c99f167c19ee67b59ea67a59e867919e267859e067759dc676d9da67619d767599c867159c266ed9b966e19b666d59b466cd9b166b99aa66a19a666959a466859a0666d99a66659986655994664d98f663997c65ed97765d997465b596c65a5968 else 0x6c55b106c19afd6bf1af56bb1ae76b91ae36b85adc6b65ad76b41ac66b11abb6ae9ab56acdaae6a15a7f69f9a7b69e9a7369c5a676981a5f696da54692da47690da4168f9a3b68e1a3668d5a3468c9a2f68b9a2c68ada2968a1a276899a236885a20687da1d6871a16684da0e6825a02))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x7169c597161c577151c507131c4b7109c4170e5c3870ddc1e706dc1a704dc12703dc057011c037005bfa6fe5bf46f81bdd6f4dbce6f35bc86f15bc46f0dbbf6ef9bba6ebdba86e9dba16e65b966e55b946e09b816dfdb676d49b496d11b3e6cf5b386ccdb2b6ca1b246c7db1d6c71b1b else 0x7919e44790de4278f1e3478c1e2f78b5e2c7895e247875e1c7861e0777eddee7795de3777ddda7765dd77759dd57751dd0773ddbc76dddb476cddb076bdda67651d907621d7875ddd6a7565d457481d177459d117435ce57391ce2735dcbd72edcad7291ca37245c8d71e9c6c71adc5b) else (if page < 25 then 0x83460cf832e0ca831a0c382e60ab82aa0a7828e0a1818205f812603580be02e807201880360017fddfee7fa9fdd7f31fc47f05fbb7ee5fa77e89f917df9f737d65f4e7d2df497d19f2d7cadf277c45eff7be1ef77bd9ef07bb5edd7b55eca7b15e8079d9e6c7999e617945e50793de4d else 0x89de27089be26e89b626b89aa26989a225b895224d892221e886e21a886621688522138846210883a20c882e20988222078812203880a20187fe1fd87ee1fa87e21f787da1f587b21e6877a1cc872a1c4868a1a086361868606173857214484e2123837a0dd83620d7835a0d5834e0d2)) else (if page < 28 then (if page < 27 then 0x8d8235f8d7a35b8d6a3488cfe3368cce3328cb23218c763198c4a30a8c1a3008bde2f28bc62f08bbe2ee8bb22ea8ba62e88b862e08b7e2de8b6a2d88b5a2d18b422cf8b2e2c98b222bb8ae22b78ada2b48ace2ae8ab62ac8aae2a48a8a29b8a662988a5e2968a4e2928a462908a3e28b else 0x8fa23e48f8a3e18f7a3dd8f723db8f6a3d88f5e3d68f523d38f3a3cc8f163c48f0e3be8ef63bb8eea3b78ed23af8eb23a98e9e3a58e923a28e7a39a8e663978e563948e4e3928e463908e3238a8e1e3868e1637f8de63748dce3708dba36d8db236b8daa3698d9e3668d963648d8e362) else (if page < 29 then 0x9246490923e48c922e48a921a482920247f91f247991e247791ca46f91a64659192461917245b9162453913e44991224469112443910a44090fa43d90f243b90e643490c643090be42e90b642a907e4179052413904640e9036409901a405900a4008ffa3fc8fde3f18fbe3ee8fb63ea else 0x253694ce52193ba4d193424ce93364cc932e4ca93224c7931a4c593124c3930a4c193024bf92fa4bd92f24bb92ea4b692d24b092ba4ac92ae4a7928e4a2928649d926e49a925a493)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1897 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 41, refAt (1856+i.val)<9527 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1897) : refAt i<9527 := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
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
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := inPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he22_26 : i<1664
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
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4473, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<1897) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4473, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 84514272697458081 122942337379928410 61721487051391886 111961381562293578) (.w4 44688071798096766 128290336018732350 155729928776781330 263398346385726870)) (.seq (.w4 265645472335237238 265364157346422138 128428797380468122 128290336018203910) (.w4 127726767665908790 128325443184300150 249605647445071865 115196900635115546))) (.seq (.seq (.w4 46093415254267006 166143489135153478 109991086747486434 155729928691716430) (.w4 262545975725198438 245661153640908686 242287229099249214 9929163377411146)) (.seq (.w4 261842558932160050 156156281558862858 33430970179227778 236235117666828490) (.w4 122940756667465754 148412420981201934 148693921910948018 38639834572980262)))) (.seq (.seq (.seq (.w4 261842400099106830 148274982132714506 184580417945902095 109990189091722458) (.w4 105908368187658358 5277795516186827 115200559955511314 155586700036213078)) (.seq (.w4 80014332426913610 127724044684561430 105907036676362570 148274441093058066) (.w4 62842438974741451 73960520279459778 257201425839492298 26113459306700046))) (.seq (.seq (.w4 352241023385870 212162689289224206 236227876383038570 122940756675199786) (.w4 252695545588292554 150945717370555954 262545975662153934 77616941737905194)) (.seq (.w4 148274440965787198 263396675631258898 97151764163268950 93381305853348206) (.seq (.w4 155729928783336590 263394077138423358 30019982217386822 110128109185335302) (.w4 263393518961105950 88036582910296978 111958044406909534 128430781521659702)))))) (.seq (.seq (.seq (.seq (.w4 211884903802018830 245661153680757078 263394961976397358 215934204205927998) (.w4 3173081036161874 252697624234499334 110554053917475098 148693921958926214)) (.seq (.w4 264834845575912463 107032863594190189 261423211186688626 3596182799322162) (.w4 493558322895426 237923894748315650 111679949510216714 113505095745867326))) (.seq (.seq (.w4 126741820049399142 211880492832332614 263394111573266774 77576975257718) (.w4 261423700701414178 193028391013779474 225533828734585174 127723799799990114)) (.seq (.w4 113505095745868106 109994058935115110 156154709409729474 217088961034391682) (.w4 126738023198949578 148274982132718406 122935066047714671 113504855344616814)))) (.seq (.seq (.seq (.w4 109994058935115110 7111780940322694 245661153661749406 207910346539602038) (.w4 103519765078020362 64670291134318966 93381404494858026 150944312876668270)) (.seq (.w4 77620042833924298 245665324073553470 110697397418954870 241722410935325150) (.w4 29347608202249290 241160311283974158 127861380634450454 108443013074456702))) (.seq (.seq (.w4 111679734788331398 264801048241180222 245661153777620086 263396100124249142) (.w4 153480575971725430 85219708371669354 64530111991579946 106611497203468054)) (.seq (.w4 108724419326972098 152916569363548318 85077635070498106 109565545624307262) (.seq (.w4 205828793693964630 154323258141511998 148270841893948946 160905846495056202) (.w4 30330047580013642 152919306442053562 85077759624547402 150945734557763366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108723019170517194 252698079541531766 48204460283338086 193025088229281326) (.w4 128285070465763486 263393566202727954 79874178094567542 73120467512235155)) (.seq (.w4 46376788492487030 120124598310994682 192599873634765898 33426319793527838) (.w4 212725587902398466 148552948146700470 156575225501782350 108442854155948226))) (.seq (.seq (.w4 111679734788331398 128424330537929746 61293253042052110 77621477328225626) (.w4 65800430245056050 193025088286426402 126737464900389470 200242299726928710)) (.seq (.w4 189506694030626273 77745388192322 212162689288962062 106471249522789946) (.w4 125896063710076218 84237041219606074 217088986740623182 184303452734686462)))) (.seq (.seq (.seq (.w4 48204460283338086 77621477328227338 93385214181969458 109993844133137982) (.w4 3139491308707134 215685533301933286 1481053045592422 217127297938560902)) (.seq (.w4 65518800632743753 122936633517475682 151085050438031386 108724462254756042) (.w4 64779929932991642 110691806324655406 36806119560124226 165163077028872218))) (.seq (.seq (.w4 33847398193628134 6966520706044694 241442538105408570 110554058212708670) (.w4 151227037730672938 156995977676788002 111819230986964070 14851268931688434)) (.seq (.w4 127722502855921062 211882146366951754 265786588745765206 77620627052368898) (.seq (.w4 128285070526450990 263393566202727954 29629812442632310 29907762100901774) (.w4 107875381461188638 156855197276377958 57633463997110330 155306367541642530)))))) (.seq (.seq (.seq (.seq (.w4 156293741928190310 215683497392935202 226098526710598810 80154752118623170) (.w4 148693921910949570 264803084293705210 193025088156536370 245661153661749854)) (.seq (.w4 218253185060375606 57634597969924457 115199271441859874 165999955571837922) (.w4 154323425688751158 113509322136950662 263394077149693634 195384774393273158))) (.seq (.seq (.w4 83671703228320630 6967409831903258 212166335804804154 18930104896263458) (.w4 195132624241491998 128148142557302102 20477757899605258 80156899597817842)) (.seq (.w4 156012039324502978 211883598135365822 127724061856960854 125891541012910410) (.seq (.w4 127868089319628162 93385214181968030 109993844133137982 120091631167413566) (.w4 150945567046572590 14009296565082171 189503030218260842 175012386312356934))))) (.seq (.seq (.seq (.w4 110693374131765846 92677583927841210 64389967209367286 65657948928541982) (.w4 226096774449268558 122936633517475682 151227037730935130 111679949510216714)) (.seq (.w4 180216211518065682 193025088156540262 127867376306816254 245661153661749854) (.w4 226134484408273974 128429858183517989 180222465001986766 193025088330861722))) (.seq (.seq (.w4 109988715911122482 263394077176041770 93418422896630598 20760667387006293) (.w4 27099832981195978 156858770712497658 93945419591391926 65655449257445746)) (.seq (.w4 127723980324144974 67202204496236874 6263121255796242 148693921910948258) (.seq (.w4 184299050517464054 127862857994800182 64921887192063294 127866727766754558) (.w4 220227023106936950 0 0 0))))))))
def a0 : List (Nat × Nat) := [(911,1135019263934603337),(50,631425892120775445660465438778),(461,38690312214126544550092829),(1795,347130055232801008495474489252669207355465),(1316,129966646840010141653524625),(1542,49267933515891837868679185),(663,918829439390589001),(1564,39880977980335533102678182655737536543)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 220577549277403249 173324163340765302 164453556982187510 163468136907870582) (.w4 60170423936291762 84092086006253030 46515202390165874 66077661722510630)) (.seq (.w4 65515308787763026 220187423393908958 155307570099062646 151086231503309878) (.w4 126738817836454078 148270841811376966 93383238631756106 255657637515463658))) (.seq (.seq (.w4 213401019845905418 250168172153602562 492587683218498 251716374669367146) (.w4 155871301829726526 20058401563545938 156156281558860186 100418771852955778)) (.seq (.w4 74104148267173630 163049467755695446 50634020147364318 183455832246129513) (.w4 35120581285712034 154604892067922894 211880729054091242 120090772174344534)))) (.seq (.seq (.seq (.w4 16819674054461338 45391750760955906 77339091815043622 14425646345685110) (.w4 148693921910948026 80151870277223286 260016429132221742 111678506369224062)) (.seq (.w4 245665324073553470 166710024403652726 7811444028412442 68468790344220790) (.w4 7114954800961454 118713542511104550 6545244663389282 220190374221513114))) (.seq (.seq (.w4 148411038159274034 148693921910950922 155729928776781330 93383032347495526) (.w4 220223509897350706 105907401764313253 91832725310181927 115199597949295862)) (.seq (.w4 171915534420607262 108157741436832826 110553834856975414 156997390720635070) (.seq (.w4 108019430514298414 126735991726606498 148274982133242694 265788984293689750) (.w4 156857387638524986 87615926404978618 103091870274619962 46657073785015110)))))) (.seq (.seq (.seq (.seq (.w4 46233671569704234 65656050571478874 204002371718547278 351845904226922) (.w4 262409619063374798 67207139413787902 148551775590483294 151227042029179218)) (.seq (.w4 211883598135365922 155729928686473558 127862857994800230 61717303578921982) (.w4 245665324073556082 15979581603156086 71169980957758 497131865839538))) (.seq (.seq (.w4 241724253514307718 148552948146707442 156575225501782350 110127524890872854) (.w4 156154709409991722 263396770120538090 202845523316904066 100417961078097450)) (.seq (.w4 128143744687080978 107597325510837514 255374849329266974 108163320393433898) (.w4 20059853200232766 110132331083403538 150804941191713058 109568887184888174)))) (.seq (.seq (.seq (.w4 260016428900745414 126738023199083622 148693921910954822 93383032329017322) (.w4 193979285000363326 84796112894756230 103795317227855242 110834150265260926)) (.seq (.w4 353018584438114 148556100647584726 77762240612995410 171915530125773762) (.w4 109991056781937722 48207380938166574 61721229217172014 128429677829361170))) (.seq (.seq (.w4 121530723258408158 128285628793424478 263394961976397358 103097050149330315) (.w4 72692516040837742 58901192406797298 46233882035685722 266065606982047970)) (.seq (.w4 118713542528666158 105909643792292998 260015870667985686 77759345745270762) (.seq (.w4 129833689643817074 154745578018771074 157000165243816970 128285628837465646) (.w4 148274982100602238 257761549704403059 225253973024904686 108299367805292818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168681222087317178 92678576233583582 70441709273417126 110691445531149650) (.w4 94369770960783178 151086433290885366 108442854155948226 110974784567709054)) (.seq (.w4 126736210769939414 127725990240787270 263395833861705846 1342809960451126) (.w4 30334080554309582 9928553712124714 108442995887378750 263396675536224306))) (.seq (.seq (.w4 253651481847206230 168821092143139898 266349615896795038 125889878978923822) (.w4 148552948104235126 211883598136545614 93383032366502230 126740827839597650)) (.seq (.w4 109991971528842054 263394734451527078 7108070167184791 211880591752891970) (.w4 245661153680757078 148269793806323262 197563606041039990 263393518831869233)))) (.seq (.seq (.seq (.w4 256954813225929275 47922680457664169 84233965951583530 212305862232150715) (.w4 27098458508695438 210476266174611638 61295095493495110 197528687959672154)) (.seq (.w4 184303817801794966 148552948104499518 211883598136545614 155729928686473558) (.w4 106612034097843582 126740827804470846 264696556201123134 178953349435823793))) (.seq (.seq (.w4 46233671600114502 163468600683075750 111676672540609146 88033401452039250) (.w4 102673600730667175 96619281582330314 46374426273319802 100561722250299774)) (.seq (.w4 111679906584005138 61715761677405142 56367058639817087 69598473023096426) (.seq (.w4 153619660932583618 218073397508083987 150519141098521318 30193343065948170) (.w4 148554893821281118 156154709504495954 252520363518660738 125048773843812482)))))) (.seq (.seq (.seq (.seq (.w4 160235877596730894 109988917777470686 88038795949705126 155730555732167282) (.w4 55527129468476734 204704087763256894 213991353195626658 70582687379292918)) (.seq (.w4 6685900519179558 211883598135888898 93383032366502230 222017139635063766) (.w4 154604741746558682 171913215002086442 88039375739881854 245661153661753458))) (.seq (.seq (.w4 150804941191713058 155730555732169070 264238256204913982 109989218414955090) (.w4 155729928753056198 126738023373146274 85537733524790590 83530239878695177)) (.seq (.w4 74945210151278878 178950317089424678 106612034153288042 23298012592441506) (.seq (.w4 19351703352181254 221872665425150322 242004714763649774 70584542686807994) (.w4 212724917751448870 148552948146703402 14428901974020430 156154709490470270))))) (.seq (.seq (.seq (.w4 81844095919658974 108160511574606658 151084066925644158 88039375709737258) (.w4 126738023331727270 154326152987873486 156997270461942838 263394961976397358)) (.seq (.w4 202875359450008295 84373887449368902 153619652274097254 177125222345509735) (.w4 492888317430986 213716720335914014 108019430470258810 211883138542928282))) (.seq (.seq (.w4 32163053922357590 125892816555673106 29346264005675750 85501324972723778) (.w4 154604741678143654 154323271064947142 156997270461942838 264658730340388398)) (.seq (.w4 128288940211505062 245661810917576210 5277666556287207 10070622424072462) (.seq (.w4 156434243200945354 6021065505445854 162200361203990917 232431627791827270) (.w4 109427213280283638 156713742424279234 125083752193921150 0))))))))
def a1 : List (Nat × Nat) := [(1816,282284484690467954865180237853),(1515,85406205044230723861314406154141802525),(1161,347130055293660620334190181046798009876544),(1773,2596430713752104282226710548946975),(1592,90060389637757998425688429770346692771),(1564,8855355969426812575817),(1709,25922258352683108543499335039686271005),(654,38690312214126545758396445),(1825,6368991086773682349099173913313309),(1880,7526974223337611075657),(1577,12706337548465187083966006342334833615272765553151666577088576),(1092,131780773569807669327921204),(494,15895647971890964092921051127205364337529237749774),(607,9408758291638099124297),(581,856082396948933325415891621000947211916396486764429051070653057728574),(697,61660566869591152413597727),(729,91057310634587314421121694578009940032),(1593,505123363795690729918980939802),(888,250879300706859060603273575673349198102165952949777809943738941069270338739418835829193206155662814560270)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93383032241458657 148695717155379078 46375156482377234 106611643286096742) (.w4 128423853701141270 222015997173894566 88033182453403846 151227050680190886)) (.seq (.w4 150804941191713058 77762214816584046 245661153661754722 175114289692745022) (.w4 128144998620004638 166707220887049554 165577657213191094 84232797859417058))) (.seq (.seq (.w4 148553158664324626 108441608620151122 211883138542928282 32163053922357590) (.w4 46375156482377470 106611643286096742 128423853701141270 222015997173894566)) (.seq (.w4 88033182453403846 151227050680190886 150804941191713058 77762214816584046) (.w4 245661153661754722 120088079229459774 17247130605523586 30330296688119354)))) (.seq (.seq (.seq (.w4 147281990067362842 108019430513118690 211883138542928282 153619648045191510) (.w4 70584542755359478 98168240071705894 29346264005675990 85501324972723778)) (.seq (.w4 61718106806098086 151369888266652102 154744225107349706 155729928694206654) (.w4 126738023373146274 125084967769152326 115195002175296369 120125199598816826))) (.seq (.seq (.w4 16819149928464946 107034238040211458 101545244093912934 224266856367457570) (.w4 156293741928190270 211880729054088262 32163053922357590 125045617092137226)) (.seq (.w4 102669413012672786 171914095555186170 122938115263367446 151088469139983362) (.seq (.w4 68893687109456170 154323271064950898 156997270461942838 264659219966660142) (.w4 121534318178274878 125084967769147998 222438424451550549 44824905192899110)))))) (.seq (.seq (.seq (.seq (.w4 213717600594494494 100279276537976718 125892816555674358 171915521535970022) (.w4 108163320390945046 108442948645359806 68894254091669870 122934636413127110)) (.seq (.w4 264659219879106726 155729928667469938 151227140813557266 109993844159090886) (.w4 156154709490470270 263392818769236098 53552354930954358 57780661092288830))) (.seq (.seq (.w4 46374615228942686 156857391902295326 152914049289618974 150804756526599222) (.w4 110976262068441378 126736481334004694 148274982124198726 85363525334501907)) (.seq (.w4 46374421996047178 154745586533992410 46235320977361787 110697557432667478) (.w4 44825957459887210 176837979143474266 35255958497726626 492604849587162)))) (.seq (.seq (.seq (.w4 212168242678268658 14429000770198238 216388576445924142 153477385848161014) (.w4 48205358028229590 156997270381988294 222017139621432702 128288940184635098)) (.seq (.w4 154323378443193902 211885006881231050 148414173452243286 156012262597791298) (.w4 265786588708278398 126742185026194734 148274982116072262 101829811472079015))) (.seq (.seq (.w4 46515163762592642 107881476073653874 90710557690501286 81842472328437122) (.w4 264659219879102846 220187054033799622 154323258183060534 157000165243818286)) (.seq (.w4 263394961976397358 27092182535605822 212302726789401646 492832493082618) (.seq (.w4 254250061855789158 109991971419133978 126737417681440890 1626532151761734) (.w4 20904054799144838 93383032433085594 224089483941453118 65799459611018530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210020206202395442 156154709504497650 105909647066108034 177369108787038370) (.w4 66782190977878358 252138123250304842 38357191167118414 210895450570689738)) (.seq (.w4 128424330610678286 122936633517478158 265786588620855122 127860645980079810) (.w4 156575225501781046 108442849860849962 155729928776781330 211883752611581502))) (.seq (.seq (.w4 263816044865458518 263393059280984178 196687603311415414 107595414232304298) (.w4 61156423804324690 91696308622400398 150804756526599222 110976300748050722)) (.seq (.w4 79871404479941590 96337639073580346 46374623824381214 46516954740492114) (.w4 263992958955751254 59041191135222013 20625069739708782 82686790053858646)))) (.seq (.seq (.seq (.w4 110691849272104390 173322003169089382 155306144196922874 154745470648127082) (.w4 156154709516681262 184296061075656834 56227064079779706 47079256193829702)) (.seq (.w4 46094467427796726 65936928535676746 152913297628530350 46234861378539786) (.w4 245661153773160270 148270841805999406 263394918991073610 7952971620061451))) (.seq (.seq (.w4 115193756632416402 153757572293395214 156856614624102734 46093677146736982) (.w4 247911093696267554 107176105013479646 10492689093692838 156434500855469174)) (.seq (.w4 127722580098486474 211883752611582282 263816044865458518 106611497253148786) (.seq (.w4 245665324073553458 155555734457618550 122936251308116190 212161976472210855) (.w4 209628585542091602 125893435188642358 184298114027429250 1622104040082390)))))) (.seq (.seq (.seq (.seq (.w4 121533540776877386 126738006066268766 148271726530859338 245662055630704766) (.w4 148693921958926214 187006413147508243 263393759492902325 122096297464860207)) (.seq (.w4 50881504897731642 46233671612565978 48348397520226122 154604922076206274) (.w4 108442957238178082 128812807036932306 263394961947303234 123498526982705623))) (.seq (.seq (.w4 45251059444063550 157980572061238526 66223909777901374 46656193313180486) (.w4 154601687931880738 154745483529490630 31317816136404026 110273291919363302)) (.seq (.w4 38633469423850794 30329850011516938 110129715503110074 108160034814628158) (.seq (.w4 92396572774435266 126736159284989502 117415720574197054 211322417798122042) (.w4 150804936939475066 151511944346800430 117558648442916370 213717884154879298))))) (.seq (.seq (.seq (.w4 128289880812622822 211883598135235778 126738646042352958 160622129499277174) (.w4 263394961958307078 69595961670537687 126456432199795498 77061765670437042)) (.seq (.w4 263675410427218030 109709637636525066 148697194678914070 71389037234783) (.w4 14989412462167994 9922184172867026 117447751239146770 150803068525677966))) (.seq (.seq (.w4 156154709504495918 108865350050188818 93419045774104542 263393518771445061) (.w4 93381400254127431 263398256187612258 129697637955177055 352872550695826)) (.seq (.w4 251008671491228506 67205455841136190 160654692867576806 263393583299498330) (.seq (.w4 242423966985063954 128285040356298046 126742146396263618 110128491390208579) (.w4 31321661281338790 123500747404024554 179269115397344618 0))))))))
def a2 : List (Nat × Nat) := [(1492,49267933515891837868810257),(900,112157837238345),(1328,77076658875813818021470353),(907,5111598070406722104087468411568159),(1519,5111598070406205590749804916752415),(911,9372080986169405218913),(1783,345768759895618551653943215844480543735839),(1141,623984045235439435435473444895),(1873,37783138229566056593481759),(663,41874596840266843075769712530218885151),(656,188587697584676886199441918234072931332810302739021854),(1273,56997327530888169493604278115192681253545705487506579524415564729174534144030)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150804756526601189 126738732041571338 67204969428914542 92119207048745958) (.w4 154603715229326626 148693921910950922 260266058007383614 117591250348870714)) (.seq (.w4 154604046042471146 126742146396262590 122376204869864831 119699546920649294) (.w4 240873639558188110 60030704255702330 46374555096254902 153197684632519966))) (.seq (.seq (.w4 260294300495842494 45248200115029338 123500747363517306 148553158629592298) (.w4 150804936915226970 263396675631255854 107316958541713750 108723577454399854)) (.seq (.w4 93382143282973802 228629353391493643 1760599469923034 109003235686419894) (.w4 108723418562892298 211883598136543810 93382671589249366 119385534356198718)))) (.seq (.seq (.seq (.w4 119280727287339754 162483300811738394 191335465247902730 60171294746189118) (.w4 66079611638059498 45254500648426726 48063722805986170 118856380301379446)) (.seq (.w4 151086446282083754 126737417677115582 162524652887804510 91416040389811437) (.w4 50878008792648762 119278747310166562 154604668712194366 151511944389660862))) (.seq (.seq (.w4 126736790617263082 119557117125366307 50039527990430798 10345676527179374) (.w4 171069962705243414 50882479784660042 38498873556272930 351858836047134)) (.seq (.w4 34552112243347950 250730357552385082 148553158607575786 129835111304466770) (.seq (.w4 151227037730672770 107316958504227118 156995990662878526 231555395507259842) (.w4 161498812710850846 98871304696825506 50878025865038182 80151470875674038)))))) (.seq (.seq (.seq (.seq (.w4 128285860734372398 155310860103255302 150807715776630378 263396048583069906) (.w4 202036014511788398 119282277831607642 212276790367910 156293742024267210)) (.seq (.w4 20057774397657442 50881367503995290 148693118705141022 88877139169579326) (.w4 108444808327794946 151511944386253102 231555073412894226 222859614627104830))) (.seq (.seq (.w4 119277819626980698 220187217220537918 60027749363680746 46657069480872122) (.w4 89159924072776998 110131759860353502 155310860100245482 150807715776630378)) (.seq (.w4 126738731897262382 263396048552004654 173285432496689674 110832573915793470) (.seq (.w4 161075775612980142 354556028585254 110129882841420034 48210533417554082) (.w4 31315472216824790 155307364009315606 156575225501782142 263393518873415870))))) (.seq (.seq (.seq (.w4 161114030948815058 31173553541945345 192462099588382770 211117005668838) (.w4 251713570098971606 156293741928190074 14428902029332834 148693921958926214)) (.seq (.w4 125467850985999515 227224473939804486 173320482517747818 1766157179092998) (.w4 120545608084161882 45391754968370442 60027749377312006 153195468389811778))) (.seq (.seq (.w4 161080628883557434 68048665198528802 156715932853275674 154745470649962834) (.w4 148693921910950922 93382671568802002 156997627045418302 149815071418910907)) (.seq (.w4 119276402446637590 156012039280723662 125155728429091850 238621826724336702) (.seq (.w4 171070263299211686 121670936738334830 353018573690210 149818417240802262) (.w4 242427975418711634 117027153639179526 162486345969503538 156012039324895838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 151227037736046938 148693921910950922 263396048583069906 64954080068340782) (.w4 263393896794625218 33714356332367378 150519665301979146 1766904668950714)) (.seq (.w4 122660711897563314 211883598135233770 78641609396919614 252834908599163933) (.w4 126597968678290266 64950404797635146 154608121754222770 156156281558862858))) (.seq (.seq (.w4 71387945734274 262405491766925954 236794412711740210 154605089571280066) (.w4 156156281558862858 120795176855212162 263397435802060986 120828839730911819)) (.seq (.w4 50033592349657275 119703094372665086 255791018700377062 35677952118168734) (.w4 6270942164091294 116323277433536794 148693921910950922 44968026350619626)))) (.seq (.seq (.seq (.w4 32764688564034122 192037872757311237 20762312255412374 1760307618847902) (.w4 6404000493142298 48349033232010510 211883598064452514 87895099256282430)) (.seq (.w4 32763876739059218 1759663166790817 122660711897563314 109003235686419818) (.w4 156156281558862858 35684818663215234 108441784675147026 35684818515893566))) (.seq (.seq (.w4 186973341833043218 32724771077555974 108445461102135482 236832766779006270) (.w4 177401526163278173 120262071506507090 128986541692750050 35684811180940446)) (.seq (.w4 9922184056734110 117026934684065042 155732789216742826 156156281558862858) (.seq (.w4 72415383273574530 50882282299917710 46095223334044986 168816620969591590) (.w4 212726713153951606 79868720104540730 121247745002374862 109990034487315734)))))) (.seq (.seq (.seq (.seq (.w4 156012262656512122 151227033435967082 263396675631255854 107316958541713750) (.w4 126736790617266326 166425441034470307 126742146435715370 262407858293611623)) (.seq (.w4 154607799629585510 156156281558862858 46234972063371394 166143965876654338) (.w4 115905329701525434 154605837057854734 211883598135365822 151508443992890686))) (.seq (.seq (.w4 263852397430115858 60029828092855949 153195468389811778 91692919889792058) (.w4 252836368863792234 263815971822443494 108442957234770238 107316202630094142)) (.seq (.w4 73963495673270638 50882015893325882 65655444997866810 129550728563724914) (.seq (.w4 109987822645087554 87893836528946794 22031960333910235 169518796673848314) (.w4 2604169692381414 30188206284931110 108442987303732062 211880733254025266))))) (.seq (.seq (.seq (.w4 118751793578188094 155726106184980461 148693921910950922 60029828090724423) (.w4 153195468389811778 118680790251278526 110133559500276726 61293974424587826)) (.seq (.w4 122656455690880346 45388074178645274 155304817214031102 126738732041571338) (.w4 32761441656966122 11470107464106457 119697287535591838 116323221469334934))) (.seq (.seq (.w4 211883615233705882 251325244881572182 85922072923148657 65937529824806186) (.w4 48063722805987142 251287784152960306 129833689669769366 154464008553042050)) (.seq (.w4 33432963042745662 14854335584075778 120964174042432298 211883598099451254) (.seq (.w4 263396770120929622 21603991545811074 351991921579906 149821045718319110) (.w4 76328046892198 184337456074916126 0 0))))))))
def a3 : List (Nat × Nat) := [(1273,23020959177816670017490936015692137888263864418334),(656,23020959177814343868498312412914556225908373815326),(1689,5152356008260006390314455204962349),(863,345768759672385763435493147542813831176222),(1160,188590712087932236611222199671423108209001564683468830),(1639,188590712087932236943529225857470506435225687786094622),(1564,1544910417060649130256203065312594830414588102302692122654),(806,23020568880744467708517375246066547977754528571437),(1144,41874596770938875186081831938314067998),(663,5111761489676722297673642907803721),(1154,2308366715415798160142387210243210907148976159),(558,4198966396571085260841291740463148),(449,1940377193726767273326794534192581922070462495),(1682,18910329708078877264895858467706968397097371811871),(1573,23112146915405223154731452361766282078608177872927),(1817,42207187641909770287143390990163099678),(1796,2832476415283160083080022174743960336638124048),(1874,154913420857082519949776842783962376090524294628876318),(54,23112303046486562384296185025089577101078703751198),(843,2078203150850485479282248438397268003727498571540441833488),(17,10425562139186844922720521233342480),(908,20280766290509852308328567100573125987899567849502),(1785,23112146915406552707273034986142258607184832593966),(232,253199992108044101002200251315780038524959),(1309,12714346134633654955980916829931165260988965899347711266881063688397529170217198478028477985514938374)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 6826638087756889 14429155340256142 32729268051313210 156012262656514014) (.w4 211883598137069914 184335463151770942 62142535425790509 51300740895933842)) (.seq (.w4 46233684454345586 177402174688528726 150945567019829302 105308723067685866) (.w4 186132262780734146 168815474240981738 62138914695091386 45387855140553802))) (.seq (.seq (.w4 212168285846176606 80153901698714410 109991086759938606 108442197030408318) (.w4 156995062808645842 61292647323077058 77342918687001878 121245541817322542)) (.seq (.w4 148693921910950006 93381692443528422 212729865659909863 148409053739420218) (.w4 108442995894194302 156156281558859958 84937274567004290 98312069907286970)))) (.seq (.seq (.seq (.w4 186693430142766450 45387855140553802 212168285846176606 82546439000754986) (.w4 62138399354719258 61291371847290258 116182393785353562 151086454859043134)) (.seq (.w4 156154709504495822 111679064769106050 77342918687000758 109707721956067446) (.w4 62175576762291518 126594841859003705 73964303010336038 152634803499374958))) (.seq (.seq (.w4 190212129418315154 25828733074476082 352640438436562 110695633101849558) (.w4 162341201968958470 16823900153909786 213287665753850078 109991086647739254)) (.seq (.w4 154322618234245242 107316202630091054 6966945926417510 215403263706208134) (.seq (.w4 191161649122446346 117589708471338702 120683867469026399 16683862749023506) (.w4 7811444028412442 71917143654518 1760170138341894 173322058764325982)))))) (.seq (.seq (.seq (.seq (.w4 97604589995493034 46374421978088870 161498980242490654 14433527611068674) (.w4 87892457906569786 129834862195446126 211883598135365822 126738731934749014)) (.seq (.w4 251292409791188070 93381692269201558 62178823690456110 59181524802540349) (.w4 158545627699025238 128990832440969446 61297749868350522 184297637340056962))) (.seq (.seq (.w4 78463510076656662 93382731652597878 109991099675642926 150804936932789866) (.w4 191336483138113838 110832761810427198 110691441343137610 166282792214660898)) (.seq (.w4 156575225494572050 78500949213122758 237783994788285709 190632293157245450) (.seq (.w4 492591982642110 212168285631742810 186973668376513594 213853295808022390) (.w4 211883598135235030 126738646042352958 119423157061719999 92399845551574590))))) (.seq (.seq (.seq (.w4 108721786528797670 108442957234770238 179270902113443134 263393029160111381) (.w4 42437392922348099 35958430664688566 27795729154245498 263393583262141878)) (.seq (.w4 186268116859262127 179232011179723882 213853888586521918 161357366681572327) (.w4 260296001302889770 45254500616570694 67203617478084830 123078560775605838))) (.seq (.seq (.w4 151086446329926630 263393518870139070 47506329591320082 78572173670814062) (.w4 120825184751256830 75051086503288126 224693101789645686 126561896283572422)) (.seq (.w4 166425788890678018 150804936968441102 126740634633701954 104922362911628606) (.seq (.w4 61859857843816530 236792754847680718 126739577990880070 123641115591377178) (.w4 236832534978041006 72274328910108985 88878281735082242 84093791152704426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46092938376319214 74945003984329266 187817912778033358 236791650964671902) (.w4 186269615743896514 154463995671419718 156996076458021166 126740634633701954)) (.seq (.w4 38497927720049982 48348560668036174 149818606247281622 44973635556546490) (.w4 154604892067927214 211883598135365822 179232011205022038 186309288359696318))) (.seq (.seq (.w4 217798335040787869 152773109944486826 235947805872817442 79307861828503638) (.w4 109989579287497518 154607627962224234 111683235185365286 262376935485673838)) (.seq (.w4 122378317903758590 257902274217971102 6262871932601334 50739414586425626) (.w4 92399845596006262 211883598135235558 126738646042352958 182329235550083006)))) (.seq (.seq (.seq (.w4 109426916926881922 80016926710499038 156434500898065346 248865990738123590) (.w4 153058944341312766 46375615979131250 64389370207995170 155729744025028386)) (.seq (.w4 150945494014954550 263393518873153738 262546087440093394 251147454650159911) (.w4 115341224385120338 9928751300152362 123080197082385426 92397732614444990))) (.seq (.seq (.w4 221493660431487306 86064180487852401 75367216422651170 27095812860742446) (.w4 129833689599252630 117028485193732226 92398913731890602 44973634628589502)) (.seq (.w4 261847360773754450 155728850625826046 263396675631255850 92435871818649942) (.seq (.w4 121952158352082033 109428059526857854 177260668322384850 90426625927353910) (.w4 84092201979020114 46520214761442162 44968438628680990 242563069138765654)))))) (.seq (.seq (.seq (.seq (.w4 67204021222314470 120826679358326110 156434475121447242 154745470732931426) (.w4 156995488010408146 126740634633701826 45388073222511934 126742146357861706)) (.seq (.w4 205411026610585819 46094673547694574 84515428043392298 129835072695896410) (.w4 263394811743244418 61295967318773970 35683474292837314 127860452802494926))) (.seq (.seq (.w4 118011693402885534 156154709511831602 110696757495304322 187821250093583766) (.w4 154745582317276202 1764688391507046 148693921958926214 27098723731213250)) (.seq (.w4 68472441120034206 70882153401370 48204460294605358 116323135570903110) (.seq (.w4 92397436158935258 126740634633703790 263783765052431678 44973343546607478) (.w4 263397612032298090 157105624912563178 46516362035008998 161216805164746022))))) (.seq (.seq (.seq (.w4 67203617478084830 92401563596033330 148693118657171786 218040374799569190) (.w4 176274492300001930 156153004419253034 214979814246517770 79311275409510530)) (.seq (.w4 192039830301936682 177124784259275958 9506306784559914 492591958786598) (.w4 30329850080855802 64393875628688674 14992500424771362 68051740472837142))) (.seq (.seq (.w4 261842399886122102 156012245447675278 154745483529621694 126738873727519754) (.w4 148697194678914070 84344656965475654 73818734789461286 119559994666325330)) (.seq (.w4 9506435680771254 492591958786598 255937597265609562 148414890573366198) (.seq (.w4 214979835848757586 108446225578393778 211880591752891794 263855644463927638) (.w4 163891010723190105 7708356143155534 0 0))))))))
def a4 : List (Nat × Nat) := [(1888,2576148304148452611803313858797597),(894,68791747718558428547650840913187913758),(1153,68389655899949727178884463041054487484619000579740476992004122365627511364667630961401885),(663,594269556501350838935583727689),(1273,626460229353579318228305453129),(863,542280306239451609463522615441),(1646,23295503671016744575598242990198789452360520900666),(1225,347130055293690332406733031047002392895561),(656,3914970566113000729029581589782574),(1723,15769931033927753688556936456717016303949105676967493555707930),(1519,133595711893288549560574115),(1796,2810175680886107930478950148738979437331447839),(1874,144436920401428856708210546517026923141802425919463453),(54,27119825920464747963403771698122865876252845479443379977683008)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74944119229317337 121108308937872602 263815774170972970 151508628674779974) (.w4 256357065316961810 148693921910948122 30053927599054142 19077791609979790)) (.seq (.w4 148549288894077002 156154709504495954 36807391083173854 99152345929914455) (.w4 83673438459336026 97604590040844766 46092938376317270 79307861828241498))) (.seq (.seq (.w4 121252417975555290 263815748421490774 256354458287016898 116186787433218226) (.w4 150807715873625062 211883598135365922 151508443992890686 92402207872716306)) (.seq (.w4 116463241648970771 116604550482821802 184722843360888730 10066310379145274) (.w4 249605728858606598 56370593428868342 46375568721512538 153197684632519966)))) (.seq (.seq (.seq (.w4 117449022580261774 215399337974111454 214984560319470690 245661248176196610) (.w4 151367783809093822 263396675631255854 126738731934749014 13412962894547522)) (.seq (.w4 121108330330522298 114633250557203586 10351526208799110 234965138937413634) (.w4 91692919749936078 122237030683967502 45254500820916950 116182522632799578))) (.seq (.seq (.w4 109003261411659030 148553201549777310 148693118700556626 126738731897262270) (.w4 252837717626392942 230782334740138590 45249651643977021 73260615674727534)) (.seq (.w4 119278820324608030 239893768622768910 87898058445754826 89017881106911714) (.seq (.w4 46094093823447298 108444808327795182 155308609557039682 1763086363594942) (.w4 148693921958926214 128290241708726947 211883597992893090 92398698883652926)))))) (.seq (.seq (.seq (.seq (.w4 205409630821980835 239890633159804166 252839813565847430 110132013155943846) (.w4 129833152754817002 150804958415360130 239926101032901950 115621483896706321)) (.seq (.w4 27521349537300774 108445611489820686 108723577513647422 52533732571808314) (.w4 83672386221705234 107597273843041546 48205388007543362 252839813649206590))) (.seq (.seq (.w4 129835261525690710 60026259062591618 84936699950335270 215402086882413034) (.w4 150804941175327754 156996536019524926 262799397200398234 263396675631252742)) (.seq (.w4 237748824267886934 211880342650821282 92398698883652926 38211574592608931) (.w4 45254754169720994 148555460781346058 108443013074456914 263396048552004162)))) (.seq (.seq (.seq (.w4 187816770293373343 153196658135731242 239924679401738430 98589817001675081) (.w4 46234852698818026 181484158868588910 493760213224522 212168285631742998)) (.seq (.w4 109008505605524266 105910223555201254 245662064220901694 92398028864424970) (.w4 191335465365344622 48209631464594750 46235410136008398 106470879989143318))) (.seq (.seq (.w4 39619834321114034 25263712859789222 265782942206722810 151367783896911222) (.w4 156154709417460762 211320098362298498 151508663029010622 26110671854178606)) (.seq (.w4 21744863221712106 213717269882142738 38638318319373338 20340215787622754) (.seq (.w4 212162689261574870 122231880979647034 46235410020277566 83249194410514198) (.w4 26813740743331182 121246555498941834 79589465624743282 110693683271896114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 192606646701982274 353022914528490 30329850095271950 92119160990799734) (.w4 237779716797301786 148411278614005454 245662064220901710 151507215630930110)) (.seq (.w4 191340331474029122 126736958189671398 166710024357125438 7811444004159694) (.w4 68468790341992566 125890510266242990 1759418349460022 105912216442573574))) (.seq (.seq (.w4 87895180856070266 211880729120021522 230742520457269590 50879168366314794) (.w4 161497674585410262 75228927160815210 88877139144017474 113511357908586754)) (.seq (.w4 191335465215921162 151511944386253102 33819439144570386 108445611619975182) (.w4 204424329763331390 110412401567274846 205412340843745526 107317053121304174)))) (.seq (.seq (.seq (.w4 50879168387418562 129835261525691246 101685504803541122 154745543601358118) (.w4 126738732041572542 162377747693113710 13581899932833793 52425262137672062)) (.seq (.w4 192603996713456926 13863812991221794 218276833591306 495950750221270) (.w4 241720478238054250 148412464061422578 156575225501782142 110127524890874046))) (.seq (.seq (.w4 211880488436567362 117587122994614614 263393892492449770 124623559342460411) (.w4 163895314303352834 154603994471793410 110127524976202030 211880342507034602)) (.seq (.w4 195805775677952342 151926958582336578 115762526375575846 79167390626940966) (.seq (.w4 111958057234272578 162342782431858170 48204460221596534 237779630965592618) (.w4 87470180904667978 46516306240276034 88878440506131750 260015870691054062)))))) (.seq (.seq (.seq (.seq (.w4 179232655512240698 87898277601545318 129833689669374318 154463995671419718) (.w4 156154709504495918 108864315001999490 263396048552004162 124203069111442451)) (.seq (.w4 42861735845495078 111538387269517326 199076413568648154 128992571858948554) (.w4 242427975205458402 148552351151228166 154745586697048402 263393780808354826))) (.seq (.seq (.w4 40743791865073994 115340846609924954 120261204033215594 219205847234969602) (.w4 125192556698468634 80152432926330162 148413774090931250 148693921910950922)) (.seq (.w4 257237696968068350 251572050811881413 192039822801174822 5700016473705818) (.w4 492583356930774 212162689288962902 128987280380201530 153056857016704142)))) (.seq (.seq (.seq (.w4 199500185240409446 62841859137144790 85641650124164002 46092938376317010) (.w4 166283303204357930 129833689638045582 151227037730672770 151507215630667982)) (.seq (.w4 93382143271177746 263397925474735422 109570986380857674 59181829762782014) (.w4 80155864592352546 158545627623001026 161361537031150814 118856169972762318))) (.seq (.seq (.w4 160659644966305842 92397483497950462 109991099675642462 154745470648127082) (.w4 148693921910950922 93422546105339410 67203531747428537 263393518841826702)) (.seq (.w4 104922994184392210 98310072778164566 119700998452480966 17241650357672090) (.seq (.w4 492592049884570 251852520800453410 214273751614555286 6691505559115638) (.w4 45248200117256606 186973522227826078 221633856798134394 0))))))))
def a5 : List (Nat × Nat) := [(1557,155187536831846411299426826365602032246810),(1704,190836766240242458725070650553058577480235120237559838),(663,72542670322731466483310665),(656,343039023545627854575346880574494375002156),(1574,1169825414616729922397543651766398218979024145796614207233517137543006242518677932509908771095183144446582795)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154745470648129689 148693921910950922 109709663327031506 77478807056484498) (.w4 263396048552003746 11477824637340778 122656374013493662 67204240306277782)) (.seq (.w4 156156281558862874 189931456662573186 86767528631144942 51018892202542366) (.w4 150804756526600510 123605567258693842 118009765043706010 93947318069693878))) (.seq (.seq (.w4 77196833878776854 191335924763789466 87893411232816446 250447713366937106) (.w4 118011654605309190 2182610153049502 165302251214536742 30330485720154126)) (.seq (.w4 212168285646554410 90566538764424494 68051740472839226 150804743665420866) (.w4 108442957235163330 107316872649316230 47361461464274238 87895352600889050)))) (.seq (.seq (.seq (.w4 5104554908257810 21890389705163038 42154530658391974 20762058897162962) (.w4 56788407633775642 26108111912764010 150524355285031638 492591946727442)) (.seq (.w4 14714753461459362 30329850038911842 265085534179497846 148552948140151142) (.w4 154604904959775054 211883598135365822 108020645983490390 45254822856165082))) (.seq (.seq (.w4 93947318031287294 126736790515158034 92402199314762334 31033541945367543) (.w4 241864750508474382 205410107420115718 123645569474042446 123498527089558526)) (.seq (.w4 92397479055004250 151507215632109694 61714834145613118 92433213177268830) (.seq (.w4 190913764001647893 44967038469608882 246926322106172850 154745470616668022) (.w4 47361461397164242 179232599623272154 92396933751970838 39303343554234974)))))) (.seq (.seq (.seq (.seq (.w4 40463258586776190 123356410727826530 106471030462025114 159811191258548418) (.w4 191478242892908862 256214330719539590 165297702824773186 46374585162074526)) (.seq (.w4 46092968445413722 153197684592806366 155311543001355698 156434251783146550) (.w4 245661823678091618 151507215630930110 108024060522204138 87895352571397442))) (.seq (.seq (.w4 92396933610675222 102284270462634590 122512290707734677 109425658564250814) (.w4 251892957960933734 26675464418954569 56793660486523398 52004260832413106)) (.seq (.w4 84233965951583530 17240516504261066 14708156307800066 213713619159810898) (.w4 110130153618478990 211883598131698502 191337239089844566 61714834000911678)))) (.seq (.seq (.seq (.w4 126736958059383910 83251118530270079 84232969529656714 46233671570490794) (.w4 109991086828098030 150807715776630378 108019297470583086 175573780403422938)) (.seq (.w4 45390238900753602 111963718125819198 252978455049341786 93380768926468546) (.w4 230990761926660306 84661418311225630 52004260827433842 51018909382411566))) (.seq (.seq (.w4 230885207733771114 245660406322234622 47366203041059026 252978317671991002) (.w4 126736958060825110 11477421891685211 10064485067590846 234962643422871950)) (.seq (.w4 497509684281354 241719997097772102 156715933015808730 129835111304335698) (.seq (.w4 263393518869745794 90849456890515666 84937240123248146 199357622321874882) (.w4 167555665741680022 70766041825442 212162689288962062 156012288390531882))))))) (.seq (.seq (.seq (.seq (.seq (.w4 151367775224402262 105908368289238026 191476696714348515 57493559705672818) (.w4 161498980202513702 45391604599558402 129835072608342910 151508628671500418)) (.seq (.w4 61714834145613118 108160627506088470 239746661567075199 12879234785546906) (.w4 212512843694470 34415244596674562 149818417166615502 44973635731790550))) (.seq (.seq (.w4 68472441118068154 155306938795362166 156575216904900966 108442836979224170) (.w4 151508443992889222 47361461464274238 111682917359879898 126736958060825110)) (.seq (.w4 186973353631647930 262375127467889446 110130729116828926 46233684593415474) (.w4 150804936841823666 263396675631255854 126738731934749014 164736830539795454)))) (.seq (.seq (.seq (.w4 191337879065006682 156994551647640894 92396933742266818 102248184147413598) (.w4 11188959108040891 108445731868311566 205693801730121022 172513698808530534)) (.seq (.w4 123640454132730185 172477208667817250 11190015566088250 190911822622034934) (.w4 109003235687990618 92396933601888442 148693118657174550 191335890472737606))) (.seq (.seq (.w4 61714834000911678 126736790617262686 19071078733224983 120541665435390594) (.w4 115621522657449418 70512641246270 213998027752807514 28499545635357582)) (.seq (.w4 126459206753386906 76071479460433362 109707245214566546 156575225501782142) (.seq (.w4 47362930295114762 108864314942753374 252983682078414814 190599420723533118) (.w4 159807433162556354 20060888296004310 122092414787982878 161501432628841070)))))) (.seq (.seq (.seq (.seq (.w4 129835072739937338 108442957234770050 93382620011106514 263675552133615982) (.w4 185992629071059990 160234524660636115 84232978119984522 46374421943748010)) (.seq (.w4 64389370225296674 122094936001284622 148693118657171774 151227037730675526) (.w4 108019297470583086 37685144771691842 218637408368268609 46374585162079310))) (.seq (.seq (.w4 88877130542156122 195418677803681058 215401592921064842 109991086681164818) (.w4 150807715776630378 107316958504227118 156995518028645698 185987891661965762)) (.seq (.w4 232570084754656366 263396048700644678 263396048681635390 190488888444623315) (.w4 176279058082633678 26107141246621750 2181828372005134 6685045729591334)))) (.seq (.seq (.seq (.w4 30189314400125738 213716449627931486 155307179438315406 108445731788492918) (.w4 108863743775676294 148697194678914050 122202740717324822 34276907915746266)) (.seq (.w4 109851487359664130 160375245081480266 49897519201063302 84232969529657758) (.w4 111959903993529770 161503313824646430 90853464191210930 155309494415987686))) (.seq (.seq (.w4 155871301829725238 129835111304466770 108442957234770050 263396048564981970) (.w4 93381206911028222 252979503018611054 13300425058325671 74317979393290)) (.seq (.w4 28506958715749642 124487748144136518 109707228033386802 154745578024145254) (.seq (.w4 151508443992889222 129693274260442642 263679722565999838 124482791802050499) (.w4 13729457815491938 188381077387150406 184725587771064322 180392695945692110))))))))
def a6 : List (Nat × Nat) := [(667,66632665050212816682337531592805851209),(1789,5679691241499528713474926713356319),(1640,191582040686821950784602032211867788265296276304437321),(79,217801984789807673854839700420205738131472),(1225,10993595905480404477733237880496268),(1797,594273787889243886087899258926),(267,23295492520644145310286668896908137906872196341804),(1726,23112436806034997683536091201604309401735702765584),(1321,4868290870389829752585576629477407),(1520,25312339376750809798505530399228399833435205073408262167437343),(1281,5679048685362669384818193501804337865810415065279052706161071674808751416205005187957677217933541052607163198529377593476888647484661768)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 149818584701408261 251709305014128138 155311521649073078 156293741928190310) (.w4 126738731937239394 14429271396125694 211886862172752954 260016467687313750)) (.seq (.w4 180398322565975050 157839513576608325 109988084612797762 61714834000908646) (.w4 57492700738030018 129835261525690782 46374722692124802 150804941231950302))) (.seq (.seq (.w4 193134117049012434 79731586168717994 10066258905073082 126459426015872606) (.w4 108160056328917310 156154709416941534 215399703135457410 263393518971457126)) (.seq (.w4 70786483199302 115620813930437462 83674074075695122 57353870210700850) (.w4 45391789433621566 189931771201260654 99996281188979194 70301203756813014)))) (.seq (.seq (.seq (.w4 46092942706411106 129694270741744094 260015870578196674 93945999473580010) (.w4 156012039282299198 151227033524047466 154745582317015246 148693921910950922)) (.seq (.w4 126735553620414674 108161550924056282 263396048700644678 185986680426531866) (.w4 240169870576093803 108441964998755138 195243878098607422 13581899934799746))) (.seq (.seq (.w4 13722255344468346 351845984437318 9641572398733982 497153309737102) (.w4 252420062206034206 156012262656512358 90852609396511074 156154709409861138)) (.seq (.w4 108446169842258050 125573177775430982 11472512642515626 239748572829649226) (.seq (.w4 108023519323951462 17846514792728738 178391919849052337 18929572305868979) (.w4 109848016990572018 74098831010365830 111958057234274482 14433527620894862)))))) (.seq (.seq (.seq (.seq (.w4 191476696714384662 75225907898943054 46374585162076666 89722981449272094) (.w4 46234977239501146 195420451617444334 93804308462639866 185987917377111962)) (.seq (.w4 155307119282691398 129835089822288950 154323258267864134 211883598135365926) (.w4 107316958541713750 47361461464274238 156995518028647954 117838139234126870))) (.seq (.seq (.w4 87892006821892682 45250463551490667 93803900403389130 108442957234770238) (.w4 108024060522204690 111821610533194334 38211574592603183 45254754169720994)) (.seq (.w4 108722576798584126 156575225501782142 87892006979701770 242423967051517458) (.w4 63969103497859618 164736092750678170 191335924832211138 126735553621073214)))) (.seq (.seq (.seq (.w4 108865238365832922 51268658639608854 151510174897081026 93841511441042430) (.w4 110130729016433057 93805133224549598 111677969483764898 191337239052358218)) (.seq (.w4 93381206911032638 252979503018611054 46516455547966630 107737908329255170) (.w4 242421794728778706 109990073143592198 154745470642622058 107316958648536074))) (.seq (.seq (.w4 93840588060823918 111820760041458581 91692116543308847 45391480099900174) (.w4 194713602947482886 129833689559795098 87893836635771010 192462154329722386)) (.seq (.w4 217048355505498 251709339556187126 178250160160575038 76071140121184546) (.seq (.w4 156293741892012178 87893836534452578 156154709416938094 99996964119184682) (.w4 46376212995835562 161923202812021214 110132013155945034 109003261435254762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108017467626689702 252978944769198686 155308609574604394 154322523740770494) (.w4 68476826260016182 192462154314125898 194710325921907782 11193202417271766)) (.seq (.w4 156012039282301938 148693118700556634 89017880953293802 108444808327794946) (.w4 151511944386253102 184685809003597330 48208531968428262 45248487744278110))) (.seq (.seq (.w4 46516306221533966 153197684632651038 155306681196416058 150804756526599222) (.w4 191337239052357934 61714834000911678 126736790617262686 68049902245190678)) (.seq (.w4 80155635776590410 44967012770319754 194712885777858878 190915666479744290) (.w4 129833689634506074 191335890472734850 61714834000911678 109006860612342126)))) (.seq (.seq (.seq (.w4 126736880818784142 190948437124253858 38496580103640417 34556995478819206) (.w4 251709339512933366 156293741928188982 47361461318914402 153195472684911042)) (.seq (.w4 161497674570207534 129833642480700474 150804958415360130 11227682455493950) (.w4 83638985264796889 48205035792568782 155307050537916598 245661823678090294))) (.seq (.seq (.w4 82862471427068094 231163753583151889 222437861690771786 82827428664249666) (.w4 56792517921670410 98588906305428594 57493997826149146 84092232031602086)) (.seq (.w4 46092938376316202 161502231532603874 215406660982477058 111677969483765042) (.seq (.w4 164736556635851370 156995350703051942 148693118657171774 154323258267864134) (.w4 151507215630930214 47361461464274238 253013669459070482 121668192248597849)))))) (.seq (.seq (.seq (.seq (.w4 109570880156930510 205550338187923898 153056857020766270 85923451609747826) (.w4 84092086017264202 52004260788767558 46233671569704234 65796779469768534)) (.seq (.w4 110836589673909310 356987169342398 80010187723571214 265082815463753590) (.w4 109991086746836294 156575225501782142 151086411909500522 154464008552911038))) (.seq (.seq (.w4 126735553621070126 242424260116547290 108444073905816838 190672150616281418) (.w4 200767909283698385 94649055540479598 153056857014864342 190771072110495018)) (.seq (.w4 63967149170034478 121669635525904538 150945558462532662 47361461363085514) (.seq (.w4 128989535252186842 197248384413307210 46374421979793070 48066772219791190) (.w4 129833689669766570 34235861991362690 192463087354184934 156293741928192982))))) (.seq (.seq (.seq (.w4 45255140638527842 123076984458351967 118855255125988702 45254500707538218) (.w4 126737417681309262 93381207112226110 222584155925748758 56086176233624794)) (.seq (.w4 64675861706507562 121672616094402338 148693118699770174 154464008552911038) (.w4 242740215076162662 187818973683718325 56226918043163762 84514272697452134))) (.seq (.seq (.w4 129833689669372250 86100872368427138 193165722562137433 125192672425090230) (.w4 215399337974107646 79308007889115102 83532589273779250 105912366738643938)) (.seq (.w4 245662047033823562 148693921910950922 61721426853301778 93385141129387030) (.seq (.w4 20340236269227010 73888695391334 29351469569605918 222583254993410154) (.w4 94647728459816050 207325002 0 0))))))))
def a7 : List (Nat × Nat) := [(267,154147487882386316891504783),(1334,16308070318165397561507),(1797,72543186998198716563464265),(341,4178646848765922974112669718093870),(1367,37783138229566056593481773),(1354,76171181942151468917989449),(611,611189505264330847558297230365223466180681),(1724,5172608718487197644042928740966431),(1581,6269729914589984938618368375330281097679317674954704299837869280773997138357170211825224999653915432158818200069219122110331933614637072)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 46515228159842485 165720353251198238 151086411915660674 108442849860718782) (.w4 61717256305970154 44973352130776066 191340335767817810 111678046821358910)) (.seq (.w4 92255585266537770 73260505032885874 238728781148130762 211880733274866422) (.w4 352872504037718 263393518868825046 125158099144085842 200064595418879242))) (.seq (.seq (.w4 46516989122907722 126032832654545222 110834291891444354 40469288734359838) (.w4 34269589152007238 262408803126936534 128987280527006942 156012039324900082)) (.seq (.w4 156154709504495914 108024060522205314 111682917271143746 190631301064755734) (.w4 103236811638803038 126037273516378198 193133812080249794 92255856832479914)))) (.seq (.seq (.seq (.w4 10066658272416898 222583955196282122 196825313950108046 242991208627376618) (.w4 120266744562778522 68048665236016514 108164166573688694 154745470625059146)) (.seq (.w4 148693921910950922 47366203041057770 90849457025517274 93385141129383442) (.w4 64390551359494899 121672616070551262 206006382064111810 110129981772994625))) (.seq (.seq (.w4 84516184115184938 154745470695834966 61714834078501898 80153231685388450) (.w4 190636334759089886 263394077162019862 34240277218925382 192603824842540262)) (.seq (.w4 156293741928193010 218538173176025442 84655250704107029 54855724055988282) (.seq (.w4 109144162135640001 45391767793244678 219060539985565762 70441747965091042) (.w4 49329999397979750 192183467822613794 196826211598274978 123081507116749290)))))) (.seq (.seq (.seq (.seq (.w4 80156285482502006 109991086750239682 245661823678091382 151367775219028266) (.w4 191337239052357934 126736880722838850 118855658804414626 263394962073918194)) (.seq (.w4 115341933113677535 77010985223294 240172451805074354 207377563208194266) (.w4 204429141197787822 57916635524044238 101403930946505438 46374422113224354))) (.seq (.seq (.w4 158545627545797922 64389370225299710 121672616195852066 154323271064555818) (.w4 108020645946003758 126736880722838850 118855658804414626 205973250587433714)) (.seq (.w4 263396048700641610 123077371005407847 191335924845714654 190632336120809178) (.w4 205973250771586354 242745021307752778 68050331810860417 205973250771584886)))) (.seq (.seq (.seq (.w4 191340335800323174 253018857823080778 257340462501399221 110976124651115222) (.w4 104785761480838090 109144488492991774 107736808833747266 214554303149054790)) (.seq (.w4 211880480045206586 148410982291542358 32764688554197274 75790837620217801) (.w4 32724964297215342 214554303152460546 108442763923360290 9928553592324986))) (.seq (.seq (.w4 148693921910948018 116186839005597066 255052513027759422 155871297593344910) (.w4 263393518873415870 121077210177671378 213856615885643034 46233671596444578)) (.seq (.w4 32727202049886550 120826005037582246 263532323595950686 9929777642277946) (.seq (.w4 116179752368545042 263394077310653738 262127266837926254 108440655066107254) (.w4 105626077090585883 196682858418735082 61857624623877490 352133875303330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110129870121927514 6264194882411602 214984556032885018 211883598132220102) (.w4 94087802140037462 116179752488734058 263394077310653738 46657696633625883)) (.seq (.w4 45109038778617226 86209655405614006 240030232492969018 117869117580970542) (.w4 155307363924778266 68893691446890706 190631799267070318 262166794583219222))) (.seq (.seq (.w4 121245550255609801 211883598093420658 176098782096724310 121246216112378042) (.w4 21321787498371430 492622013465126 212168285631742378 110129715389860386)) (.seq (.w4 151229928241303870 126738873727519754 148697194678914046 84097725328556963) (.w4 161498984497481002 129835072534679810 154745470732931202 88175423136272594)))) (.seq (.seq (.seq (.w4 120826374452086694 263397929881900330 262125455522989378 176137564440003491) (.w4 2182021647368246 213710801633476646 245661810816915342 156156281558862858)) (.seq (.w4 1342358744436866 238621212545449998 1904846015234774 46516306146302398) (.w4 162765621892677634 31033881192894958 14847871696044942 109848029988323518))) (.seq (.seq (.w4 148271683678962594 245661248176853118 211883598135365822 107316958541713750) (.w4 156994770728979538 237500329245346762 47361461464275990 32764649848770066)) (.seq (.w4 151786787874217297 48208768234751398 47360048205204758 110974784594451738) (.seq (.w4 94086251582523850 263394077310653738 31314939662998811 32764688554331574) (.w4 14429451609774829 148693921910948018 115621707279014639 213853961689437510)))))) (.seq (.seq (.seq (.seq (.w4 46233671596443382 242567763574721442 26113510821662894 1337403441873166) (.w4 30190976538968074 255937597434168158 215539465579332534 1767209400336562)) (.seq (.w4 148552948146703626 108442957234770254 94086251664576722 214981278926307738) (.w4 126741356265407394 242600783430753302 221768052932025741 88175311583119681))) (.seq (.seq (.w4 71427832649058214 82686764222717110 95776523014833886 53271340712397818) (.w4 75088962706410162 46233671569836398 105063732758514618 9503343343896782)) (.seq (.w4 212169857589641226 245661248134122018 151508525592285382 68894868250102866) (.seq (.w4 252978506603237742 148697194678914050 42714619268143262 41312261799346718) (.w4 109708434956950142 160236599179282650 108445731859136574 106188537432706026))))) (.seq (.seq (.seq (.w4 252979503182060126 108305282156757535 152774084828660254 96338390723663290) (.w4 46092904016709974 6833857785039330 219627299614560750 14432153344874654)) (.seq (.w4 155871297541178274 108442957234769514 151508443992889222 156994770728979538) (.w4 263397457301933002 242604245164690962 104780797538405269 84092060231992934))) (.seq (.seq (.w4 106189847490660698 69565240679664638 124486167484629802 211883636717848690) (.w4 148692925481423190 160235692927916131 110974075897449138 70867124684295114)) (.seq (.w4 46515163799034302 25545621569602294 252277988852303442 98449070890095738) (.seq (.w4 46093239062038998 6692922806960670 79308007904972270 111400424504757298) (.w4 9500577223083278 212169488222453770 110129715389860386 19112611012088126))))))))
def a8 : List (Nat × Nat) := [(655,36557948538357663543933362391994712116),(1552,316947108612366970054982885421),(389,42374193220483937367434610236881813640),(1797,8855306429830911500361),(1354,631422265454051112160177971345),(1812,36225803630313607149343684280807850015),(1862,5172638433280008051119234556174380),(232,5111598070406205518679014927343647),(1575,386275075395196141035063599133),(15,50244114498663449592215779012366204229838504558656),(1723,42374254045429826360736760041698828319),(1335,2843673084563402349517653758096828298341523596),(1560,2810156624408662423632874836316673428292976671),(135,23819947665157902076003944519359243179923015325172728203048340005859280307110689934954271326097567867517890956844468479361998980923634335755)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151508628671496733 68893691450297322 94086251622502766 61714834000907266) (.w4 211888288108976878 237498280633635158 148697194714304018 23996345387352607)) (.seq (.w4 125474761691696482 126455066549487762 2187274514534858 56373196175120070) (.w4 84092232035141218 89017868029723946 19074604894456286 155307587247347678))) (.seq (.seq (.w4 154745470732930666 151508443992889222 68893691450297322 263397457313206638) (.w4 108019323239210006 242562944641598786 16261027522707999 122653981707145314)) (.seq (.w4 35822408910178418 6691568730603938 109848029989634822 37507676685276382) (.w4 493107362595818 91274736060662622 156012258325760526 156154709504498502)))) (.seq (.seq (.seq (.w4 68894387231592578 190636175822228586 126735553765776406 11470798958920283) (.w4 122371978437001218 14570068913887146 119703678546806930 160233373658843354)) (.seq (.w4 2187403399860462 56373196175120070 84092403876171186 46092904016577834) (.w4 6833857838909922 21187441033548270 129835089822290238 108442957234772806))) (.seq (.seq (.w4 151508443992889222 68893691450297322 237497382884151662 47361465749544254) (.w4 95596586489155090 96337355593816322 84092086006254154 252309234738858986)) (.seq (.w4 16572442707427797 57633567219585909 84514272697451974 104363910832785754) (.seq (.w4 252273354570402722 106189847379775678 40005424617688062 126313272372429490) (.w4 79730293382912698 123779125778776802 109989695148591218 151089190760681822)))))) (.seq (.seq (.seq (.seq (.w4 211880729051992258 82160046605802814 160231153207805517 51863201172883042) (.w4 148693118657169750 107320373042682694 114877716883115006 107881325936710770)) (.seq (.w4 231866431606031954 107316958547349694 106189847461824970 47361461319699058) (.w4 27655420215002842 195702119836618174 197955169545948354 57634954324544506))) (.seq (.seq (.w4 84233965951583530 98449070875939274 24278623395318230 187957335986867674) (.w4 17240632271505694 35817705819144194 265220722399183698 90567359240542138)) (.seq (.w4 150807715782790202 88176660087902510 106189847461824422 108164480182323826) (.w4 61717256305970174 214981278926307738 82160046705672794 26533962210542445)))) (.seq (.seq (.seq (.w4 41454472461484874 156154709409860618 44121779223498882 12455772395602398) (.w4 124767560962343474 109707228185035506 110694688337761142 205128241574122818)) (.seq (.w4 252273668250343870 84092232035141218 89017868029723946 161497245021702622) (.w4 214979019772989698 61713970631606682 108164162277803330 155871297498976574))) (.seq (.seq (.w4 154745470732930666 151508443992889222 68893691450297322 237497382884151662) (.w4 263394077310653738 105485931392769306 177543015320978734 80153901676436818)) (.seq (.w4 48204460305357478 68893691446890706 94086251622502766 74105634270255783) (.seq (.w4 17243836461023702 492897000292698 30330022046401794 212168285835434938) (.w4 151086227189991970 111818625396314306 31319908779887562 14429129487876146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 237499251319573786 263396675765866002 118395995259212118 252278916563672134) (.w4 108445731745634750 152773109952617790 68893691436665506 21220044223220818)) (.seq (.w4 149398820435990565 21184297211464770 96337480190595290 89017868029723946) (.w4 153197684555844062 1760066878248822 115900923101774714 155871297541184166))) (.seq (.seq (.w4 108442957234769514 151508443992889222 156994770728979538 263397457301933002) (.w4 242569060792602130 46094188414534175 202456204953456858 88175423136269658)) (.seq (.w4 47361036116101030 16540259452815066 25969414600461586 21609154241074398) (.w4 41312991943921754 79731401478439686 26112540121041102 492591958000106)))) (.seq (.seq (.seq (.w4 213710801661133818 110129848534505358 108445731781545014 94087802083676370) (.w4 118008824264201514 252979503157936730 148693921958926214 70882008143071)) (.seq (.w4 238908391321177362 175291889745461446 110694688337759526 231871272082543938) (.w4 57498962774531198 46516306192696742 88878440506131750 187961364734611950))) (.seq (.seq (.w4 21184593438638490 19073226103654106 237500329376946926 109991086744996466) (.w4 245661248176722042 211883598135365822 151508443992890686 126736799164337130)) (.seq (.w4 262163547705509798 154041040102955385 198377347522564374 94368211986089806) (.seq (.w4 123502332249839862 117449391854132342 150945558459257130 154464103042584778) (.w4 263396675631255854 126736799199465814 153939627500832678 151085591590539785)))))) (.seq (.seq (.seq (.seq (.w4 126742146436108482 123606598140233638 127720634448417502 263394824539934918) (.w4 153904443128745490 162623063481814575 263534535499776914 213714409509817306)) (.seq (.w4 493640163986442 30188202030859102 103233891021592462 150946134081472294) (.w4 254843097939775690 122234054173722421 233416986838015294 176136318925996842))) (.seq (.seq (.w4 14994656633097294 30328943790981726 110129715503110074 151227037819015286) (.w4 156154709504495822 126736799164337130 263396770255144870 46096456062668930)) (.seq (.w4 127724229380212514 150804756526600510 151511944386646210 262128363333422610) (.seq (.w4 152777841951871254 46093080289678114 32722941573269322 108297804610997426) (.w4 30188202021033490 44685134199723918 153900341405879566 110554071104818230))))) (.seq (.seq (.seq (.w4 108442944350261446 252978326215662910 169769293193219602 119278747310163662) (.w4 88175311508017346 46233822081355311 169664228445326618 32761265497641158)) (.seq (.w4 151227041965478681 94369718508947914 117871333771909774 154745470648124322) (.w4 46800795144914854 169801302373241234 44685159823507750 159951692532616254))) (.seq (.seq (.w4 92819317851364234 64811024327837098 47501756483700518 110554071104819318) (.w4 263394923324444866 68893691450297322 172337716861112771 87188280685303502)) (.seq (.w4 154322012643594978 86204402514596134 28646617064637786 211883597997212426) (.seq (.w4 83352614061805910 39199112195541050 109707185215835502 46234831237613646) (.w4 55385941947385118 27377141673172282 203195948607933626 0))))))))
def a9 : List (Nat × Nat) := [(1792,49328535083375135873032191614968354347493534826560),(117,6085148765112226275599195341930537),(172,6021548328175516708631803799657245689688891465),(188,163143958526540925671758573637801129145773387355078687),(1705,347128061451696655032001261569883562393630),(150,631422265454051112159238398097),(1862,631425590000000982802640937033),(1093,5111679785632911927909995262844959),(907,41875570440508470882622156153895092254),(1699,40047435733292930556547315650928427054),(232,40047192339422299359098896197605490718),(1136,263420875112338859902482921016534330434542646751469598),(1299,2687563781628064172980913958428065744462946377),(194,3306347239948338891663296422076445),(1443,116987933992961265814304971279852106671767459360543398781189027262361349066037353727243213054207100562436715761090589)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 31315562242446989 116182393714055166 42855593997831570 86208186308952074) (.w4 155871301829725242 151367783897305426 32723568570207242 155734069014502422)) (.seq (.w4 116180160534319555 46093488246951314 127724152109601262 129835089822290238) (.w4 151227037730672770 151511944346800430 262128363333422610 239188593922773270))) (.seq (.seq (.w4 150804936909326970 5106616301850926 115616162387394674 120547412063882846) (.w4 109707185128804994 46234178402584654 55385941947385118 256920144094502202)) (.seq (.w4 70894901985442 30189103933227018 156714554293158750 108442854155948382) (.w4 262127529975419090 61292647314423858 153900083650298266 155729898718824358)))) (.seq (.seq (.seq (.w4 156156281558863406 253683180738285698 152773457954806106 92678576178402678) (.w4 111959238273467814 161499078973523230 61296057432479606 117449074138088794)) (.seq (.w4 148411038132670782 245661823678091598 263393518873415870 88175423136272594) (.w4 157000388528246290 159987237714074906 31314939456721645 170469050603736386))) (.seq (.seq (.w4 123638839176266998 42855332078619882 212168285631610890 263393518874332218) (.w4 65942373620223506 44691683821161706 166423027050154462 148413881452794114)) (.seq (.w4 150804829564113230 263393518873415882 203194539967058130 129552390710563913) (.seq (.w4 120683407771500838 155871520764926906 263393583299498330 126741828549807082) (.w4 30188202019980222 246608259358463886 1765066232759542 156154709432664854)))))) (.seq (.seq (.seq (.seq (.w4 108444756718981250 30328943789022526 212162684966470850 116043812366877599) (.w4 74805323166325290 46092938391521366 263251162213451430 238342499342551242)) (.seq (.w4 44690747676889614 61293965790350606 35256048673949018 352215251616730) (.w4 30329850044416014 148411042480199610 154604892074741886 151507215627784394))) (.seq (.seq (.w4 203155004739227154 252983634838622658 156156281558863406 31884571287326850) (.w4 31040654314636534 126594227858742119 39201421745163274 124626999466721962)) (.seq (.w4 173888135518030810 53695185096215594 157978434274923150 115761843542756710) (.w4 156714550046949670 151229928249037150 84095363162640590 46374834269128794)))) (.seq (.seq (.seq (.w4 1760067003156958 88177935737624454 205411026541544794 119423479137371854) (.w4 155871297593351014 161497674536915246 155308609574604394 126738732041572542)) (.seq (.w4 126596723234738979 95497260156913986 205411026602101870 119417229952882038) (.w4 108445731745635174 68893691450297322 155871297593351190 50878038785331502))) (.seq (.seq (.w4 161497674579249738 155308609574604394 126738732041572542 245940107404286823) (.w4 216109931744400262 201191770938606838 153195468389813066 159954355324524406)) (.seq (.w4 148552948145393198 154603504800436558 263393518873415870 157000388582117586) (.seq (.w4 104921349269200154 151088555189667658 43389867436871882 32159647813666030) (.w4 44690747704548594 120826859751015234 155871301829727382 126742146396262738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83247639632449071 120547411953911550 496530449699754 30330060568724730) (.w4 212168285839235170 214979809951161158 263393978318131330 12457675165440099)) (.seq (.w4 26670168585866762 160370872650239022 165018083106819538 110273820160497706) (.w4 33428681976644914 70675847119326 109991086869780422 156434488006349158))) (.seq (.seq (.w4 245660659741954402 108442948648112318 32161834052160510 214981278926307738) (.w4 84091544931474750 49893194159949250 68892445863904678 126741828549807082)) (.seq (.w4 70882008142275 126456312125263314 110692858634635410 95633664023268958) (.w4 111958040172763582 56372371472847298 46516306191780530 88878440506131750)))) (.seq (.seq (.seq (.w4 110127293086634478 123497586293282914 245661248176197222 211883598135365822) (.w4 107316958541713750 156994770728979538 127722588602172738 153904481665882986)) (.seq (.w4 214244345254714650 108439065860178738 159987877666297734 123359666510694717) (.w4 119703489580177078 185000852447234406 122660600290018930 198792009498956226))) (.seq (.seq (.w4 351845899763874 41025899153918478 265079078842210166 123639247415083922) (.w4 156434488013295738 154745470732930118 68893691488050494 126735553621072918)) (.seq (.w4 167973994662823642 106751899741520986 82440374821785794 88175311583119677) (.seq (.w4 256671877775296422 156430948837033073 129552274715152738 125616040329414950) (.w4 75507825220585666 58055633476716902 258185243869120110 151367783897304590)))))) (.seq (.seq (.seq (.seq (.w4 248478101324930366 40464190459806610 29906727012991934 110133559548248922) (.w4 108441608620282202 246927821206787778 153904481665883158 126560350139522330)) (.seq (.w4 228349927180665586 84097725252967550 46094944124470570 32025868200643042) (.w4 70867774422979054 127725973169832346 129835089822290238 211885011175938886))) (.seq (.seq (.w4 107316958541713750 262128363161979338 153903979094148418 127762493203880982) (.w4 161499358201845589 212727464670204978 50880461111624990 129695774052910506)) (.seq (.w4 148552948146703678 148693118700032334 108442957234770218 101300598343930066) (.seq (.w4 161503064758622037 46094278457496626 239466393409619234 148693118699378298) (.w4 151508628671500586 218043733364901798 109849245391848550 75513494577417178))))) (.seq (.seq (.seq (.w4 58055633476716902 147993348174579310 76073781671171958 13159550047159534) (.w4 14426724280896806 216109931952674830 119423071161091318 127726604433430138)) (.seq (.w4 108017467626691434 148552948246188310 154607627969040718 154745487824851134) (.w4 156156281558862858 88175311508279426 262163547587943446 110129844239537161))) (.seq (.seq (.w4 46093243426216238 96478488393483554 148693118699377546 156996054983184574) (.w4 153933996729997907 155311053373250213 9929815257221030 211883834326977938)) (.seq (.w4 240348983517191486 115728743145740981 218076421381887314 75652101662380970) (.seq (.w4 103795317227849474 126595696688696190 9506487195736758 351884535202342) (.w4 211318264359092238 71389037270926 6707865392974 0))))))))
def a10 : List (Nat × Nat) := [(1754,596749668410752710728375050385),(1136,3306347239948338891663296422060063),(286,113648177205362982902112311),(1438,345768760362113987349671223314529194745929),(1862,76169964457042604087582793),(1684,42374274412023585732102251638315778121),(1093,626460229353601836226442305609),(907,42374274412023585732178812831846768713),(1707,5152162894450761741062007347839007),(1709,3164338177817762268866186840367133),(1561,2884991970723214625920942436666350922767472458240091931163276657312210281216506700190855198696636139865171270257949155700540611485548548)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 6262871932344421 117589944893505818 156012262656381246 211883598135365822) (.w4 156997291931144534 153900341423180902 151227041984484154 110979509031607614)) (.seq (.w4 219800640292587978 114776990183132569 83811062056028354 103796489753794906) (.w4 123358734456527862 64958208560401822 245660835723935922 148693921910950922))) (.seq (.seq (.w4 127726604443125670 151084947348459798 262126417722937546 126741828549807186) (.w4 352133835850642 29906718428300122 259281324942890894 158264881838391474)) (.seq (.w4 10064987646921906 44825901615221766 259316546981006562 214977408997987242) (.w4 9500809138215926 14707082565845542 212168285631742810 156293509999692858)))) (.seq (.seq (.seq (.w4 108442841233166686 107316872649316230 153900341423180902 151227041984484154) (.w4 110979509031607614 32162383942846922 44122221814978662 31174623071900178)) (.seq (.w4 156012039423721754 211880497054813194 240771195982257470 50035666814831841) (.w4 215261293426185130 156293737633093574 88175311470137694 32166236357070354))) (.seq (.seq (.w4 29348304200341470 8660262570989543 9782473105411866 633342423535394) (.w4 19492741485498134 116038662756830990 215259356495809094 137575084735401770)) (.seq (.w4 155167305140735822 139545469703884646 140812145754836870 142219563589504942) (.seq (.w4 143345502152363986 144752907101474802 146441812798017570 159108212520718406) (.w4 116747985228861522 108442854159094094 143767877836673006 154745333210485030)))))) (.seq (.seq (.seq (.seq (.w4 68895529734049702 126741828549808018 14426574057181530 263396770164971398) (.w4 114318512111030402 108297804592256526 19356809973240235 9644097808042566)) (.seq (.w4 159110265386632442 135182487302508626 134478778385239802 133493598786359018) (.w4 132226914145210054 135041629551529638 116319974560039746 142782251642195674))) (.seq (.seq (.w4 164879196834173330 56368467386239642 50879430366136886 88877130541369686) (.w4 211322013987832002 240315967988112374 148411038132276226 130819496334004570)) (.seq (.w4 154885572458647166 245660659741953650 148693921910952238 68895624222676858) (.w4 173182236243726258 93243201118473174 127723967311318098 263394077310655770)))) (.seq (.seq (.seq (.w4 213010769232039551 115756899856095438 109846466624296106 14425646354729994) (.w4 117590034849923842 194992462293670095 223421542324703402 26107051070788862)) (.seq (.w4 70388082868714 29907646136385546 212168285631742810 108442768218327590) (.w4 27092406744190274 211884152047996306 263393798040654166 19773997393025231))) (.seq (.seq (.w4 124626879309349546 70159246512687686 59322653292828130 152634803419025802) (.w4 199779779017119410 56367195984567154 46375942409096046 153197684632519966)) (.seq (.w4 48204460408379598 122234281876586906 150804936915226942 148693921910952238) (.seq (.w4 111679988110135506 151227041984484154 153899134416915034 126741828711812654) (.w4 176104601760505150 212725587707498606 37085799396347254 32725063111344554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148552948140151114 154607627969040718 151508443992889222 111677299499797482) (.w4 262128268844141146 213716694449720850 21322320289139722 30328943806972906)) (.seq (.w4 150240890570381198 6410047730817986 48208763891417858 116323135613632562) (.w4 148552948147097918 107316958548529486 151227041984484154 252978326219065946))) (.seq (.seq (.w4 130537888311742742 492660667390158 21322178507506526 263396675631257530) (.w4 211563710039265622 211638763525704690 84233523569952721 109427174697666710)) (.seq (.w4 5559291951382642 211601242719587522 245662059926326746 70542831325378) (.w4 30047460210836306 182712593752722726 63372632320706610 236374364891973998)))) (.seq (.seq (.seq (.w4 182751135700946438 14709170149199182 5598852940502918 79592729768824001) (.w4 263393823788171402 97181827781132427 44828744994460910 4862965988658510)) (.seq (.w4 118432067534391846 93240688504020102 252983634794581522 493171975327358) (.w4 30188202013950814 212162676376274046 108444756705477026 148693921958926214))) (.seq (.seq (.w4 212971153606377546 147711379248710390 211883598136547382 63367224995418454) (.w4 236374364891973998 44832450316437414 182751118349372678 28640248761093346)) (.seq (.w4 116743217674131358 148552948006587614 106613932531716430 262126417618473158) (.seq (.w4 126741828549807186 493171779374718 30188202013950814 21744854631515262) (.w4 14713542224707602 148693921910948446 213716694330573854 4898665852636218)))))) (.seq (.seq (.seq (.seq (.w4 119137777890433921 246505303653553490 245100037613358370 84936480883017830) (.w4 103515590319605034 4858787051279986 40462678603399242 29906731307958822)) (.seq (.w4 90430311130530654 108442836937804178 148693921958926214 93241994174075090) (.w4 252983634794581522 23820471873506942 12456064457703434 119557275916763750))) (.seq (.seq (.w4 121106036908559726 212725166980401098 107595418361859122 121251584800264750) (.w4 193303140125183538 116180667270371022 148553171370839318 211883598135234898)) (.seq (.w4 106612055585657174 148414130483040534 102951025440919886 46376105582855746) (.w4 89300528423832030 158264126900474114 161497674579252782 155308609574604394)))) (.seq (.seq (.seq (.w4 68893691488047294 21603879876660306 122374899005325994 111114388183911834) (.w4 123358017033935182 204425859880649350 44829908829539742 61296903708934146)) (.seq (.w4 116323135458052666 173180887577727274 211321236589187270 50879168428576890) (.w4 101684667192773486 154745543601358118 157981084203420314 46094467527545234))) (.seq (.seq (.w4 156997206014235118 88176660127355198 21322728169080742 252983634816866510) (.w4 187356857854004754 19773997333807786 109849267011653082 59042200448206298)) (.seq (.w4 126313766448465558 92120427848863014 211318311679626250 102951025507766394) (.seq (.w4 106611492933928618 199781694558243918 129835261525691058 14428979202296266) (.w4 130540838740623430 117675910 0 0))))))))
def a11 : List (Nat × Nat) := [(1842,708140089444890318245111906315),(1710,539780244729493112334626054173),(927,512565512690981075287938768927),(1587,512565512690981081886149582921),(1503,1252040832207536151),(1298,4888575755873301820443127564083342),(39,129187475946237528180029758583009460262415617595803273829219147818),(151,542280306239307471181608394825),(232,189339092392771151642668721626250471819378453219999774),(17,512565512690981075287938768942),(897,558179317005075688250291724863415660727985116028428594204295508137517280099949913174882435076)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173322754687962629 101689073829220670 21326404640507174 154745659623805118) (.w4 252983634814243114 168361076497255954 116038838703948130 227927920815442990)) (.seq (.w4 152633089672938966 59045868234801350 61297444863542934 204425056677203190) (.w4 154604892067926846 173180887577725962 93243201118473174 155871297593347630))) (.seq (.seq (.w4 60026259013830054 53271851657530186 154745543601752430 96340907632693642) (.w4 156996630518105374 88176660127355198 2463346383718310 130540838730007458)) (.seq (.w4 211884156572605722 126351617949375806 108303216140294489 117727920492446050) (.w4 73978750370742 162766257578380602 6545244712273146 115902550887172666)))) (.seq (.seq (.seq (.w4 109566460584203086 32721541217979910 101688932131736654 84093589267482178) (.w4 31879753427256614 21328178521903598 155307716204501198 156012262656512122)) (.seq (.w4 110553259356131674 151367783808965446 263396675631255854 110976133238952278) (.w4 93243377135585738 252983634794581522 230884554879045167 77764727423965658))) (.seq (.seq (.w4 127720715996432918 262126980205186006 151511944383893870 252977737823226314) (.w4 94226190203657499 94263547909049770 61293622376208577 245661218173291826)) (.seq (.w4 106190006293565650 169662755291596070 157136023574349606 154462750125395562) (.seq (.w4 126738714852004042 127762493329969482 92538689057525081 95496400976021654) (.w4 90426905231561766 94227646240721498 169662755213214114 64389413204722154)))))) (.seq (.seq (.seq (.seq (.w4 75367916555403278 46514665509946662 212168285683386762 153055379544677498) (.w4 151227037711141942 211883598135365926 88175423174807894 262127143391268370)) (.seq (.w4 252978876016565566 174163395726313567 194859064893702294 108299385038245070) (.w4 125188364715759250 225253715423857178 86910598197873306 84234219401447966))) (.seq (.seq (.w4 71711301606245802 46233684454868330 64389374520395038 47501756483700514) (.w4 110554071097348454 110976133241051974 155729602194639306 229758796754785754)) (.seq (.w4 126736408369238426 151084934546395326 151226968991669270 125153000981994814) (.w4 254665900396844094 108445731760576706 121671130066522322 223041772847435342)))) (.seq (.seq (.seq (.w4 206116406169639225 106189009852894126 125158584411689370 191617759530292286) (.w4 496508972896754 260294910311990530 108442987356690362 42714249846955326)) (.seq (.w4 11475192702370274 225286138073518438 4440745125942525 211125572796654) (.w4 35823521417462254 12462142016000162 148552948114063922 14425646344507730))) (.seq (.seq (.w4 31318628937439110 263394961951621910 10345582177452427 192042313774992970) (.w4 161637205104987150 46374924504339178 61293622370311238 221732868559932722)) (.seq (.w4 68895624311017038 1764052734252506 71709463329705214 161360368894021034) (.seq (.w4 106191037139585118 129838053352214098 155734030344196298 148693921958926214) (.w4 203016419063666883 224549735793887334 208188239388413438 208258018584105790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 19778704732002185 121667999055547738 148693921910952266 77337481151945559) (.w4 115334687595236810 107460586505704786 7811349378700542 28083633654923382)) (.seq (.w4 46374924476682986 118854679448983326 109564961471797942 1759659046275174) (.w4 229757705755757954 75369849377591706 109991086766230474 150945558459256426))) (.seq (.seq (.w4 108442957235294410 151508443992889222 262127143562710546 246609565144390974) (.w4 48034195934348534 118856161195137874 6410047807232734 106614980475814658)) (.seq (.w4 121675085733366362 103091006976627414 30189602149304102 157139880610957702) (.w4 148411038130179130 129835094124204158 108442948645228738 126738646042351494)))) (.seq (.seq (.seq (.w4 262127143562708902 207554911052045630 33144599816111037 9929339500566414) (.w4 90993162273230130 91130175932927038 65656926852680374 46092938376447278)) (.seq (.w4 64248628441974578 148268393620902614 154603504800829786 88176660127748290) (.w4 262127143445142550 75368337510833470 634634116241162 44691671135886178))) (.seq (.seq (.w4 207907232688311306 110270379868359434 33146244840360814 357339162936606) (.w4 128705354442410182 44831364818996734 240732455470570646 156292281510201142)) (.seq (.w4 108445731746156894 110976047346554758 128848424145062490 263394961947298330) (.seq (.w4 123077371005408255 212268784674083146 212725587911185086 155729877033615542) (.w4 156012262656512122 156156281558862858 96763058941694082 187676019893013130)))))) (.seq (.seq (.seq (.seq (.w4 118854275748796210 128848016104428542 207520207684569626 155729602200669290) (.w4 126736799306289450 75408108998559654 106192725157681005 148693118657171774)) (.seq (.w4 263394824540068678 14989416699697007 206674468532588030 118853403789034462) (.w4 246368930025242642 84237827204252918 46237103250802770 238200962952660254))) (.seq (.seq (.w4 64248628554697790 77478841516757722 148271696476968762 151227037819015294) (.w4 156156281558862858 88175423136272514 108024021924906918 75366808475469122)) (.seq (.w4 16543945700709083 124207544393341806 77759818207268430 17247349650426926) (.seq (.w4 51160089254888114 46093123070656526 46514665480586534 212168285683517826) (.w4 110129848595848314 109991099675644158 108442948644834922 148693921958926214))))) (.seq (.seq (.seq (.w4 108024021753465290 75366808475469122 252978876029668370 32018725665807483) (.w4 126031252145373994 263396675543699786 229578838693187926 155305383961363814)) (.seq (.w4 51336689813098090 26534860096605773 56507869032421062 118859369526396202) (.w4 123080115514967770 256498996855249282 151084934442716690 151226968991669270))) (.seq (.seq (.w4 155734069140589622 45107561203795379 72411694880722506 77198302686940506) (.w4 245662038497495362 211880729051991058 80154537396739390 104785191357941771)) (.seq (.w4 84092060231994182 56546008407279962 70894915356681 30329841454481422) (.seq (.w4 263393518926895034 105207403823007755 205164796110506826 252275128343137185) (.w4 28082327146040266 72410852989147146 128846895209710342 52662398))))))))
def a12 : List (Nat × Nat) := [(1862,7637821320966081093705),(1210,1351896417179151590720497369142),(1600,234142183710281615987420202964300645842956),(537,42041825436214664710976936440828117050),(1479,745935174114770789090245640227905390854174),(1752,114852638899393277626523677),(646,38388006972246592418324509),(341,510089633350361167222048104494),(535,7121145853716000940105),(1206,7121096297076528586796),(1822,77077101543611344997851209),(364,77076142155293525143199817),(1792,1563329552753954240590523718445797575494646624347883552832),(401,78813595602587738899452518902105861779670622538935225443229356742307561740559685063590251804370275601350248716582923)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108442952944649797 14430315056271570 151084934516247978 211883645376728682) (.w4 126032866944553302 158544081462565234 155730633040663018 183176121463053630)) (.seq (.w4 56508947075106978 51301260724341838 256498996890898842 148270300644314706) (.w4 150807715776630378 68893691592249646 126735553764596758 256534438847907546))) (.seq (.seq (.w4 128848016175864281 57639880716390850 90569369167529250 109991099673545786) (.w4 154463931223838838 183347646342171082 99855822914521889 111115504858241194)) (.seq (.w4 27662881661193802 248475555531655742 352872550695198 159949471951425022) (.w4 265079078747314062 44691671135886258 156434488013164110 111819243999398982)))) (.seq (.seq (.seq (.w4 148693118738039698 126739032591503662 49859071919984830 51863201172885966) (.w4 107316872624802870 197807963755418063 191475992371726758 46093239068988466)) (.seq (.w4 83247961729339854 90848421873390674 183313394020715478 245661810817305906) (.w4 88180074626355498 108024021924906918 75366808475469122 183353590636942042))) (.seq (.seq (.w4 232854020828892749 85780910103010474 155730701693423986 154464111612464182) (.w4 148693921910950922 172165012879377730 160375695930755714 83247961729336962)) (.seq (.w4 77763052386715974 128852439908289494 158829250080610318 108868326510629274) (.seq (.w4 111821528793941334 47360048332872826 68898999996713982 155733751172237770) (.w4 150804937023098998 263396675631255846 107316202627469654 88208601904094231)))))) (.seq (.seq (.seq (.seq (.w4 122797296244824149 243553673291174654 88175925714422374 150948947056984242) (.w4 156154709504495818 155729902896222338 245665006373244282 13581900082485335)) (.seq (.w4 52428526207435134 205411383035628570 56367196071203598 46374421947157510) (.w4 46091890373892630 70383859337698 34270637266637294 250731779186560058))) (.seq (.seq (.w4 109991086688240506 156575216904900966 154745470642622058 156995943314033674) (.w4 122796256874267974 127581215446079214 126878412926815530 245665006272974354)) (.seq (.w4 98312068778270014 168815276662001118 26110023341769426 355728562259018) (.w4 111958057194553358 260578098975540058 90426905220028346 148552943809661330)))) (.seq (.seq (.seq (.w4 91694349972476242 211884126286056998 206536011658891606 118575227409073498) (.w4 252980387818049046 13408466162883398 12456000011436422 193587767571060650)) (.seq (.w4 156714549953891890 6406353992356194 211884126286056698 48208892740571478) (.w4 47080351424907714 129835261525689766 56370653394440322 154745543601358118))) (.seq (.seq (.w4 126879636906381522 150804971382840342 5805832782421310 171207311357969598) (.w4 61013212341535426 211318290113301510 67765296175844278 171070254764592154)) (.seq (.w4 243549571597404330 11896207025834598 121387533462080810 156434475121447270) (.seq (.w4 154745483529621694 151508443992889222 155729902924402194 263394102953709082) (.w4 206503770503453718 221735660373214558 155729902860047710 252983673458855442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 27099835973344070 186977190117445110 35677402236519774 261842399886122082) (.w4 155729902860045322 116882537867447826 263396675759053846 119945868567712086)) (.seq (.w4 115059367109401378 16823105754169818 213287665753850078 1762536604893954) (.w4 211880488448361018 92677549518950742 215402086890145054 148693118655729178))) (.seq (.seq (.w4 245665006246105454 263394811659096394 225221675955327186 46799026773360994) (.w4 188945053943793106 202030191619279950 156575225501782594 91690527451843562)) (.seq (.w4 211880488448361018 46093080096084310 87472886766703086 76494606741997226) (.w4 151367783762301774 46375298125599038 215402086882413022 151508508416085002)))) (.seq (.seq (.seq (.w4 122799967730078062 118574016191338222 155729898601384070 219199001156848890) (.w4 252983673468292650 34274149380102982 7816696597382166 156575225501782142)) (.seq (.w4 109710177707328058 125752250916602066 151227170932852110 11896206860554446) (.w4 148693921910948026 56367659855184758 110131759792719142 151508508416088042))) (.seq (.seq (.w4 206536011696378222 76775918489634138 155729898601385514 245665006246238294) (.w4 124875846885248010 127863360468360254 126738731940908534 118574132219416942)) (.seq (.w4 110131837248146966 81178384541226986 37934742483436609 156575225501785074) (.seq (.w4 211880728971774986 251748720073973054 127300084114068449 111958057294433130) (.w4 100702979452509170 240875593682455594 50459047608914166 151367783809093830)))))) (.seq (.seq (.seq (.seq (.w4 91690836706921450 75227329352893862 46376212982597186 46940674825718238) (.w4 69454562637449134 215402086890145054 87892032696552866 127019476700040490)) (.seq (.w4 148693118758882314 245665006246105454 263394811659096394 213329357115560146) (.w4 125752018969760749 108297722877379330 46375298249070510 6545244686453214))) (.seq (.seq (.w4 206536011721018426 127440138720839002 127585222607307090 211883598135365822) (.w4 156997291931144534 126738860763449794 252983673458855450 109003127334345542)) (.seq (.w4 241718085888973578 30336936707558778 242426798554287654 116889173532543546) (.w4 108442849860718890 126738646042351494 263394085810015766 186941259622063126)))) (.seq (.seq (.seq (.w4 107740488411613030 11055063327113522 153192766812654050 60731587069412314) (.w4 118578981268161882 66642948340784086 127439176763510314 156012039282300066)) (.seq (.w4 154745470642622058 156995943314033674 127020335740160450 108023519413738814) (.w4 11931369960310082 109707941017752113 168818506493660610 111958052860920134))) (.seq (.seq (.w4 241719782469866682 46232662222373962 195837140693221390 86204497101526970) (.w4 156012039325813818 156154709504495970 11896022293614722 119986145675906074)) (.seq (.w4 65094440760444782 94511281622814918 126736790615036094 252979507346081118) (.seq (.w4 154464103046650694 265049573538337070 22729784119493894 11470764600786946) (.w4 51724375013005226 108443270679956462 51756415367187454 0))))))))
def a13 : List (Nat × Nat) := [(1139,735044476392080633411532325823608102420553),(1797,869274450326724681),(626,37783138229566056593350685),(95,1563308595641788975960692903255801683136675493383858683934),(1342,705698362148210230141982711842),(1557,8855139796644698792009),(473,77076658875813268131438737),(84,8855216357838364090441),(1326,5172608726344071633784512476200986),(545,37783138229566057801654303),(367,419680390096002221649521250675556442264567082958126912522961190793498378262446373705902972939)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156154709451673077 161497674543074602 191478092542316138 153195468389811778) (.w4 126738731936715054 155733527848751470 44121482894220606 24418115460858018)) (.seq (.w4 108299372149801090 76776189075326398 124910218386277262 119982061120323774) (.w4 66926733824953846 48349033202129678 155871297542491554 150804829564113246))) (.seq (.seq (.w4 154745582317015242 151508443992889222 155729902860046702 126740797719645722) (.w4 245660904445250938 81664971184479550 101967503656684266 109565004593825362)) (.seq (.w4 158264131152710654 13723251604490515 12456000023757334 234403997126558022) (.w4 80434444681285058 100705092626877490 81701949615182834 218498367360405026)))) (.seq (.seq (.seq (.w4 165019522051279946 107317113168007990 108861892599941570 156154709416935994) (.w4 127440568217573342 50878184940049758 102952116348978786 148693118705141022)) (.seq (.w4 56367865974821182 153195468389813166 127580575651662906 11896022276312602) (.w4 126738731936715054 245665006246105454 5247753422573898 70508353093794))) (.seq (.seq (.w4 97327182416645570 100702674509957358 125752830715040754 255371683860776202) (.w4 173040046967430150 46092942723975258 127442470928058846 214979874304491714)) (.seq (.w4 118573376396924254 156434247495913790 108442957234769514 151508443992889222) (.seq (.w4 126879636888292882 219201934619119946 263394102855929210 88842583083785238) (.w4 110134508631688486 206536011721015866 150804112222913882 156997291893657902)))))) (.seq (.seq (.seq (.seq (.w4 126738860763449794 11896022379466266 66963357186071870 119982490552308377) (.w4 50178152534576154 50878356635456926 13729165768852778 70375269532958)) (.seq (.w4 34411791366820334 90849796194894798 127445730856865954 66922048180788514) (.w4 108017467580288378 109991086764398678 156575216904900966 154745470648127082))) (.seq (.seq (.w4 148693921910950922 87895352613867730 155733527966191126 263502453176606014) (.w4 264099164786592878 243550112795134578 156995350691384570 93521510708612630)) (.seq (.w4 181905864660294678 46235209184642334 219203253213792038 172653581703254210) (.w4 33006559630137037 172618422897280822 212162684966470590 161497824842550330)))) (.seq (.seq (.seq (.w4 46092938451815674 64248628608572082 47501756483700630 129835107009499454) (.w4 150945558421508226 87895352655024330 155733527966191126 47540776221613374)) (.seq (.w4 109848957808085065 150664066326928546 492622029460766 119986519418536798) (.w4 73695260378038 93245821006318382 214980402672769006 9922184261606070))) (.seq (.seq (.w4 154604870565174546 154745582314262730 122793898970385418 126738860763454046) (.w4 121389650678454358 211887785819964742 261881819235556670 264100058127075757)) (.seq (.w4 94085693252901474 69707494332500570 53695133591472074 13441970036999662) (.seq (.w4 150945738809613230 47079990637170894 105770156061820326 6405275906411098) (.w4 175995555785938822 129835261525691058 151929505405931650 88877139169580478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125749772848009474 127445017802116474 154745646741652806 91695264840618174) (.w4 94091001797085634 245665006246107222 55700728879976778 34130243275397669)) (.seq (.w4 108297722783137814 46097688670701102 237641698131772278 236653924247994550) (.w4 155307707579829182 129835111304073338 151508628674908350 110975377268085102))) (.seq (.seq (.w4 155729902982335090 47502606838071346 261846634863466374 245665006373244458) (.w4 191054467064825391 108297812985580742 249035911446855694 108441595787286458)) (.seq (.w4 237498258972019314 211880342610185746 91693774484345174 155729902897011986) (.w4 116884182764553082 252983673394236794 29485823609510726 35823521243529714)))) (.seq (.seq (.seq (.w4 69739997576234130 12462141930018818 53411476756172254 164453294990495058) (.w4 109992512756585230 151367775223877758 14428274863442954 111676668136980530)) (.seq (.w4 47502606755103610 155871297593344186 46517307017205638 46093672819919330) (.w4 155308356153971182 88877139144017474 151508508416086274 245665006246105454))) (.seq (.seq (.w4 126738744926474570 17246172881130051 70383878079438 111956910365018786) (.w4 164455060366889622 96337480283787482 6547005523297574 182894815153820142)) (.seq (.w4 48205387984732950 155307385372089618 156012262656512122 108442957234769514) (.seq (.w4 110974191921467602 237498258972019314 126738860763450922 252977084983220310) (.w4 156156281558866758 69598468880568450 110132623100545198 263394098664246802)))))) (.seq (.seq (.seq (.seq (.w4 98307305713277766 51722674140286430 109992791929456026 183032378659639494) (.w4 46518264693590550 156576616973273570 89158622721804738 88877139140613442)) (.seq (.w4 187256045206704386 96340744388282782 6687154708612382 154466632754463530) (.w4 261845715795253870 47502606843576730 129837580910532486 150804958415360130))) (.seq (.seq (.w4 127440641220088018 219202531588902418 245665006272974358 45535837248134462) (.w4 108304706392098066 46097688670705522 28499545467720174 237216264512540150)) (.seq (.w4 148412421085792858 154463995648348514 110974191921467602 47502606742653554) (.w4 261845393617917830 237498259069016030 126738860763450922 263397706558019670)))) (.seq (.seq (.seq (.w4 4581674837577858 119985999637053726 109707202308145622 46656030090790982) (.w4 90004379141080350 4151929936349422 100980833886601706 35821528340168706)) (.seq (.w4 213717969961681746 86204475514099598 108442854155947066 237498258972019138) (.w4 219203390612901418 156154709447740794 261843542442184834 263397706432843282))) (.seq (.seq (.w4 256742050201541654 211318285906811986 151508663029010622 255129920191532562) (.w4 42432857564185765 162762907446084706 148552948040401914 211880729054089554)) (.seq (.w4 178704834034209110 124907521017972713 151367779475850038 177118139850458279) (.seq (.w4 155730603039982550 194258887378538622 109705716249462202 115054174665380822) (.w4 39026974 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1557,1080943632813137993),(337,779202457779314761),(1688,1563334790775733227482233982818508141321288846983694188604),(1860,5756037242220232581193),(1685,47757919998080958591672393),(392,66194518448119462385950793),(1812,539806539271974664632986239007),(1269,10948319905428986948493547368968591695274985926398932265803802),(1389,171521256698985261599229085420988336979982),(297,16460586493672915281066878010195272867143321496854494945241416037553366602599012386026921089835022591144956739598)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195699139056704593 70301315457157118 46094944124863790 32017986935654886) (.w4 211322013987839342 118577894722831906 129835089822290238 151507215630930110)) (.seq (.w4 94086397629108590 127585781065777562 219202505876508182 245665006172179834) (.w4 148693921958926214 109711148414901522 237672286782560866 109846466690485725))) (.seq (.seq (.w4 10767807502648867 213146928271787282 239750093156845090 105207214736608246) (.w4 46092942671418986 161496480571394530 183036355855192322 127440641206193086)) (.seq (.w4 148412206321176894 150804181025886542 107315644287357222 94086397629108590) (.w4 219205885985096090 156154709447740794 108158205158166658 125750799209268570)))) (.seq (.seq (.seq (.w4 155729902999116366 127582400953261330 105806903981841430 46234023787174521) (.w4 60730857138751922 144468125001096531 145315869940715558 11329696536104995)) (.seq (.w4 149780910519288774 634381742183402 108442995887375302 31035916965317610) (.w4 107739304150505334 153195472684914078 125752650280148306 127585763870051430))) (.seq (.seq (.w4 150804941293421894 47359636004081874 245665006246103490 60732094088679754) (.w4 129833689768598102 19357212550074498 26254269645000790 124911803056194554)) (.seq (.w4 104363008837618738 151786418530093982 240878342487477586 101686045981349074) (.seq (.w4 46092942675478966 161496480527223262 27240763699695874 236935399297977446) (.w4 14433583563999790 127581404600929698 156575212609802558 154463995671416426)))))) (.seq (.seq (.seq (.seq (.w4 156154709504495918 87895352655024258 219202505876508182 252983673394236794) (.w4 173181225927678790 9923975295208558 156154709544341702 252979507313578114)) (.seq (.w4 126742146440305478 261884529418636370 218073509174645649 6691591293965218) (.w4 125752693402567474 253119789665686330 19352463382611178 14707082565845362))) (.seq (.seq (.w4 212168285631742810 155871301829725242 108442849860850002 87895099256280966) (.w4 32159965753707602 261845664277142110 126881535282580058 263394962067102742)) (.seq (.w4 99015168010587666 106329661475588234 124908405881898982 11470511197717190) (.w4 53411451037879746 194710734010648062 171634403086632346 214139417995182082)))) (.seq (.seq (.seq (.w4 156434488014081078 108442854118068578 47502606832569322 47363750658247786) (.w4 6830293015136790 211885045533448054 50879318650589526 98869805780372146)) (.seq (.w4 157839814095734782 46094171163136386 116887223696429550 214980402642492690) (.w4 224831885033934978 153195468389812050 151508508416088394 151227042031406610))) (.seq (.seq (.w4 118578023495962134 237502232048638790 166844307495618843 109712257570767594) (.w4 125755184483604814 108442952944652414 6828540808334442 101687592151226230)) (.seq (.w4 211881738383458714 122794354290921814 88877139149527286 151227042029310210) (.seq (.w4 87893484304669278 86629638683560626 129837284562765086 150804958415360130) (.w4 126882836647842002 252979524498428234 110975377415019838 74381498996201558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124908032117507794 11470511197717186 97323007684316610 171631714461226774) (.w4 109006134681076102 201890849860554066 29346268244809110 157700103074551774)) (.seq (.w4 65937710344640758 46374426275416754 161498980242621726 227786397474951426) (.w4 261845664099539566 156715932898757210 129835111297257590 151367783808962758))) (.seq (.seq (.w4 211883598135365926 156997291931144534 126738860763449794 47502606933363794) (.w4 263397706432846430 104921349369732118 122800320022906698 33712695203273622)) (.seq (.w4 47364639522881546 90988149982698862 156292599358496018 151227041988153694) (.w4 126877528059350026 121392773236068682 245665006373242182 122766266299518058)))) (.seq (.seq (.seq (.w4 126879460835398426 189503713155257115 224871360279809570 224800249450273341) (.w4 123926653617374458 246503985151281278 46658289262987362 245097091267101982)) (.seq (.w4 172899082016982566 40467278738951670 351845886395110 30189103946465294) (.w4 90430311130530654 151227033397823890 156154709504495822 126877528100507778))) (.seq (.seq (.w4 263391659121512778 261849345071193110 172090631708674650 121389393215032821) (.w4 150806667695818054 126738731941433466 252979507377934638 237502549775948614)) (.seq (.w4 52426941419393843 246505222106450154 493592692064550 30610405893407670) (.seq (.w4 148549688149479954 110554071104819538 261845406498361542 127298009558745994) (.w4 148414130449876218 46656674486751566 150804941231950310 126879636906381522)))))) (.seq (.seq (.seq (.seq (.w4 47502606742655306 263396675759053846 172936465322414422 109707120678995905) (.w4 220330385725394370 36381652238401830 211117001212390 172900576633619414)) (.seq (.w4 236369052038660658 96340095855037858 46094944124602318 161497240783618934) (.w4 155303872247437174 155871301829726326 129835107009499474 150945558459255878))) (.seq (.seq (.w4 108442957235294410 151508443992889222 155729902860046702 237495961264131154) (.w4 263397929779399258 172090631708678982 94371785302020873 154745470648126882)) (.seq (.w4 218044854323316058 147704391337712086 123919373529585622 30329850045600446) (.w4 212168285705668782 60731548485097174 87893333923402834 211880733334900246)))) (.seq (.seq (.seq (.w4 47502606867698006 156012262656382878 239184235624074250 239327936722702666) (.w4 127444485277551866 252980160310611474 218044107109637438 166703952259387478)) (.seq (.w4 168392918066200930 213154311310476010 119982490566465542 168116653107645466) (.w4 46092946970449310 153197684556237282 212725587874879350 239329684670316958))) (.seq (.seq (.w4 116883929420203710 155307707579831066 148552948140149814 150804181025362254) (.w4 156154709504495918 87895352655024258 48209837563252090 261849396483395094)) (.seq (.w4 263394077310654550 184824978827713350 16258081257624658 211321842123086318) (.seq (.w4 35398804931281890 239466281749643758 116883577182814226 216109931952672246) (.w4 239506632995570934 0 0 0))))))))
def a15 : List (Nat × Nat) := [(392,5687037155016678277170888565441547629895311407),(1032,103018864324739033178157),(1687,653091222852477001),(1860,711648463368757321),(1698,1228112992716751903969116496017),(1699,4888568327930613274306286480523310),(342,653090123340849225),(1701,610332467353474509053735190515697753410054412687470478536440280521194522240222905495149242961499544227487517081677873163)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 239184832499620501 47502606950407442 126879636870207574 148412206363778070) (.w4 245662047040639102 108442957234770218 148693921958926214 2998393023041746)) (.seq (.w4 119275092257603626 156293763370913034 148693921958926214 226803970893977687) (.w4 46234229924632986 150804829631088462 157560259066794178 2995472473723258))) (.seq (.seq (.w4 118008454862405674 211885058426080390 152106578318400830 79025510678205421) (.w4 157276151205268274 110131699721115942 116289150599893374 155310507958145250)) (.seq (.w4 3596526274813246 110133559329488910 122091800704881015 151086411891805622) (.w4 154745483529621694 122233740768480051 46234229968279962 150945567119443790)))) (.seq (.seq (.seq (.w4 96900918651621578 105911847116015406 47502675561220906 157419680445302946) (.w4 150945601410109822 152246645891731658 63967196450850597 77478016756028018)) (.seq (.w4 123500872120076514 263394824539934310 180465445378919954 105061946006378798) (.w4 105907401764309910 110131686789155362 1477835107043850 114212116082262306))) (.seq (.seq (.w4 263396675675820390 75049716429164886 104362579347180406 105907401764313390) (.w4 117557909655980578 116285800624096582 155305268162793698 3596526274813246)) (.seq (.w4 110133559329488910 117870973193984303 66083288296787074 105343420974040870) (.seq (.w4 80012146297736106 150944025100225474 156156281558864074 3596526274809986) (.w4 110133559329488910 237531150044795319 237498241927286121 152212393493465250)))))) (.seq (.seq (.seq (.seq (.w4 3593597107117374 110133559329488910 114075708029833447 157317048058186762) (.w4 167554063718878345 921350046682278 241717798081204410 226520314022267878)) (.seq (.w4 180497845403326730 105343420974041970 80012146297736106 155306887239240642) (.w4 156575225501782374 1344726483931334 493760190939506 191333704390869854))) (.seq (.seq (.w4 108441595788722594 148693921958926214 119380616491371018 263393518835670274) (.w4 261282747528354838 157278741000817798 252983673450991846 122091800730310619)) (.seq (.w4 11616753923755446 14008493276205974 352232635695446 3307436203114502) (.seq (.w4 119556807987232858 107175035613678966 226524024913332074 148553201493154058) (.w4 150945567054303570 263396675631255754 252979503075234134 109004451290579275))))) (.seq (.seq (.seq (.w4 181626803285593322 120824110945339550 187814532650044698 263394824539936290) (.w4 266175859982536210 112241602293596930 252983673450994946 112379204664466831)) (.seq (.w4 263393518977223902 97325098178288662 11473582182172710 14151494342083850) (.w4 156153004447433074 108442854155686242 40147609688153406 98308612434494150))) (.seq (.seq (.w4 26677139265883278 156154709549322590 263393664861802626 254525321900491463) (.w4 113053300718502174 45388701241641706 112947746646458618 9641319001817798)) (.seq (.w4 113226743276568590 108446208414384322 148693921958926214 11646381731810834) (.seq (.w4 118430645849625841 199639531004431482 66783208989459502 94512106326658074) (.w4 156012039325812962 211884903802016090 252980173097082174 261282747573963714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187820021699120262 56368574760030582 57493409390725210 88877130541369122) (.w4 211322013987836538 148412421113321434 154604668712194382 151507215630930110)) (.seq (.w4 263396048700640786 65660981193381851 230600335365703018 261281588933887842) (.w4 128989840230911402 155730770561666206 108442849860718790 214878680668249406))) (.seq (.seq (.w4 46094905487989005 110128207922398266 34270770465542306 47639641956483922) (.w4 200624873803677806 10204093025685870 114071666465639822 156012039324897598)) (.seq (.w4 148693118700556634 108442849860718782 191340335740817618 55805155582647614) (.seq (.w4 56649585700836394 84936480929679150 103797039629796650 77623053682019198) (.w4 150804936899234406 90427197224325414 262232293883841474 211885028312023622))))) (.seq (.seq (.seq (.w4 126738646042352958 30328943776308246 181589713065154446 103515959634233134) (.w4 117871076222113818 105907745367329670 86206502889266494 262232293908220426)) (.seq (.w4 103797383139230278 212162689261568102 156156281558862906 257587956910067842) (.w4 109004610171371802 77621889695286058 156012039284788370 46093488324545546))) (.seq (.seq (.w4 214981253080093166 156154709409858446 148412283724959874 154744736205836622) (.w4 116713239965277502 256072729906320426 211886849485248538 161497674549367126)) (.seq (.w4 155308609574604394 126738732041572542 181628353817516107 117558850269940858) (.seq (.w4 114212202181628970 75232049667314906 88877130541369122 156995835941425646) (.w4 150804756526600510 126738732041572654 191902417015774230 28922423801089510)))))) (.seq (.seq (.seq (.seq (.w4 105907818360409138 118856521917471854 200624457294745170 211885002566472010) (.w4 252979503075234134 103835638547027262 227646063639861733 56932963483324662)) (.seq (.w4 113231102700886446 75225907835245890 84092403851135854 90848421745984810) (.w4 112240859318125854 157000470211138030 113648951480877966 210057274836454338))) (.seq (.seq (.w4 103797215670767802 155730770561666070 150807715776630378 126738731897262382) (.w4 214878998555991062 100877363657640753 111959852618549577 207103166301933970)) (.seq (.w4 263397706424976926 80152797935766530 52428542494869186 18932480031659298) (.seq (.w4 89444465613281798 111959908321925858 150803592615234614 155729963053946174) (.w4 122091834992299030 263396675544090050 83635789845565782 200906623732750774))))) (.seq (.seq (.seq (.w4 57494367299241550 161498980202513702 105065777257713922 59886371916679922) (.w4 46233705935603214 63970452081936258 47641497559308558 20483929652136090)) (.seq (.w4 91692919741290482 128849128515375470 109991099675643050 154607627962224234) (.w4 154745483529621694 191340335740817618 100880151146995006 112661839106610689))) (.seq (.seq (.w4 150804829564112006 54575683567161538 116322860677536825 64675913358051086) (.w4 77623053558678826 263394824539933286 105309565012872722 186409988106422978)) (.seq (.w4 60875145337211518 120825502511074302 80153068423285490 90428627539926334) (.seq (.w4 91412359730630162 104921800189250562 66505500706539298 150944729503697118) (.w4 70020633940693194 230457652221909194 61152970792307902 192908294))))))))
def a16 : List (Nat × Nat) := [(1797,79722244218953),(1557,673515549527756359190377668681),(1080,673491975474219804883996229661),(337,673516153990666166505099239497),(1611,344402147139311017666341605427498185203758),(1687,5131979530932393391819098042900553),(1081,298121751112029309335052737961389034160172),(1117,76168156365357962691682349),(9,190836766440950525477854035909437818430220978566316077),(1070,76772619284172476533776429),(1416,330782949163742516914595413149017619693297056350584876),(1891,460560846927420980802598838303),(1376,37636488484601976439659894015986806537892082737168),(1425,41875550123422338706709227671304658988),(1830,4772703872305651158000111060941518850765455390),(1526,594269555357517586831898320969),(716,5111761489674397863788123857166380),(387,42373341332045902136743645231762997264),(700,23386869886709406485020521095006492614776850858028),(637,42208120828369943670893202982696239148),(1471,444124075705698316500129866588497122409517206167426553441066651224450205570608983987003203596)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109004734621357821 181628615912915142 122655579474694858 53274828201594218) (.w4 56367195987839738 51863909856512090 46657069462391126 89159924072776998)) (.seq (.w4 211322013987834334 105907758209370866 155871297541179894 150945558547336810) (.w4 211885011176460490 151508443992890686 156995969178340882 28077509048830455))) (.seq (.seq (.w4 67627363294186638 105065609658436634 103091629750028078 113225678249462654) (.w4 151227037695151270 64636898892647446 207383576168041154 182997109461815490)) (.seq (.w4 77763739584369022 104501130712124602 12599310195035210 168955438539670586) (.w4 215680826024463330 19352583715230566 14989927637254246 213717828227761174)))) (.seq (.seq (.seq (.w4 90426905250830222 148271726530988434 151367783814336858 148693921910950922) (.w4 263396048700640786 105907698130422786 214838222043679538 24842303546098711)) (.seq (.w4 136730664100499254 136167731326291786 135464563574902618 135182594676559714) (.w4 134760399390969714 134478941593866114 134197488091729814 133634563907719082))) (.seq (.seq (.w4 132930897940123590 132367969461014486 131523557415260134 130960624640921586) (.w4 142360296772669446 178391799620767742 140245858605534322 82968870511383034)) (.seq (.w4 112243436272555462 6968569547526378 225678105443369382 113226167754887882) (.seq (.w4 156714549923351682 130257323769663834 110553267944623726 151367783809096518) (.w4 143488322712049542 154463780917416226 145878849959039314 140953059354415162)))))) (.seq (.seq (.seq (.seq (.w4 91693705758055446 64251420248708982 70299812148349270 161497674575841778) (.w4 56370103721201258 46657494702294698 89300528423832038 88877139158176986)) (.seq (.w4 151508508416086274 141414029602524690 148975190531969553 6971610245172322) (.w4 108302829684457894 225816566530903286 156714051794572330 245662055630704766))) (.seq (.seq (.w4 211883598132089026 211320137035354454 84092610090045562 129835261525691246) (.w4 105203104401658174 53271860247726842 75229919242946926 154745543601358118)) (.seq (.w4 156996536019521726 217088200844318706 60876021501893950 217090301053044898) (.w4 84092768990331462 80151122902713630 148693118699375554 126738731936717638)))) (.seq (.seq (.seq (.w4 157000706469862422 214838853402037270 117588029282878487 114212202181626014) (.w4 126738899383550998 214843814183902230 15133850951453490 149392876133351450)) (.seq (.w4 3174343756553126 117023266670575702 205831847438124738 74945283148159214) (.w4 64388807567411018 123076963153544994 156012039325815102 150945567137272154))) (.seq (.seq (.w4 156154709504495818 113648822647328898 155729967277349910 181593398116818238) (.w4 192180611657565990 158547633353988122 77623710742549978 121670790720719462)) (.seq (.w4 100839533646384722 150804756526600522 252979503080870182 100880151291565374) (.seq (.w4 249037693724201217 117447442166514978 156995466624308402 129693364354744914) (.w4 150804971260284494 148693921910952238 191340335740817618 100844966774906174))))))) (.seq (.seq (.seq (.seq (.seq (.w4 191193288883209239 108299178868937738 3595972214325330 1619118919195706) (.w4 212169363745342302 156714554179780646 148693921910952282 263396048700640786)) (.seq (.w4 91691596891360258 492831392372698 27092918062350546 112801146417250602) (.w4 156156281558859974 60876021586825346 122653359072413858 75229876385025158))) (.seq (.seq (.w4 46375568720725842 153197684632519966 105907405972510582 129835089822290238) (.w4 154745470732931202 191340335740817618 108726266122804542 1376981581761330)) (.seq (.w4 38639353406620729 35680541743716086 212168285613261662 48484702643624474) (.w4 1340779374514810 151086411916841306 151507215627653310 263396048700640786)))) (.seq (.seq (.seq (.w4 228452169942636506 84374497295145382 52004260827433842 254243683653848318) (.w4 157141005773244810 110129844239797034 148693118657171710 108160627562978118)) (.seq (.w4 128989140276153502 105313877169738058 226520167992724162 166003138308541518) (.w4 156293741935795286 108442849860850018 252980173097080710 188842563210248786))) (.seq (.seq (.w4 74098375765726697 45387855146844262 156717668189537118 115337676785258842) (.w4 10488514220196142 196826301792589046 1624320143595942 129834935210678150)) (.seq (.w4 80153867380527234 128989664125196250 1344726448933682 235138281948650814) (.seq (.w4 241864312298079297 120263974150537974 74100540397653578 6972263177065962) (.w4 77764903360731674 10485267261492430 158545627678706694 80157049957455322)))))) (.seq (.seq (.seq (.seq (.w4 123074982978325442 36802894112951890 156012039325815114 154745470625059162) (.w4 148693921910950922 263396048700640786 36841115121159170 37650389933951385)) (.seq (.w4 239894107827147142 31174180458793990 148270369408352306 105908277950356294) (.w4 47782943614241326 161497674570205110 6969716306284138 46375298248019090))) (.seq (.seq (.w4 154744229401266654 156996536019521726 211888009067695262 7428440289123646) (.w4 7391091164780973 161497674567845814 110131875772696806 188943546409487530)) (.seq (.w4 108866857682141754 214838853419729942 129835085533746494 108442837064028290) (.w4 252979503077858622 65937809140127707 88877130541369122 152214042692358638)))) (.seq (.seq (.seq (.w4 129835089822290238 263394931913986178 199394627781464274 46515756599024101) (.w4 91271330164968318 263392840208685358 106190302663875606 199359452081359474)) (.seq (.w4 112809070633457967 161497674579252158 199359451968117038 150804756526600510) (.w4 252980259096300554 126736786322295890 150664125403469786 150804936979976826))) (.seq (.seq (.w4 161326431040249150 121672397036132714 106189280623270274 128989840230911402) (.w4 109991099716668574 150804829558607466 263393518873153738 199396393130593810)) (.seq (.w4 45816213693990157 30191388855698718 100563410335763350 154466890481208378) (.seq (.w4 126736953783164222 90848421896428783 104219436671505418 201891137697680046) (.w4 46092942717815662 96233932885264862 0 0))))))))
def a17 : List (Nat × Nat) := [(637,42041034303378834990940093246679138348),(742,42540427933788386189077221624713076876),(1526,72542670187611932790104137),(1416,477892612383169579570736734254),(1851,1569466270613122317720977191057189830604532185804980166686),(683,5289090868952736484557143810742701141558128394944445380358670068850807587254918435981363304475831773224930990944504615641118)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122660673323210613 123499991531199046 94085809211382258 148412433996647370) (.w4 148693118700556622 263394931917394110 108160146618388690 126736786322298402)) (.seq (.w4 91415051453044698 166424959800908678 154602808953998778 154464103042453694) (.w4 214839643837763886 91554659365000738 123078174333538714 155732114769907282))) (.seq (.seq (.w4 151086231503309878 126742146436108478 185425365904234458 126742146441746518) (.w4 82268295825955862 100562473887406418 3591544081549834 46513755030227890)) (.seq (.w4 91274736078881630 252983673452562834 126736786361748502 100598676157172682) (.w4 228108322429668749 10203564583623233 112666920235238186 263396675640036726)))) (.seq (.seq (.seq (.w4 82303966657974614 19351909447176837 26247543726211550 112942648325248938) (.w4 77758735967783630 6826638098237974 113226743408434574 110979229872884858)) (.seq (.w4 126740664743955034 211886372616733082 266244681374571838 1622095337559281) (.w4 82269186075204866 187820339521981466 257345457539060618 46375942414075994))) (.seq (.seq (.w4 153197684632519966 106189306243389302 148552948148015422 156575225501782350) (.w4 154745582313737834 156156281558862858 110979229912993922 126736786322298402)) (.seq (.w4 44127607563065306 47502490768048170 150666063435601046 211883598084902062) (.seq (.w4 126738646042352958 100598203823234070 61578254144177897 238205395461543702) (.w4 107030905103387902 3174597403017790 28505184915226626 97884690626579498)))))) (.seq (.seq (.seq (.seq (.w4 56085330129652302 46374422047426662 161361536954074402 64248628441843502) (.w4 68189681998829930 93246559651696002 128848797890055114 155729099725147730)) (.seq (.w4 150804829541043254 154745582314131650 156156281558862858 252979503077855362) (.w4 3134479129450458 10491348829011970 215685859633332266 156293763370913166))) (.seq (.seq (.w4 156156281558862858 56126793803436162 23999433361000385 121111190780974450) (.w4 109004833398393598 104222112448843126 232151858088187290 70301315526626222)) (.seq (.w4 88877130541369122 236658038944109038 156575195343948378 151227037730672234) (.w4 211885011179344078 151508443992890686 108162843725601814 106190302663872878)))) (.seq (.seq (.seq (.w4 80152797989636722 75230493713730346 6969218063205670 212165124683272450) (.w4 117445530669351762 253820667988219718 148553201511372786 154745470649700690)) (.seq (.w4 156156281558862858 252979503077855362 112944194554729795 193129379694842050) (.w4 26670486545043542 112523072957909142 211880729054350482 116708923515408726))) (.seq (.seq (.w4 188661156504864930 253827239288179718 99293319616206834 194572758257699866) (.w4 201891137697683094 46375568721513138 153197684632519966 93245808265598838)) (.seq (.w4 91692919749416258 156715932878965362 156012262656512122 245661248177377626) (.seq (.w4 108442957238177982 148693921958926214 199358039072641234 87754615119219714) (.w4 3134754021772818 10491348829011970 108443004484911146 215687921253685126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206644224433659198 88879587262662746 110132842184376518 3166595663337358) (.w4 122231116375988038 209913552399571550 109568092603357170 148553201551346110)) (.seq (.w4 154745470649700690 148693921958926214 214843496296157394 84199547208013346) (.w4 232153313952598902 212161976472213719 209628585542091602 223705950758567982))) (.seq (.seq (.w4 161361537058801766 117025594593581418 209913204509444698 113649458304456690) (.w4 214841859889237034 156012039325815114 150807715759067482 154745582314131650)) (.seq (.w4 148693921958926214 64358774127398418 77477995391681826 88174065931196682) (.w4 150944385897532546 252979503182057674 104219110270342691 159671832451154722)))) (.seq (.seq (.seq (.w4 105343962316213294 64388837647518282 107032270833911082 65796779469902722) (.w4 225532136718011638 115900862935669130 21043637038419178 168534171175816218)) (.seq (.w4 351953278540502 213710801661132814 156714554180573070 156575225501782142) (.w4 108442849860718790 252980173097080710 263396048650700038 65942395014453210))) (.seq (.seq (.w4 88879325269657442 148414130506762374 263394931913986382 100596910956024018) (.w4 62278879127738445 235810534478514230 84234219521641802 46234268570945274)) (.seq (.w4 166283303204357406 499957917090390 116607483837743966 129833689618385978) (.seq (.w4 150945567137271938 252979503037747402 263396048650700038 73962486215579610) (.w4 92682832448392134 46094093723174646 21047137305560906 116185280134712346)))))) (.seq (.seq (.seq (.seq (.w4 117870088268611874 245663369839054186 156154709544079558 191339171922251906) (.w4 73962486307593534 92682832448392134 46094093723174646 20765662322296650)) (.seq (.w4 30328943998077978 76774741691275150 245660715560667594 252978944731582662) (.w4 88215259036189958 65799450921077209 107178072256744506 70456879022930))) (.seq (.seq (.w4 1619647354178842 88177248416898306 156012039325816354 150804829565948250) (.w4 211883598135365834 126738731934749014 191333996397272086 198199653071396158)) (.seq (.w4 151086411816175458 154745483529621694 109708198782732747 212873523631034990) (.seq (.w4 31314136265989350 156715932862188778 211885011175936346 45250970262770006) (.w4 108163316313953598 46239262746580514 10492633082695030 120826679422156842))))) (.seq (.seq (.seq (.w4 148693921910955358 191333996397269202 252981719190673370 176380922900188690) (.w4 42296728448467586 165155809817723762 211116981819278 71294341153990)) (.seq (.w4 119697248914310214 67631739986320190 225674514743495706 120825498176918830) (.w4 54539073181783802 156012039325814914 150944330103722326 126738731897262282))) (.seq (.seq (.w4 191333996397268070 54577045131042110 46235625950219825 262688530154851334) (.w4 112239626753213306 211883598135889030 151508443992890686 45251893777862162)) (.seq (.w4 65767609149623298 116747435488512886 228628369833659626 38356027195986542) (.seq (.w4 262691733977497646 156293741928190310 263396675631255906 126738731934749014) (.w4 262725024291688814 0 0 0))))))))
def a18 : List (Nat × Nat) := [(637,45198863620656927867549473688408301641),(1620,76168673027319912588910665),(398,41875570440504841559291927321010102316),(1360,41875022780772945994733108700064899117),(1491,4206294538104961474577),(1526,7121010734182307733577),(1416,42374010656514582614393080576601563182),(626,5172527018072009592227607891664942),(387,42374010656514581433747407316202143788),(1866,190832564066142892925450078176005128862109733805735981)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59856634586799401 122659719940736290 2892095785468678 1619651649142790) (.w4 206957919201854034 108720807363282626 199357450501162510 148553201583326470)) (.seq (.w4 108443013074456914 148693921958926214 214843496296157394 104922736585970030) (.w4 225956891719436106 87753210676317314 91274236730903498 181908132384675610))) (.seq (.seq (.w4 46093552559262126 155306784164743534 151508508410449514 49225807819641198) (.w4 40465749533328501 73708184865542 214557846643870610 110127129813519282)) (.seq (.w4 175712160856740238 198516710815898526 10206386397185878 67349783822532674) (.w4 156716409633967382 156575229797011578 154323258183064390 156154709547618598)))) (.seq (.seq (.seq (.w4 87754615225651330 252977136649439858 199357892911504702 45113556026101266) (.w4 113083708095532198 17241418247767234 492591972942170 27233629590329290)) (.seq (.w4 113229784244093118 153196159930403898 158121276242201494 66082308877255978) (.w4 112807992561305422 156012039324896378 154464103042060586 263396675631255854))) (.seq (.seq (.w4 252980258989478230 110976300804279398 94086251636394430 175254503216191010) (.w4 100985949053326862 153196061061878046 92678851102706582 57634404598352214)) (.seq (.w4 46517010666292678 152775197249832222 65796779469903370 225956479397464734) (.seq (.w4 37514514363385722 109987848480428794 154323258183064390 263393518873415974) (.w4 214839184266563794 126736786279436654 170966947888434122 109705067693806205)))))) (.seq (.seq (.seq (.seq (.w4 181908278317356478 46093492597492142 96335766419211554 68195166564190902) (.w4 156293763377206422 156154709544341698 110976300745298050 263397341335587786)) (.seq (.w4 87226810871253618 212166335723016909 29907762132747302 154604892067926346) (.w4 148693921910950922 27795974077973539 211885058426078074 164069264828603710))) (.seq (.seq (.w4 57211689589215901 46093286284265122 84095311522366762 161782714367543650) (.w4 20621544701364274 255227523189115930 90566255401700326 245662055631358354)) (.seq (.w4 110974818981056710 1621781916486078 156154709639105670 263393759304159362) (.w4 206679132812776375 46375298167802798 116324952369596894 37225067820421686)))) (.seq (.seq (.seq (.w4 80157131516610990 106189306308921902 155732114789697982 263394931913986346) (.w4 111682917331701970 174696492462184410 117871076239150050 151227037735784806)) (.seq (.w4 170965401758013318 112944185967970241 150944433212561166 83358115880440014) (.w4 106051334689326878 112238462747875086 150944394592585034 207696653558812874))) (.seq (.seq (.w4 184160632169370985 206679132907049926 107037746982489274 176560511353556046) (.w4 170928125784823834 98870282548218954 192601548568988590 70301354147124494)) (.seq (.w4 46374426254575958 33707803137874454 88878444801098946 153197684550074382) (.seq (.w4 110128031710512090 263679336116981922 156715932822213982 156575225501782142) (.w4 154607627926703722 154745483529621694 156156281558862858 252979503077855362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73118250349595750 214278574859816302 28502165398817506 121248264759739690) (.w4 232290551001455078 116182157529516578 212451023464239726 117871084628416334)) (.seq (.w4 156293763310492818 211883598132220098 252980258989478230 126736786277469286) (.w4 192464354421574602 113054507748757870 45107221969966550 111540934427218622))) (.seq (.seq (.w4 104360208529555638 104783988614958226 46233671586486646 112241091253175162) (.w4 185424494977424530 156012039324503170 151227037730672234 148693921910950922)) (.seq (.w4 106194155285844178 156998541806340722 80152797890288958 6445296545503718) (.w4 108298113832783073 492690733727826 110130351158264670 98449070858115342)))) (.seq (.seq (.seq (.w4 84936480884197738 96478514032215330 116181650706603154 129835102714925374) (.w4 151227037730675526 157000388582117586 215686040000203722 257380087912013118)) (.seq (.w4 156289992312690193 31498051153760606 191335534034356545 95669247700961622) (.w4 52432696692377089 95355088114093426 86489828838149494 171773371051873982))) (.seq (.seq (.w4 109003278530448710 89582389991115422 47078444399659422 156293505712589878) (.w4 245660659741954398 252980258995114274 80155838725295126 90566431525509106)) (.seq (.w4 108444756699581970 3593343731439494 212162689261568550 100037207986605114) (.seq (.w4 109708563717489369 46234023874467882 83391933353627894 162942527314400574) (.w4 109003278705036613 121248750005850646 210194619490569586 104784177714371838)))))) (.seq (.seq (.seq (.seq (.w4 59745350960745198 114633735882606046 26107832763875630 14988557542556198) (.w4 213717476040442714 86204475480414094 108442849948929082 108863855444825990)) (.seq (.w4 108159631085603262 60875369795885042 80150195279041686 191336483254372910) (.w4 214840567196095838 200905948364905790 75227290737776370 99998660631135526))) (.seq (.seq (.w4 91692919653342354 154745470648130022 106189843138678994 199360525801294450) (.w4 233315609552425326 252983673556503669 232295318501759135 106189112978770466)) (.seq (.w4 28505308422311034 109707193769200786 214976953798167562 148693921910948034) (.w4 113224140624397099 83671789123081654 74104676487725866 45108931365244070)))) (.seq (.seq (.seq (.w4 6827174887883038 255094787243836302 221740006966497774 148412421071771614) (.w4 150807715759067470 87754447622836526 14428910506281930 148693921910954470)) (.seq (.w4 199360525801293174 126741828667773294 79312220282920254 46095141761386838) (.w4 16260108386501394 212162856867402994 212018928883562 3166694526353410))) (.seq (.seq (.w4 1624878570733870 215688174529878558 148553201549777054 245661248177115474) (.w4 126738731897262270 192464354432850966 14428910618743150 263396675715930598)) (.seq (.w4 63092347088474454 83392715037936322 191056988141849726 113927523061532730) (.seq (.w4 45106380151128358 260294910311996470 245663760786463654 211880342419475466) (.w4 27796609718882646 214843814241307766 149815595550542179 17698785214267882))))))))
def a19 : List (Nat × Nat) := [(349,82583461849336498190859824299963973705),(1165,1277597646484141478072623013905),(1416,631411989067719725941952946222),(1367,5172544345603273096760977407942703),(223,12987070831177568428064),(679,49328535079286762702720127721910237521374455136320),(1657,631411989067719725941952946220),(1575,631411989067863847728239616073),(600,1569455791737191224250287901787008182897422093045259812880),(125,3224755249864065299335638390248139069633965618813542195212)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70383793018917 254101773603901590 156012039324504726 31314144859589642) (.w4 263396675536356118 113052497597239638 225252615719556478 68612079036468350)) (.seq (.w4 112100328076810286 200907873591689510 98874749308570722 84092481190562734) (.w4 89158605518079278 110131759860353502 112238200676354402 245661248133992766))) (.seq (.seq (.w4 151508628671500586 106189843256249874 108726266201314622 156156281558860186) (.w4 27833284406874242 109705703462210705 194573010616946890 247067927272691014)) (.seq (.w4 150801801521728178 41307227230276606 213010683552271506 113928373535970726) (.w4 107595414119716310 59745350974509726 228776327179601374 21744901886118902)))) (.seq (.seq (.seq (.w4 26107832744871038 70388082868714 30470759298564106 249035911238320978) (.w4 90566255433947066 129834866448337298 108442849860590406 211880729051995158)) (.seq (.w4 80153300439208278 91691321976228862 191335293418805734 126742146495354206) (.w4 12215743982016034 105207579892190101 88877139158174538 154600979225710850))) (.seq (.seq (.w4 111679820686364862 94086251636394430 156998752260789566 91697592817096666) (.w4 104322512779675878 101686045894445882 109707584488015962 228632725005598918)) (.seq (.w4 35818947166934258 212019109500814 209628585545105410 27802236006105134) (.seq (.w4 14432359362791654 106189306366987282 156717277284078910 154604900664807550) (.w4 154745487824851134 156156281558862858 252979503077855362 199394627863514214)))))) (.seq (.seq (.seq (.seq (.w4 4577771742104793 25547687463682814 109848034319073538 70583713794169390) (.w4 65655479337814606 9500577283643786 120683802909541670 38215371537452474)) (.seq (.w4 64389370165526538 45255149147064098 63966114051063810 212168285803320638) (.w4 147428177743776794 47506906094046178 212451023532266370 150659552160845202))) (.seq (.seq (.w4 148552948148014402 151086472046121298 211883598132089026 214839643730940246) (.w4 263396293384540526 31317678641749014 161216173935631462 48486502194287934)) (.seq (.w4 151511944360957538 108162843822329362 44122247500369218 250729713307288638) (.w4 191339502441270346 185424005332014382 161221198964262594 156293741928189330)))) (.seq (.seq (.seq (.w4 108442849860718946 114213263036452370 119423479318517282 191333996410080659) (.w4 164033131315927942 29906731307959370 166425440989676382 151227033439243706)) (.seq (.w4 114215028185960658 119423479318517282 111963317489995154 189647568830662858) (.w4 149534425381539342 188665580465094854 212162856867398514 115757497049220042))) (.seq (.seq (.w4 10625682518507542 3166694423333894 14426200489532502 108719759261767666) (.w4 199358137732500882 148553201549775214 245661248177115474 263396675631255742)) (.seq (.w4 126738731934749014 65484201552321558 151227041999816930 86486551933520099) (.seq (.w4 218358141019555074 235808902379279838 263672300939709786 153056852719765730) (.w4 86912342059848050 181904644719315742 65656651899800482 46092938376578410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63967149170034482 1481070188890266 212450830181665762 118860782532365698) (.w4 148271726530859326 151086411891937626 154745582314131650 148693921910950922)) (.seq (.w4 113652078218513938 155732114806479894 104921800157011262 107176671960958754) (.w4 212873519236320302 31314136265989350 150945725968223486 148693921910952138))) (.seq (.seq (.w4 252979103704878610 66500415411261010 263396293392797058 247490662750196042) (.w4 40321614720339150 128710181952756246 200485695484264462 70582837718617166)) (.seq (.w4 46377673359296858 64533960282015010 47644714371974950 260297281157269658) (.w4 156293741928187142 151367783809093986 111679064769104906 80157719927920602)))) (.seq (.seq (.seq (.w4 121669588175357722 155734069082131882 158543574658751719 106193445509763262) (.w4 151086231503309878 158829249103499466 117026582496743914 108297817462080262)) (.seq (.w4 216172174317922 38211398621528066 1623693078365182 191333996493474834) (.w4 148553201519761794 150804997069410642 148693921910950922 108164480110630874))) (.seq (.seq (.w4 155729967262272042 229797172261492258 48767363113227749 110691973829035294) (.w4 34551064164504930 45252976107524258 156293741928190270 150945494014955874)) (.seq (.w4 80156555986931914 63967046132239954 117026934611052698 252979103718774606) (.seq (.w4 126738860890592802 64390551359493471 191334696525567714 245660998995613022) (.w4 60872900169240778 113652533576535294 155734069082135574 181203361506232090)))))) (.seq (.seq (.seq (.seq (.w4 107875497527415202 110132842254635498 29913152481592314 3166694419791878) (.w4 1618921368786758 117025079320054802 91556747910125390 128987860241025254)) (.seq (.w4 155732587318414494 156293741928190310 263396675631255742 252979503075234134) (.w4 253119733776553947 112662341628135266 155307248037727366 126742146439385278))) (.seq (.seq (.w4 116290434848594966 172724724615287010 219484985840569298 118434206582511850) (.w4 43418496665586962 230040495027980498 47219345132555134 46092938376447818)) (.seq (.w4 166283303204357934 151085655959210142 156154709544341698 44262736908324994) (.w4 109008578545516554 110693902293736150 156290159936999602 214836894959207678)))) (.seq (.seq (.seq (.w4 263393518928336190 30328943776305378 224448829860943758 263393806552599781) (.w4 219199280420001887 30328943776307926 252978944693573518 191333987865531938)) (.seq (.w4 230569880983510334 46095111694911266 219205087157230898 155871297541183582) (.w4 150945558457028202 151507215630930122 191333987807333906 65625553221000510))) (.seq (.seq (.w4 157416841438758174 237500054316847486 119278622820993182 237534487148564678) (.w4 71992750923910553 46657760953699066 89157471705040166 153193037620251102)) (.seq (.w4 109846500867112974 214139349393673274 2322480178725058 219483409698718610) (.seq (.w4 148413520520615458 150803592615235930 263396675631255854 126738731934749014) (.w4 199394627863514218 86771746309212569 96476959224300882 44667838))))))))
def a20 : List (Nat × Nat) := [(650,9408843893572231258271),(1526,869264004966260809),(1080,673491975474273873919658762286),(1687,281787865192837705932859471704346631438366),(1416,39881038810228044392229526821591695404),(340,104090266949552540810472202888640073655002162129785448530124341324)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152069701667980625 30328943776303606 155307179292301198 263394824539934838) (.w4 126736786279439382 119282368032049655 177825502803762494 96338450850847174)) (.seq (.w4 211322267283425058 155871297541179894 150945558457028202 151511944389923018) (.w4 87753210717476826 255477366913570338 226238873456017598 46233671596446190))) (.seq (.seq (.w4 77763559112247986 2322480005712506 120830093852476306 119278317941234270) (.w4 155309902324631998 151367783808962154 148693921958926214 214843496296157394)) (.seq (.w4 64953775224361326 64993255697091706 115898303070143357 119311569650654442) (.w4 110134671942683869 33425155659732878 263393518789791038 44127749434868982)))) (.seq (.seq (.seq (.w4 212444198761202614 32158586965663086 248618431904025878 156712557161551166) (.w4 211883598136807546 126738646042352958 174416181475482646 209910588907651362)) (.seq (.w4 191333987721615142 156156281558862858 256325111935471746 211883718354862362) (.w4 252980173097082174 107030956774431863 77623942747193346 115900867183444258))) (.seq (.seq (.w4 56091712593401678 263396675742665150 252979503075234134 237500595567007706) (.w4 161499628935354707 64252502485173502 114071172602467478 148693118699375738)) (.seq (.w4 126738732041572542 237499302835723286 161468512947735550 212163724450792734) (.seq (.w4 70680157166746 44966252672783198 155309657594992422 211883598131695210) (.w4 151508443992890686 200663030525791762 188522794224649973 20203627203464250)))))) (.seq (.seq (.seq (.seq (.w4 3174597323197466 236510717128281482 32159411599383238 215686323553111318) (.w4 199361612350429958 156293763409320542 263396675670707818 126738731934749014)) (.seq (.w4 225363152206239706 257485074059561462 112240129100023038 151086433350519942) (.w4 108442854155948222 157280699740265790 44972788374280798 156156281558860370))) (.seq (.seq (.w4 94369718525988994 257485074037671802 115897641873378278 154602113329073434) (.w4 263393518873415870 237501068102798866 23151761387063095 195274594490715282)) (.seq (.w4 111819286794275014 880939674698642 112524735113396666 166143931517830194) (.w4 110837684929496278 250165925885708114 44262358859056422 26106840628528198)))) (.seq (.seq (.seq (.w4 70375269400846 34270628676698122 149818417172513750 191333987905510426) (.w4 156012039325815102 154603504800960858 154745483529490630 148693921910950922)) (.seq (.w4 156999224645980370 9543003102973062 255509724185824393 109852084330762942) (.w4 111539164763720678 224970866008067130 103092235447769414 46234856980416102))) (.seq (.seq (.w4 177824760827546290 93241839535852154 32158806102837694 148553158560124038) (.w4 150804829541044562 263396675631255754 252980258989478230 90849345266980826)) (.seq (.w4 126741356167759670 65938895792144655 88876898613139110 2889793583516646) (.seq (.w4 149820448788251606 20900889507207098 156293741928190310 151227033435967786) (.w4 126738731897262382 211880338311158806 154217640643730750 10632653463555253))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65235096707992582 103092797999879958 97180646685215450 67345768119208630) (.w4 191335293418015702 9507754180677918 157276125449095330 154323271064689478)) (.seq (.w4 151511944346800430 237499302871240210 65797926234523447 76075478034879678) (.w4 265085508359621778 155871297501203590 154745483529490630 157000388582117586))) (.seq (.seq (.w4 242426162931636830 108444791105848566 198371479629438270 255228395157392450) (.w4 154323271064686890 263393518873415974 194956896963857938 79447143362927062)) (.seq (.w4 151088559409401126 118010439228788938 261002798308429095 73822565862020330) (.w4 111679816387857682 118153783863971091 117730222750242258 9503085451218102)))) (.seq (.seq (.seq (.w4 212162684966470590 154322012601125390 248615550017147174 87751140410327414) (.w4 118011263824236050 46235247845115494 65655444977944398 159956129124125990)) (.seq (.w4 12315060684135446 242426162942902290 148693921910948258 216103777251165178) (.w4 148410990888292686 263396765945759542 46234973044281470 261279196634089294))) (.seq (.seq (.w4 12315060684132802 35818139611108670 216109931952675562 148552948062553334) (.w4 154745470649438542 156156281558862858 252979503077855362 64992783151601626)) (.seq (.w4 112942248880444033 232856086517976034 112522029338528910 229053588814367050) (.seq (.w4 227649233419311494 96337789434923850 46375568709585482 10065442732182642) (.w4 237921399286991878 73729568866782 109991086869781530 245661248177377638)))))) (.seq (.seq (.seq (.seq (.w4 154745578018771242 108723122341613778 148693921910948250 260018348843797082) (.w4 214836671720393738 77761330018978814 83247639632452267 188520122758137598)) (.seq (.w4 201469041137615790 33707597124539306 37084343214342694 212168285631742810) (.w4 156434488006348918 263393518958087238 112485407356951574 159249873391916270))) (.seq (.seq (.w4 493631346774542 108438520402083846 113082952010727691 112520040772862278) (.w4 109003278527826250 112104425455683642 8796237004473254 97323419917686190)) (.seq (.w4 227649233332803250 96337789434923850 46375568714435146 153197684632519966) (.seq (.w4 113927965441327298 90848421926470906 32159411790089214 109991086750768246) (.w4 156575216904900966 150804937023098474 111823654843126062 148693921910948250))))) (.seq (.seq (.seq (.w4 191335868974828122 263396765825572062 46096455076385142 83674911568759866) (.w4 73862767641426 108297821631876386 115900673909653594 261285733659253846)) (.seq (.w4 106616470912964430 157282078367353278 150807715759067454 252979503077854218) (.w4 64950791256348634 156156281558866526 248478569556840578 148132603952431938))) (.seq (.seq (.w4 76787575754862 37084347738031086 44690747704548594 148414929288499574) (.w4 156293741935005822 108442952902316382 148693921958926214 237536252343426070)) (.seq (.w4 64251733686028105 112662797037143906 151227037696461958 115617446625707831) (.seq (.w4 28365417938095598 126456432334543450 230042234598919214 109990073146086006) (.w4 150945567046962794 112300234 0 0))))))))
def a21 : List (Nat × Nat) := [(847,871557545982738668257427398673),(1829,314471228533746656713264857105),(1095,4340913552931332602259744114450449),(1687,7637821328112906674249),(461,34397932762797571561842201079985831952),(856,5542752559856355367494235118569581226233783784510488972204732942502256582625093485883275690694758363473653497662037060839117450291396620)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 252979503077723489 109005945841982182 189226464491936470 156293514257564634) (.w4 234961251877589346 237917645335494886 110133559329095682 214843814183896318)) (.seq (.w4 62244834159560926 106470167023785414 230602023456412090 62701379365178722) (.w4 46374967438935354 65656050552997150 109988784698361678 150945567137271402))) (.seq (.seq (.w4 156289090503905482 241717278449406310 1481053118857230 212162676376279658) (.w4 214841615024327738 126741828688873270 148693921958926214 83248043358850403)) (.seq (.w4 227084810200877110 47219345124559438 77618672655598882 109990116096019786) (.w4 151089190753341034 83430184394756290 153194764068129241 83389399356740210)))) (.seq (.seq (.seq (.w4 109001826978696266 34692970073232642 156293514375397390 108442957234770274) (.w4 237496493873238226 191333987779157014 65622533858991422 66503533516622758)) (.seq (.w4 116323079695571354 150944634910346506 252982883136508106 166109100589911570) (.w4 160936696003761910 189224879565507634 34692970073234206 234968497451892738))) (.seq (.seq (.w4 108443013074456702 252982883136508114 263396048506916370 34730653991770074) (.w4 189259175052382833 123500833333646973 121071970256227326 165156780489381034)) (.seq (.w4 244250944177903506 70383804417250 66505852964244666 189224935527615514) (.seq (.w4 48486502324963130 60870022433016130 148413520520613218 108442849860848710) (.w4 156999224632086738 252982883136506882 171455428635332114 79871404605114918)))))) (.seq (.seq (.seq (.seq (.w4 151227033439241570 83780147934597422 207946655045060254 96478535513737882) (.w4 46374421978221134 64530112032605474 77622375015057190 123500833348062166)) (.seq (.w4 245660642585810534 151511944389923006 120791629175917650 64954029578192786) (.w4 64992783123422526 33572365636141909 185425190941166138 252979503041809770))) (.seq (.seq (.w4 64951714753877310 120866356257429466 191336302711215717 108440216946809578) (.w4 237501067985231166 69879133086975799 112523068862826526 241724747314955002)) (.seq (.w4 113230866377280630 92818527550374750 212169243425179386 46092938376316202) (.w4 64672236791466506 169238790459819818 112662728190134038 129833689669373098)))) (.seq (.seq (.seq (.w4 150945558459256962 108442957235294410 237502231921365202 263396048506914614) (.w4 226379949288429530 57498151086918886 110271200161105698 189644832957862382)) (.seq (.w4 250165925858446394 33847479963686802 108297516644631526 174445304374951950) (.w4 208643784126307030 209916326895097574 156293510007558462 154607627926703722))) (.seq (.seq (.w4 108442849860718782 151508443992889222 44972875433053714 64958389085471770) (.w4 202595038684616666 212165068775562546 70383804422678 77620051505650390)) (.seq (.w4 36947071869197110 263393518907491582 156999224763551250 59604882932210270) (.seq (.w4 95496731834259846 92819317861583742 46233680159770970 64389370225297930) (.w4 155306187246998218 154745470732930102 87753210712366398 34943732686719578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121253083799818354 156012262656512122 209913273298262854 211880746368568450) (.w4 37088865960009022 253541001419594791 36522174970659842 30188206284932074)) (.seq (.w4 86208186479870814 151226964713868346 237501067968188622 116181569125551186) (.w4 263397929765640014 126736090425787962 102956488754627599 84093477617994454))) (.seq (.seq (.w4 77758577010738462 209913509434165782 109991086818528386 150807715776630378) (.w4 157000388605189438 126736953761536606 36945572872915926 227930669741277979)) (.seq (.w4 46376144251718474 88877130582788258 209914639104281830 27938472455111694) (.w4 155304945881254870 150804936932789866 126738732041572654 156999224632089622)))) (.seq (.seq (.seq (.w4 74908656740276830 55382484502776742 113230389706164426 112240958216274698) (.w4 155871297501467798 151367783809093822 252979503077855534 191334597767663982)) (.seq (.w4 214836903444945642 218040993274858506 116745300702862198 108865212579776654) (.w4 148553180075464702 117271830518893578 43702531371767022 156153004466444342))) (.seq (.seq (.w4 116076565782400010 28643641729684169 74944630360181810 64248628424672546) (.w4 116181650713806614 151227037730672958 156012262719426862 75967588483797118)) (.seq (.w4 121252894649817141 156150599190646126 156012262719425558 77234225878995070) (.seq (.w4 119557705566719369 177124784187705086 121251704943871270 154745586613686610) (.w4 119595002991283210 107454706599398585 57493825994296358 74945996094638422)))))) (.seq (.seq (.seq (.seq (.w4 119562803591059826 212162676376273058 86204501283243550 245662059926326330) (.w4 155873363379817474 60873492895043922 75933533659011678 242426162741450574)) (.seq (.w4 26391717388815890 260716216517853738 108445753131992094 148693921910949110) (.w4 263396765785064474 75230494798286151 88877048936989486 119562945393918858))) (.seq (.seq (.w4 154745470574859414 156996080729919698 156012262719429214 211880746271182974) (.w4 191340133793861974 19492543817652970 260716216546951918 215686757206525174)) (.seq (.w4 112666765510647102 72275852535498550 57496798136436310 91411762576557506) (.seq (.w4 54960276442514718 60872663940798194 77197864611545914 68189428396657894) (.w4 215686606918978586 13159550038772866 14989674234320190 44691671135886058))))) (.seq (.seq (.seq (.w4 245659268153017370 263396675631255742 126738731934749014 64992783106119642) (.w4 252979060698713321 213713237124387182 211882270990343458 214837148354941270)) (.seq (.w4 227045881837194250 227646540383588794 20900670322580478 189224995625045406) (.w4 150945567054302262 62699987764714518 161497674585410122 33287781247553130))) (.seq (.seq (.w4 149816110769046462 156430691255390546 206679240192758106 111823182325679130) (.w4 153195468389813066 44973635695086650 191334597746561322 108442772556158854)) (.seq (.w4 151511944386253102 226489498789678610 227119736916477282 192321108632733637) (.seq (.w4 62420578726775762 69032062380742982 110696964626255286 204428896371541042) (.w4 110271204447557362 34442058 0 0))))))))
def a22 : List (Nat × Nat) := [(1344,4300383401487583115849984610902062),(1433,4888573283620886210797045512658990),(1315,42041723939981585366793694227097985097),(461,7637821303922509815852),(1613,129968307191102959510642847),(262,6224260919507736627630232831627499939501914603789823904265176503297553560172464605180909285346967683108773450022864279977374781438017569)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204001001633285145 70301354089186226 38498963750586294 73081058952126) (.w4 34274253636829194 110128057693045718 44973635695087778 156012039324505406)) (.seq (.w4 129835111304597850 150945558462532678 108442957238046926 148693921958926214) (.w4 111823654820057298 108726957658019802 61156117742847798 109846475204136346))) (.seq (.seq (.w4 189088201034498162 148552162221163266 1621781998539090 255231942838258662) (.w4 112804406249586986 148693921910955030 148412283724958246 154744736205836622)) (.seq (.w4 26114051993443646 212162684966469862 147706410176385127 148414130444372490) (.w4 151367783808962894 126738732041572654 178494828469752174 119700998474762822)))) (.seq (.seq (.seq (.w4 161504142752023838 147707354870521138 201750632088669418 150804756526600510) (.w4 252980259096300554 64957598779512794 126735154170235986 147704967075763155)) (.seq (.w4 112804865858928686 211885736986478458 252980173097082174 178561734235854810) (.w4 254530093713262909 57634984432306538 97180646685214150 77762085992729270))) (.seq (.seq (.w4 104921619798657558 108159308919146838 46234414732839239 83251917419777430) (.w4 245660109934234954 39303485415427082 40327073690747518 79590788511501746)) (.seq (.w4 199779779003091270 237917048441604790 13018649353847934 30329841421582338) (.seq (.w4 110129874270623630 214843272978174074 108018700328175414 93246306344175298) (.w4 201750958463585238 263394077296231374 229901032005669842 92678576077998958)))))) (.seq (.seq (.seq (.seq (.w4 259562129901422934 158259702953216318 199779778970583054 212164707937485662) (.w4 161499628750963810 229896093879436962 93241839545551382 155309975340780982)) (.seq (.w4 245661823678090294 252980259096301758 64953651704567770 126735154170235986) (.w4 39519297779336898 202734505995470441 122374748739015962 14151283906380078))) (.seq (.seq (.w4 212162689261568370 108160069175936542 109004481179097694 68613178678512774) (.w4 67346657096435874 178533542041945186 206679239069896210 102951768486644578)) (.seq (.w4 161498980202513702 77760234771517698 67345003564436058 155304864390906978) (.w4 150804936932789866 126738732041572654 237499302835719274 201784429259162575)))) (.seq (.seq (.seq (.w4 119698649096590573 259736882551786930 154745586570430578 35821098947120138) (.w4 123362161763587027 46380928953681662 154603874216379142 111678609462464814)) (.seq (.w4 5421894967854074 163188457185150450 46094093732874578 79171831623912434) (.w4 5705316638463730 55105201382162434 110129715390646798 108164256812175718))) (.seq (.seq (.w4 148553180075464702 12322048585044090 260716216545772014 211888009027715118) (.w4 116321391837516118 44691550812182118 90994824371047434 237501067927684046)) (.seq (.w4 122655016954134691 31035328621249830 155871297593348354 156997291936780478) (.seq (.w4 260716216545778522 242426162887986410 126741356122277110 64951396785265982) (.w4 104921941997623258 206675237357291602 27658419121884566 234680257911128838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 1623929287412762 17387236752559338 35818139611108670 44691671135886058) (.w4 211883598023166490 126738646042352958 108726957711891478 79172320138594102)) (.seq (.w4 113195610204999882 256954778741578886 245242914122831685 492591950004966) (.w4 90430310959743834 156154709506066834 253682777072177282 253722227581586442))) (.seq (.seq (.w4 162763916747801525 179517089624689670 6552034958051530 156293741928189046) (.w4 211887785687322974 211318311674909014 75226753914048634 154745543601358118)) (.seq (.w4 199781677311790142 108721168085486258 260018348826233434 46094171126828042) (.w4 34275421801746926 252982191807465270 155308609574604394 126738732041572542)))) (.seq (.seq (.seq (.w4 108300789436811679 215828727491791922 86630506121593398 156717290136867218) (.w4 108161529507549310 87754589453091226 211320648279987518 46094467486650490)) (.seq (.w4 155308356153971182 153195468389811882 64951396878846474 154748588850485854) (.w4 126738732041572542 74101707633955182 33146983494650186 111539426651341750))) (.seq (.seq (.w4 76211766030699686 31173553622942970 156012039284399410 245660659766727002) (.w4 191335869002225542 211318311676615902 46094093824495738 155308356153971182)) (.seq (.w4 153195468389812314 64951396878846474 154748588850485854 126738732041572542) (.seq (.w4 173462516029297006 188661955388967930 215686606849775606 75229008728228746) (.w4 211322013920199974 148552948148013578 150804988479213902 151508628672024778)))))) (.seq (.seq (.seq (.seq (.w4 14432149059603986 148693921958926214 34274369511036226 44832149693897310) (.w4 52848750197152986 95491792598272582 68612469987415598 28640248761093246)) (.seq (.w4 148411038093088670 129835094124204158 252980258991446854 211880729054481410) (.w4 106611492983476566 108023957442988478 55101516344788674 90426608749976378))) (.seq (.seq (.w4 156994650566102546 108444756720163422 71414768803134 493171779371858) (.w4 352180900135774 30469685576532826 2850865175926670 30476248267817526)) (.seq (.w4 212162689261568102 211885058426080314 252980173097082174 204386948430104374) (.seq (.w4 75227290735286002 88877130541370222 90846978736460270 93241839557347490) (.w4 155311753530512702 150804936932789866 151511944346800430 156999224632086034))))) (.seq (.seq (.seq (.w4 260048739993590366 95918660865951189 129833689602921938 154323258267865218) (.w4 107601848057139494 96372935142738262 201888814024166541 109003300231514442)) (.seq (.w4 207803563891034802 57492881104115414 75084856682416470 206675417782356050) (.w4 112241602321254514 147991918094256678 76787730546778 191340120907385278))) (.seq (.seq (.w4 216671984049651730 44690747704548594 64951396942678554 148412472727899138) (.w4 156575216911716478 154463995671419718 263396675631255854 126738731934749014)) (.seq (.w4 33115743166733334 76697409621054 109848021505742514 32158586965661050) (.seq (.w4 156293720425699650 211885011138449758 65655526629773654 64670295482370882) (.w4 45453566 0 0 0))))))))
def a23 : List (Nat × Nat) := [(593,348486033718899545547677011447213456474176),(1433,596749668410752710728375066670),(1742,5131994389537484670360313411166367),(1687,932351233388978249),(346,66896486747667251898184944789277605070475070402758049641137066932960402583175028455882756)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129832946540810609 106613361258205314 66506183620891466 94652517290676522) (.w4 151229468601550110 155733278737108498 213535443732336834 253961663173165978)) (.seq (.w4 245516640895041626 108300767961350186 204286243384921342 106610135709719742) (.w4 157136788197282046 85641650199005530 64529545055765798 66501321608464166))) (.seq (.seq (.w4 156714550015363230 129835102707323002 151367783809093930 156154709504495910) (.w4 111819802257461378 123082653876295642 77656661826673246 251571930552798665)) (.seq (.w4 234687340536463946 214840313752786822 113645841922989314 263394961945730070) (.w4 188521534735227486 44825880151006374 61152764493237454 158542573964825406)))) (.seq (.seq (.seq (.w4 177965120324309246 56226033243066738 65656054863563146 106614550904898850) (.w4 191338102416148346 10492732045462502 129833689669373182 154463995756220546)) (.seq (.w4 118855246510099562 108440603565563138 237498267784121502 258857205554814270) (.w4 85926075692157278 129833689671078174 261282774375403650 237502231909174282))) (.seq (.seq (.w4 66186510354813258 110832612684268846 38354236384417254 210900518632095826) (.w4 156712565545180450 154604900664807550 1625037524504774 79873062420027270)) (.seq (.w4 113648831362567474 263394962059500566 103096448755733407 258889180410612550) (.seq (.w4 176701755724991446 158829701052170654 90850754012582298 118858587851262114) (.w4 128847539377085698 211883598135365930 111819802254840150 123082653876295642)))))) (.seq (.seq (.seq (.seq (.w4 77656661826673246 212162783791481681 32158827721201170 113648895689429338) (.w4 155734069132073566 30018337306903798 92113710675853318 252982883181862122)) (.seq (.w4 214837139771563326 189506285922976699 153054589283014210 190773004845778214) (.w4 77481650313955114 121670412883789130 67347511851162438 263393780778993886))) (.seq (.seq (.w4 188521792498667850 20618873232235734 206676272270085630 75088936916680806) (.w4 46233680159375374 85782121309864798 153055379544676238 156293514302524470)) (.seq (.w4 111819243914464874 1622237139371898 211880737688063134 161747355035570518) (.w4 120263441601206062 27240630537358922 158545627716324862 14711863014397402)))) (.seq (.seq (.seq (.w4 60874626629567482 118855246341278974 41026294325777938 639157717107182) (.w4 44691671135886058 129834866460395678 108442957234772806 126738646042351494)) (.seq (.w4 252982883181860826 120228756595219774 46232881311061230 3170521295559966) (.w4 71736860411794 236516708727592254 10209534660385902 211883598234583874))) (.seq (.seq (.w4 215686757290152278 123081339619446914 263397457449913502 106614975017095498) (.w4 88456670570154446 46233684624870210 153056857014994206 184016226737129262)) (.seq (.w4 93662252516054654 156293505669074306 111820656958835782 29347393478662106) (.seq (.w4 128847543676770930 113649277991324926 155734069117656086 125191551624711759) (.w4 109846483714248190 188486528599265610 39619013988648698 177119462742494554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44404758682605622 639157717893674 260723595273372702 128846534442687322) (.w4 155871301829725570 211883598132089170 108863859712397654 118856655197771762)) (.seq (.w4 113651927899636546 237498267693554710 215789468339083226 118856655172600218) (.w4 123081339619443522 155732587353935006 148693921958926214 29913306029202454))) (.seq (.seq (.w4 261419981454770178 211880333919064398 113364366983762262 263397706558019546) (.w4 249038346599307163 109002595864742362 186409601682442062 150804829564112426)) (.seq (.w4 151508628671893698 113364092113587730 148693921910955030 122799946248553826) (.w4 155733527930670614 52430239015214398 232716251077479622 166286653321055682)))) (.seq (.seq (.seq (.w4 46374967427533558 166142612962084130 122798249766883522 125752358305860986) (.w4 69877582520945399 166283586702870318 21606552508108226 25263158812673126)) (.seq (.w4 98730700378539226 150945558546288118 122798181047537866 127410075017219450) (.w4 150381667995032298 242280382927668458 160936644406088578 174444226374074378))) (.seq (.seq (.w4 213709891128067090 44968438804453262 118577486598313978 116882529186027418) (.w4 156575225502437694 148693921910950922 113368799369694738 263393913980656662)) (.seq (.w4 253087677285603290 103515783666273390 64670282544386542 78323270739625762) (.seq (.w4 148693118699376166 156996536019521726 155733527930670614 71251212954967358) (.w4 65938513372317690 127302128542615574 123920554747560738 109707249476633302)))))) (.seq (.seq (.seq (.seq (.w4 111678944509890758 51582425194008054 62276998078598594 159668589675613662) (.w4 166147801323473150 47219345132554198 46092938376316746 166283303204357930)) (.seq (.w4 21041339100103854 35255537667740218 492592164439190 30192999585219766) (.w4 198236219149189982 147569804415801274 91271025111404638 261425246989257106))) (.seq (.seq (.w4 93667281991179550 148271726530859326 154604093211218042 151227037730672838) (.w4 126737417680392398 122798211089502574 211880359783894394 118571645462974806)) (.seq (.w4 245665006328024214 110134808300592446 127016989884355054 78325955095103266) (.w4 129834857900477990 126738731936714882 121390836205949294 108023519378218302)))) (.seq (.seq (.seq (.w4 33426500156431387 212444198844437378 127579514829866230 118571404815834194) (.w4 211885058418348390 214839235709047126 212592014420810774 6125364481137747)) (.seq (.w4 60165291359010938 109002604325050898 66079555816588854 91692954235246082) (.w4 150804829564114098 151508628671893698 121393804015767058 48487365618764798))) (.seq (.seq (.w4 214839648001793106 81319122073623366 72355268860701 108298904112793418) (.w4 185850036038472058 242424212857885738 127018063703115006 47647424481662562)) (.seq (.w4 151085398356724734 156996535979413706 214839523478408726 249006290139814726) (.seq (.w4 20904192329452602 87751235004598746 186409601690175310 151508628671499818) (.w4 211880338257284626 118572813694079318 255125191486414082 0))))))))
def a24 : List (Nat × Nat) := [(1526,106110523285577),(665,631401711870078421087625486367),(1798,388751560305688164763324219423),(1510,513463688733507628),(1812,154913329502063478621239544309342713007402702615060497)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122801179031309461 155733527930670614 198371479718042942 234686210827422246) (.w4 154604887772826170 154323271064424646 156154709547618598 48488855915532418)) (.seq (.w4 87753133505187114 257483111241944594 113364367043271762 214839648001793046) (.w4 92155908676983622 171490620363445765 92113676355308570 257483111235783290))) (.seq (.seq (.w4 151086411780791378 154464103042453694 211880338229104942 118572813694079318) (.w4 113367356340509954 214839648001793046 255129920192453446 110127099698681741)) (.seq (.w4 88735624353356306 108300175244594714 186414278909560654 126738731940384958) (.w4 261282765686772078 252979095015856026 116887236578577826 245663842437110866)))) (.seq (.seq (.seq (.w4 73679045280308019 204567632422178242 67065225050393938 87329602317124898) (.w4 195842268995849414 237919402064675118 127015980538332286 29914724242489346)) (.seq (.w4 91415473549017950 151086411873585554 154323275359785154 156154709547618598) (.w4 118572813673631874 113367356340509954 155729902892555286 244957492107873530))) (.seq (.seq (.w4 245665324155604518 109710170130515071 25263158812672614 110692021116143866) (.w4 38357191167118414 210895141333041898 110972147615210198 154603504800960858)) (.seq (.w4 48484114271375558 252979095158197546 90850801232842146 212728581504699642) (.seq (.w4 155874243862925434 14570863483752786 211887785784446454 212588513939103038) (.w4 23996160536254367 213150707832914246 156575238343559342 14574114781858826)))))) (.seq (.seq (.seq (.seq (.w4 148693921910951414 245663842303547290 58478081120640318 89444542970664578) (.w4 78182803760417742 171773409524911302 109003231399451150 193448911264352506)) (.seq (.w4 212728589944949338 244819099551203526 106892134668110666 54397773086919534) (.w4 46092942671939170 211322013987834334 148411038132274302 110553259356131662))) (.seq (.seq (.w4 154745578018771242 151508443992889222 261282765686772078 252979095015856026) (.w4 127583285693582754 116886373256600370 245663842437110866 97325098269904402)) (.seq (.w4 10629462196684846 70446279186519222 109003231295242642 87329602242282786) (.w4 212167740327396190 154603491850521126 151367783809093830 48488787198808354)))) (.seq (.seq (.seq (.w4 108444722569219370 255090264849976470 87751192055189030 44969503825399314) (.w4 122800934099422262 155733527930670614 6968890495966526 80857524825689566)) (.seq (.w4 193451149030394930 102951484994161482 46094853950997798 153197684709460446) (.w4 127018463058007926 90849405354575102 155871297541180966 154745470648127082))) (.seq (.seq (.w4 151508443992889222 118572813701811730 113367356340509954 155729902892555286) (.w4 244957492107873530 110029028587281726 27236515996964261 233137973917059322)) (.seq (.w4 122794938307250726 54960448141167143 46376840068532314 31035328621253358) (.seq (.w4 94367275720315138 17381885158427070 14707086978777438 246368930018690042) (.w4 109989755247859710 255090264842505770 212591949769018666 155871301829725602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 151367783808962898 156154709504495918 113367914629369986 214839648033643542) (.w4 122836681138445126 93523387688224529 212447115124607422 211884903801888070)) (.seq (.w4 126879636926828886 121387537562407242 209913530953309442 263397929766292898) (.w4 263710736652638170 263674542970179113 116885793594740090 252979095029225294))) (.seq (.seq (.w4 261321828569259326 46094274246545901 202593575281296950 155306208718558370) (.w4 151508508410449514 45254748790949194 113367794424679434 263397706558019546)) (.seq (.w4 201328788035443970 84938735738361122 63686370019575690 233983412422905334) (.w4 250586974306372194 33707588396190918 14988557542556198 213717476040442714)))) (.seq (.seq (.seq (.w4 86203393181685646 151227037728312378 108865212706393098 127439249690662898) (.w4 121389977179722794 209913531095649578 157000388569664930 214839643737493014)) (.seq (.w4 201010949713501502 125752032001723442 110691973871372418 38497091281030222) (.w4 34552086331200086 241721135368044558 45252164127890390 148553201523425862))) (.seq (.seq (.w4 110554075399786834 108442849860718890 47646221991090054 127581331534450214) (.w4 116890457796316538 252979095029225294 64251420248708982 148693118705141022)) (.seq (.w4 88877139182817598 150804941169561858 126879636906381522 263394962067101658) (.seq (.w4 42574393787847275 127441680668498858 238589113234824510 127298744213117886) (.w4 113370629008985098 261282765727013910 155729902865810290 127439060687978918)))))) (.seq (.seq (.seq (.seq (.w4 245663842308915398 148693921958926214 124905253387142299 111959865482873578) (.w4 123919811727656090 125755077012817802 233978017965607078 87752695262286918)) (.seq (.w4 64249766646059626 161498980202513702 181624359586828546 148271683597568558) (.w4 129835111304073338 151227037730672938 156154709547618598 155729902924402898))) (.seq (.seq (.w4 261282765780097010 209913530965361994 263397929766292898 155905820572456922) (.w4 108298122249048925 182613073864759078 211883598129334450 156996536016900438)) (.seq (.w4 209913530997345814 118579054248660386 214843814118759682 209736433389738822) (.w4 63687551135580974 87752678213229234 37084347627274794 44691671135886058)))) (.seq (.seq (.seq (.w4 47644396557504038 108442849860717946 155729902924402194 122799864642604054) (.w4 214843814241307798 110690529781979974 94090215992396846 75227505529131210)) (.seq (.w4 127579420262303835 60031894031370330 125749961648442478 6971069215345118) (.w4 110132842184379386 29907233850857358 70375187352774 3873585917004222))) (.seq (.seq (.w4 255231311343321182 14432002813663046 261282765837107246 156996415720724466) (.w4 252982191704444054 156715945783005394 156434488013426814 154745470732930118)) (.seq (.w4 156156281558862858 31319173324443778 109707236661592242 64394438381342298) (.seq (.w4 107173605289297186 198235635139546422 156293763326740938 150945558459257130) (.w4 66680851325718730 0 0 0))))))))
def a25 : List (Nat × Nat) := [(534,225449190966636425325692069131998212402766023237813660125260759052),(1108,7651205193),(473,1563300366200379503742115395653434043499178658061856325636)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 128568233390966629 66502988115153226 123223168038931846 169203680361255250) (.w4 263112585020643722 129268755325590726 155309004800464190 151227037730672838)) (.seq (.w4 128005498160222510 127160038085169270 160096931150240582 169976004501636966) (.seq (.w4 241583816548352025 29766260108493238 2330146462564354 6268004510793770) (.w4 211883598132089150 149678856644271422 169980462594462150 113787214975278389)))) (.seq (.seq (.w4 166288912492071982 46093492431296922 65796779450238242 79874681632003390) (.w4 151227037748497718 148270850400128582 245661166540621666 66644086506851758)) (.seq (.w4 177262338149159250 51025248811942178 64394421089668610 118998621065905406) (.seq (.w4 189223917517608254 160094079286318230 155307535756232550 154745483529621694) (.w4 155729954546585118 123220195922350290 186939176579436882 235952129901299574))))) (.seq (.seq (.seq (.w4 45250480618408054 20905742611319918 154604909255005502 245661166571295014) (.w4 128568486786698806 154502616018391378 237076244301421801 39062386251073402)) (.seq (.w4 126172298631775178 258464399512240150 2322265197707374 118993849205463966) (.seq (.w4 160092610404356254 128568220479851950 1766715588284746 211884895216667906) (.w4 1798940754910526 259028758428323329 201752878419740494 117164012752669698)))) (.seq (.seq (.w4 113790865828811118 128004506052136326 127161073230090358 1802441153125190) (.w4 46239353850892545 225961474351632782 126175872118885322 39062025565968894)) (.seq (.w4 774964572521510 261419981260390402 1624796976316482 160092610404352050) (.seq (.w4 211885011175936318 127160888565240150 155729954464013126 123220195922350290) (.w4 149714109835710802 121528833480528957 29205354767781354 234261494412414002)))))) (.seq (.seq (.seq (.seq (.w4 211885058520718534 245661166565658966 128005369336499782 263394970543001718) (.w4 32158818988527810 93243869928198302 44966991301906010 87895176560970862)) (.seq (.w4 26248724877708399 126174540745741990 153198921693860578 88736539094747578) (.seq (.w4 46233671569835310 65796779469899610 201749060165113150 150800521678751966) (.w4 148693921910952238 87895167971430766 245661166489765214 123220238858783854)))) (.seq (.seq (.w4 155729954455883318 258710992083423570 90851694585381278 118996413325052066) (.w4 246930002889737946 111956974890980610 113788941587384182 127160858507417478)) (.seq (.w4 155729954464013126 123220195922350290 150944274368631122 66325954952105066) (.seq (.w4 199783730316118382 129129323540843130 119282750295180542 3874131368674250) (.w4 32158587199626418 127160935812107574 128005498160225094 107316902683414646))))) (.seq (.seq (.seq (.w4 211884895175508014 156011081540637014 245239747598196030 207237362641209818) (.w4 204004197122115406 260435914157657690 110409592555115238 234542874782793838)) (.seq (.w4 44973532635533934 79874681655460434 10489557925561698 150804988479868162) (.seq (.w4 148693921910952238 128568486877400606 148270850396197194 150948994437680558) (.w4 128039342482722974 34129801038988205 3870287372944258 32166494000447582)))) (.seq (.seq (.w4 156434488006348918 149679079975750726 150944368614116330 148693921958926214) (.w4 161464381096004606 46374409070778058 73259663108016078 186547865200823506)) (.seq (.w4 12736856525836910 38491705213255690 110836997670503506 66786868196216158) (.seq (.w4 189227864726375450 128004042157397606 123220277546912874 129835102714925374) (.w4 156154709504495806 3881695121538 0 0)))))))
def a26 : List (Nat × Nat) := [(865,77076658875823163870306449),(903,35561149270651613480865934550887825454)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 33 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f68ecc1d603a907430e741c3234c45428a72147022243eb07cc0f8c1c9037806e90ad814f828e850a08f011c81dc033d05a20ab014e8293032e04d406d003c else 0x28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c) else (if page < 3 then 0x29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c else 0x29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c)) else (if page < 6 then (if page < 5 then 0x2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc else 0x2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c) else (if page < 7 then 0x2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c else 0x2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc else 0x2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c) else (if page < 11 then 0x2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c else 0x2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d)) else (if page < 14 then (if page < 13 then 0x2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd else 0x2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d) else (if page < 15 then 0x2f1a5e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d else 0x2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce else 0x309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e) else (if page < 19 then 0x311c6234c46188b31146224c441887310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e else 0x319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f)) else (if page < 22 then (if page < 21 then 0x321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf else 0x329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f) else (if page < 23 then 0x331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f else 0x33a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x34286848d089a10341e6838d069a0c34166828d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf399e633ca6790cf199e233c26780cef99de33b8676cced19d933b0675cceb19d533a8674cce919d1 else 0x34aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a15) else (if page < 27 then 0x352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a56 else 0x35aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96)) else (if page < 30 then (if page < 29 then 0x362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad6 else 0x36aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16) else (if page < 31 then 0x372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b56 else (if page < 32 then 0x37ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96 else 0x382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd7)))))) else (if page < 50 then (if page < 41 then (if page < 37 then (if page < 35 then (if page < 34 then 0x38ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17 else 0x392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c57) else (if page < 36 then 0x39ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97 else 0x3a30745ce8b1d153a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce709ce039be7378e6e9cdc39b67368e6c9cd8)) else (if page < 39 then (if page < 38 then 0x3ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d19 else 0x3b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d59) else (if page < 40 then 0x3bb67768eec9dd83bac774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d99 else 0x3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc))) else (if page < 45 then (if page < 43 then (if page < 42 then 0x3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c else 0x3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c) else (if page < 44 then 0x3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c else 0x3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc)) else (if page < 47 then (if page < 46 then 0x3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c else 0x3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c) else (if page < 48 then 0x3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c else (if page < 49 then 0x4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc else 0x40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c))))) else (if page < 58 then (if page < 54 then (if page < 52 then (if page < 51 then 0x4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c else 0x41bc837506e20db41b4836506c20d641aa835106920d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c) else (if page < 53 then 0x423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df else 0x42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f)) else (if page < 56 then (if page < 55 then 0x433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f else 0x43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f) else (if page < 57 then 0x44468889110a220443e887910ea21c4436886910ca218442e885510922114420883d107220d44168829104a208440e8819102a2044406880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df else 0x44c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a224))) else (if page < 62 then (if page < 60 then (if page < 59 then 0x45608abd156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45348a6114b229545288a49147a28e451a8a31145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089b1135226944ce8999132a264 else 0x46008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922ed45d88bad174a2e745cc8b9517222e345c48b8517022df45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a08b39166a2cc45948b1d16322c545888b0d16122c145808afd15f22bd45788ae915ca2b6456a8acd15922b1) else (if page < 61 then 0x46868d091a0a340467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a32446468c89190a320463e8c7918e231b46348c6118ba316462a8c51189a31146208c3d187230d46188c2d185230946108c1d183230546088c0d1812301 else 0x472a8e511c92391471e8e391c6a38c47168e251c42387470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f08ddd1bb237546e88dc91b8a37046de8db91b4a36846ce8d951b1a36146be8d751ae235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a52349468e8d191a2a344)) else (if page < 64 then (if page < 63 then 0x47d88fad1f523e947ce8f991f2a3e347c08f7d1ef23db47b28f551ea23d247a28f411e7a3cd47988f2d1e523c947908f1d1e323c247828f011dfa3bc47768ee51dc23b6476a8ed11d9a3b247628ec11d723ad47568ea91d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2396 else 0x487e90f921ea43b487490e121ba436486a90cd2192430485890ad214a428484e9099212a42448469089210a420483c907520e241b4834906520c2417482c905520a241348249041207a40c4816902920424074808900d201240148008ffd1ff23fd47f68fe91fca3f847ee8fd91faa3f447e68fc91f823ee) else (if page < 65 then 0x491a92252442487490a9211241a482490291f923ea47c48f691e923c247748ec91d523a247348e291c1237246d48d891ad235246948d0919d233246548c8918d231246148c0917d22f245d48b8916d22d245948ae915922aa45448a49145228244e489a9131225a44a4892911d22324454888910d2212441 else (if page < 66 then 0x5796ab5532aac114b9aaf812f1a5ac55029af1536a6425400ae7d5efab265460a30d533ab0b5020a70159ea4cc498692fd25f24ba497292e125ba4b6496a92d1259a4b2496292bd256a4aa495292a125324a54948928d25124a14940927d24f249c4936926924ca498492e925524a249249229241247a48e else 0x28be5130a62d3a6ac0555a09e215c22a5a54ee9f0530b2694503aaf6549faaa454eaa6a9607aafe5492ac59634a97c)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9527 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9527)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 25, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4249) : wantedMask i=outRhs i := by
  by_cases he0_33 : i<2112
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
            · by_cases he31_32 : i<2048
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
  · by_cases he33_50 : i<3200
    · by_cases he33_41 : i<2624
      · by_cases he33_37 : i<2368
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
      · by_cases he41_45 : i<2880
        · by_cases he41_43 : i<2752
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
            · by_cases he48_49 : i<3136
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
    · by_cases he50_58 : i<3712
      · by_cases he50_54 : i<3456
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
      · by_cases he58_62 : i<3968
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
        · by_cases he62_64 : i<4096
          · by_cases he62_63 : i<4032
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2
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
