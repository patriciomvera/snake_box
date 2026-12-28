import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4ec13a04e413804dc13604d413404cc13204b412c04a81290488117045810d043010b04281090420106041410003e80f903480d103380cc032c0c60248090023808d022407f01f007301b806c01a40670190063017c05901580550150051013c04b012802f006c01a00640180058014 else 0x7241c8071c1c607001bf06f41bc06e81b206c01ae06941a3068819f06741980654193064418d062c1840608181060017d05e017305b016b05a8166059015f057815d057015a055c1520544150053c14e053414c052c14a0524148051c1460514144050c142050414004fc13e04f413c) else (if page < 3 then 0xa582940a4c28209ec27709c426f09b826b09a8268099c26609942640988261098025e096c25a0960256094c250093823d08ec23808dc23408c82310834209080820107fc1fe07f01fb07e41f807d81f507d01f307c81ee07b41ec07ac1ea07901e307881e1077c1de076c1d9072c1ca else 0xd8c3610d7c35e0d4c3520d443500d3c34e0d3433f0cf432f0c903040c0c3020c002fd0bc82f00bb82ea0b882df0b6c2d70b582d50b502d30b482d10b402ce0b302ca0b202c70b142c40afc2ba0ad82b50acc2b10abc2ad0ab02ab0aa82a90aa02a70a982a40a8c2a00a7c29d0a6c298)) else (if page < 6 then (if page < 5 then 0x113044b1128449111043e10ec43a10e443810dc43510cc43210b042b106c416103440c102c40a10244080fec3fa0fe43f80fd83f50fac3e80f943e20f7c3d90f603d60f4c3d20f403cf0f243c30f083c10f003be0ef43bc0ee43b60e7839d0e703990e5836d0dac36a0da03670d98365 else 0x141c505141050213f84f113b84ec13ac4ea13a44e8139c4e413884d3132c4c913144c313004bd12ec4b912e04b612d44b212c04ac12ac4aa12a04a6128049b1258493124048e122c4891220487121048311f847d11f047b11e847911e047511d047311c845f11684521144450113844d) else (if page < 7 then 0x16d05b316c85b116b45ac16a85a916a059d16645961644590163c58e16345891618585160458015fc57915e057715d857415b456c15ac56a154054d151854014fc53e14f453c14ec53a14e453814dc521148051e147451b1468518145c514144c5121444510143450c142c50a1424508 else (if page < 8 then 0x19506531948651193064b1928649191c64619146441908641190063f18f863118c062f18a862918a06271894624188c622188461a1864618185c616183460c181860017f45fa17e45f717d45f417cc5f217b45ec17a85e9177c5dd17645d817545d1173c5ca17205c5170c5c216ec5b5 else 0x1cac72a1c9c7261c947241c8c7221c8471f1c7871c1c6c7191c607171c547141c4c7121c4470e1c3070b1c287091c1c6fc1bec6f01bbc6ee1bb46ea1ba46e81b9c6e61b946e41b8c6e21b786d51b306c61aec6b91adc6b61ad46b41acc6b21ac46a71a906951a2c6891a0c67c1958655)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x1fb47ec1fac7ea1f707db1f647d81f5c7d61f547d41f4c7d21f447d01f387cd1f307cb1f287c91f207c71f187c51f107c31f087be1ef07bb1ee879e1e5c7961e507931e4078f1e3878d1e247881e187821df476a1d8075f1d707591d547541d4c7501d0c73e1cec73a1cd47321cbc72e else 0x232c8bd22ec8b922d88ad22b08ab22a88a922a0899225889522508932244890223888d222c88a2224888221c884220c88121c887121bc860217c850213c84620d082b20a4828209c82620948242088821208081f205c81320248031ff47fc1fec7fa1fe47f71fd47f31fc87f11fc07ef) else (if page < 12 then 0x25ec97a25d497325c897025ac96a25a09672594964258095d257095b25649582558954254094d250093d24f092e24b492c24ac91e247091b24689192460916245091324488fa23c48f023bc8ed23b08eb23a88e823908dd23708db23688d923608d723588d523508d323488ce23348cc else 0x28e0a3728d4a3328c4a3028bca2e28b0a2a28a4a28289ca1f283ca0e2834a0c2828a072818a0527b49e827909e327849e0277c9de27749dc276c9d9275c9d627549d427409ce27349be26e49b626c89b026ac9aa26a49a8269499f267899c26689972658994264c988260497e25f497c)) else (if page < 15 then (if page < 14 then 0x2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca8029fca7e29f0a7929e0a7729d8a7529d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca662990a632988a602974a5c296ca5a2944a4f2938a4d2930a4a2920a472918a452910a432908a412900a3f28f8a3d28f0a3b28e8a39 else 0x2eecbb72ed8bb52ed0bb22ec0bae2eb0baa2ea4ba82e9cba62e94ba42e08b802df8b7c2de8b782dd8b742dc8b702db8b6c2da8b682d98b622d84b5d2d6cb582d58b542d48b502d30b4a2d18b422cf8ab62ad0ab22ac0aae2ab0aaa2aa0aa62a90aa22a80a9e2a70a982a58a922a40a8f) else (if page < 16 then 0x3190c623180c5e3170c5a3160c563150c523138c4c3128c483118c443108c3e30f0c3a30e0c3630d0c3230c0c2e30acc29309cc25308cc21307cc1d3058c143048c103038c0c3028c083018c043008bfe2ff0bfa2fe0bf62fd0bf22fc0bee2f38bcc2f28bc82f18bc42f08bc02ef8bbd else (if page < 17 then 0x4465117443d10d442910643fd0fe43d10f343c90ee43a50e8439d0e443890dd436d0d9434d0d1433d0c9431d0c543010be42f10b842dd0b642c10af42b50aa42a50a642950a03278c9a3260c963248c903230c8a3220c863210c823200c7e31f0c7831d8c7431c8c7031b0c6a31a0c66 else 0x47b11e547891e147751d8475d1d347451cf47291c747151c346f91ba46e51b746d51af46ad1aa469d1a5468119d4665197463d18b462518145f917d45ed17545cd16e45b11684589160457d15e45611544549151453d14e45351494515143450113e44ed13544cd13144a1126449111b))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x4b652d74b592d54b2d2c94b192c44b092b94add2b44ac92b04a9d2a54a8d2a24a8529c4a612964a5128d4a252854a0d28149e127449c927049a9267498d26149812584959252494124c4915243490924048f123a48e5237489d223488521d4861214484520d482120448011fc47d11f0 else 0x50114034fd13f24fc13ed4ea13a44e713934e3538a4e0937f4df53734dc93714da93674d993644d8935c4d653584d593544d3934a4d213474cfd33d4ced3374cc132e4cb13274c893204c7d31e4c613174c593144c3930a4c253084c1d3064bfd2fc4be92f84bd92eb4ba52e74b952da) else (if page < 21 then 0x52bd4ae52b54ac52ad4aa52a54a852954a352894a1528149d526d49a5265498525d4965255493523548a52214875219482520547851dd47651d547451cd47251c547051bd455515144c512d44a5125448510942e50b542b50a1424508d422508541e507541c5059410503540b5019405 else 0x54d553454cd53154bd52e54b552c54a55265495524548d522548551c546d5195461517545951354495115439504540d502540550053ed4fa53e54f853dd4f653c54f053bd4ee53b54e853954e353714db53694d853314c853194c5530d4c152f94bd52f14bb52e94b952dd4b552c54b0)) else (if page < 24 then (if page < 23 then 0x5add6b45aad6a75a956a35a8569c5a6d68f5a3168959f166a599d6645989654594964958ed63a58e162758956225855613581d60357f95fa57b95ed57915d957355cc571d5c356e15a9564558355d957455c956b55955625565557554d552554154d5529549551154254f953b54e9537 else 0x5eb57a55e7d79e5e4578e5e357875e197805dfd7785dc576f5d7d75a5d617575d517525d3d74d5d297485d1d73d5cd972c5c8571d5c5570c5c157045c0d6fe5bf16fa5be56f85bd96f45bc56f05bb96ec5bad6ea5ba56e75b796d35b496d05b356cb5b296c75b096c15b016bf5af56b8) else (if page < 25 then 0x643590b641590063e18f363c18da63518d2633d8cb63218c662fd8b662d18b26299893624989061ed87761b986961a18656191861617d857611583e60f583c60dd83560cd83260c582d609981d6061815605181360398045fd97f55fd17f35f957d95f5d7d55f397c95f117c35f097bb else (if page < 26 then 0x6939a4b6925a466915a4368fda3968e1a3768d1a2c6899a216879a1a680da0267f99fb67e59f667d19f167c19ef67a59e767959e3677d9db67619d767419ce672d9c866f59b566cd9b266a19a4664998165fd972658195b656595264f5934648d922648191f645d915644d912644590f else 0x6ba5ae56b91ae36b81adf6b75adb6b69ad96b5dad66b41acd6b31acb6b29ac86b1dac36b09abe6ae9ab96ae1ab66acdab26ac5aaf6a91aa36a7da9d6a71a9b6a69a966a51a936a45a8d6a31a8a6a19a856a0da826a05a8069fda7d69f1a7569cda7269c5a6c69a9a686995a646981a51)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x6f25bc66f0dbc06ee5ba36e49b7d6de1b766dc5b6d6da5b646d71b5b6d65b566d55b506d1db456d0db406cfdb3c6cedb366cd5b336cc5b306cb1b2a6ca1b276c91b236c89b216c81b1c6c69b196c61b166c55b106c3db0d6c31b0a6c15b016bf9afd6bf1afa6be1af66bc5af06bb9aec else 0x719dc657191c637185c60717dc5e7175c5b7161c577159c557151c537149c4f7139c4d7129c49711dc457111c427105c4070f9c3d70e9c3970e1c3670d5c3470cdc3170bdc2b70a5c24708dc20707dc1e7075c187059c087011c016ffdbee6fb5be76f85bdc6f61bd56f49bd06f39bcd) else (if page < 30 then 0x7351cd37349cd07335ccb7329cc97321cc37309cc072fdcbe72f5cbb72e1cb672c9cb172c1caf72b5ca67295ca17281c9e7275c9c726dc9a7265c98725dc95724dc927241c8f7229c877219c857211c837209c8171fdc7e71e1c7771d5c7371c9c7171c1c6f71b9c6c71adc6a71a5c68 else 0x7501d3e74f5d3c74edd3974e1d3374c9d3174bdd2e74b1d2974a1d277499d25748dd217481d1f746dd1a7461d177459d157451d117441d0f7435d0b7421d057409d0073fdcfd73f1cfa73e5cf873d9cf473c9cf173c1cef73b5cec739dce67395ce37381cdf7379cdd7365cd87359cd5)) else (if page < 33 then (if page < 32 then 0x76addaa76a5da87695da4768dda27685da0767dd9d7671d9b7665d98765dd967655d94764dd927645d90763dd8e7635d8c7619d847609d7d75f1d7975d1d7375c9d7175c1d6e75b5d6c75add6975a1d667595d637581d5e7571d56754dd51753dd4d7531d48751dd467515d447509d41 else 0x7839e0c782de0a7821e077819e057811e037809e017801dff77f9dfc77eddfa77e5df877dddf677d5df377c9df177bddee77b5dec77addea77a5de87799de1777ddde7775dda7761dd77759dd47749dd17741dcf7735dc87709dc176f9dbd76f1dbb76e5db876d5db276c1daf76b9dac) else (if page < 34 then 0x7969e58795de567951e537949e517941e4f7935e4c792de4a7919e457911e437909e417901e3f78f9e3d78f1e3b78e9e3978e1e3778d9e3578cde3278b9e2d78b1e2b78a9e2978a1e277899e24788de227885e207879e1d7871e1b7869e197861e177859e157851e137849e117841e0f else (if page < 35 then 0x7ab9eac7aadeaa7aa5ea87a9dea67a91ea37a85ea07a7de9e7a75e9c7a69e997a61e977a59e957a51e937a49e917a41e8e7a35e8c7a29e897a19e857a11e837a09e8179fde7e79f1e7b79e5e7879d9e7479c9e7079bde6e79b5e6c79ade6a79a5e68799de657991e617981e5f7979e5b else 0x1f187af1eaf))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2243 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 3, refAt (2240+i.val)<7961 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2243) : refAt i<7961 := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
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
          · by_cases he7_8 : i<512
            · have h := inPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
        · by_cases he13_14 : i<896
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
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
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2907, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2243) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2907, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 219206839601275657 93944015139703410 98030556262368850 191338553265030762) (.w4 143204077503058018 291828710773686430 314064615454482070 292669467808697698)) (.seq (.w4 276312506845176570 33429416239497894 20486356230284022 70581849771675406) (.w4 57915248210151390 198232602791845258 305893873869723078 305479787592485714))) (.seq (.seq (.w4 103515371386244402 291822882272511586 292946239796352182 275497359623655398) (.w4 300553842353180002 310406162106884202 268747165577842026 57212660495751254)) (.seq (.w4 98030556296971862 315050396122023530 56789313926800094 179374432360273306) (.w4 634350748142950 5419018225386418 62142286337478414 30901201197274626)))) (.seq (.seq (.seq (.w4 221037560690969906 315472617218315446 80575160851170358 275497359633621126) (.w4 304916678436659550 291822882386940922 57352281095341818 120551191745333066)) (.seq (.w4 268741921536418474 57070797519919190 225955770626804334 194571336494156514) (.w4 120687870337946942 315331274223456230 54396462229201658 140956185970808982))) (.seq (.seq (.w4 122936925611958614 179797645542364226 315647057239544850 13158970216088221) (.w4 90853013152924214 66361469041446314 121814723716384574 80011141352986102)) (.seq (.w4 255233394572859854 36241280082449998 121250850386419022 74804094698725478) (.w4 121106612385416802 232290912052388522 57212660406230486 56789313953138262))))) (.seq (.seq (.seq (.seq (.w4 57633764656879894 179374432360273306 58621534208331110 137152357035876458) (.w4 292669467808695974 314303876284883714 287739901913794506 140954287740491262)) (.seq (.w4 195279022776327866 255234485404502466 291822882276444402 113929279663442054) (.w4 104499335356550382 312233013540226674 219205727204745950 93944015139703410))) (.seq (.seq (.w4 191338553264244306 143204077503058018 310405440531926382 192045835596533562) (.w4 61617450105512062 186131021502547881 121247225450399694 57352281063628902)) (.seq (.w4 312368614247566050 94092634043914518 56931180983551578 147569095729808974) (.w4 120973485638095850 61617308349826690 97187643149853449 291822882456798950)))) (.seq (.seq (.seq (.w4 97462830310951046 56931180983813730 147569095729808974 120551191568651242) (.w4 58623033265300138 36241782588776554 292669467651153230 210581433993732866)) (.seq (.w4 315609948919110050 97181651756188930 291822882464924678 74804167704250294) (.w4 57775730467997282 312233013777204838 94089700593443550 56931180983551578))) (.seq (.seq (.w4 147569095729808974 143206263586755562 315050490830198098 61582123977737858) (.w4 20478964757334731 135601495802053330 89158974973349730 255229340064876994)) (.seq (.w4 61575616905421050 180786213814732418 268744103266160614 315329431707787390) (.seq (.w4 180360591202913642 76781205625443318 57352281063622394 94084744037861998) (.w4 57775730467735130 147569095729808998 121114081392530410 312233013598560942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 19466582005588730 123076357560926210 66366889290177438 121814723716389470) (.w4 232430403765212374 200910553732291662 36240541096157962 69456293520940366)) (.seq (.w4 57352281068604286 9227473149562226 314203531708932726 313070854511462054) (.w4 314065233921647362 94089700627385698 56931180983551578 57775730625021518))) (.seq (.seq (.w4 147569095729808998 143206263586755562 312368687480771922 277754767599575802) (.w4 271701510302665154 314200263201726598 292671808453808102 76776000068065366)) (.seq (.w4 57352281095342006 94084744037861998 57775730467735130 147569095729808998) (.w4 225963570346791914 300405957757837662 312235741082091782 310406145123754718)))) (.seq (.seq (.seq (.w4 232435008108798691 122091147979200078 192323638453804694 263960248458092670) (.w4 254246054522587822 300413340851708642 315331896823447842 314065319759651498)) (.seq (.w4 67204270527810934 57352281068603386 94084744037861998 57775730467735130) (.w4 147569095729808998 312376328067421162 74526604598938978 219548038139818))) (.seq (.seq (.w4 11615264573822146 10634938290345682 291405295671254606 86492092321959378) (.w4 310398280820394878 196262106441911666 104507074948961742 184442158637844082)) (.seq (.w4 57775730586229014 147569095729808998 314061673234371562 224830729885885179) (.seq (.w4 63411144231685906 56789313934001994 179374432360273306 315363151580958054) (.w4 14429344324589125 915251313710890 211125560213674 46515168022168886)))))) (.seq (.seq (.seq (.seq (.w4 303510016625803854 182897980536587278 45114072507421778 131664333563172186) (.w4 180219845124627766 291822882388644854 123362032915384926 58057403249397210)) (.seq (.w4 120824961373767278 62848873004207450 191338553264768610 312370538506162274) (.w4 246223978966065923 49900250752418634 131805092652453926 192323698630926958))) (.seq (.seq (.w4 37648083611616286 41728847877309854 211121265639434 12174151488176130) (.w4 205547451793604946 254946284543216954 179938447403327578 182190234383619074)) (.seq (.w4 103515934092889462 121114081333544546 196405128674222766 225959666282466738) (.w4 57633764656878710 314065195111355830 194571345084353434 120687870337946942)))) (.seq (.seq (.seq (.w4 70446084733113362 146723077393287522 291822882246034214 65655788570479198) (.w4 191338553264244306 312370538506162274 74523112627604842 141514286940097694)) (.seq (.w4 6129466054217586 192323354891714570 182470588329431090 86488673582912506) (.w4 312376328008435298 225959666282468786 57633764656878710 104507074950272438))) (.seq (.seq (.w4 191338553265292914 139157874712842338 12179369758491829 182470583921349978) (.w4 50639217163441142 196682587822556989 138803497980466638 202592248021589414)) (.seq (.w4 215404651016297222 179797624066872386 56789313934005306 195417681333658230) (.seq (.w4 314065195111353778 194571345084353434 120687870337946942 267094101262011742) (.w4 179939684419438405 63411144231685478 196404793737676618 24612202))))))))
def a0 : List (Nat × Nat) := [(2231,109962035601427),(2238,557131354326615673175885938707),(2240,326703143439604465989448207061269376139283),(42,2676395710024815156549408893364036399746146316),(988,21925022517044873402785190180352541189001118375948),(359,37222562320829511701468023852267364368),(267,123317850061105151194947737),(1897,15167304729432997534149727725397893821339060595344099296649235),(187,19923388908903593066515)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 46376719823607337 156434469800482326 156570836046123314 158123380863992398) (.w4 160656728631218586 162767859678515686 191196600400024102 165160130695074074)) (.seq (.w4 166426742321516802 167693353948221670 168959948394926286 170367297509855402) (.w4 171774646625046674 173182000034812026 915186825762602 174866348608918362))) (.seq (.seq (.w4 175430569911456178 175012643861106878 84515454061315882 92962980173516290) (.w4 5422145204324938 11752076356812962 19775049491218518 179941887707906058)) (.seq (.w4 147990951669732358 190633435712655466 179796846782385526 72551994252789894) (.w4 195701479888455966 182190646691171762 175997784900309702 178249460153258906)))) (.seq (.seq (.seq (.w4 184302636737435142 63826600712410178 56929119411048682 184582539757815374) (.w4 124765327502021282 57915248229556870 139122703170868658 315327859658129578)) (.seq (.w4 57493181930081626 147569095729808990 80300269899027434 176599947916157558) (.w4 122654054901813289 279297817007948758 182753497883153814 34270306450342886))) (.seq (.seq (.w4 5840796892856334 180079184781050010 179797645542364154 36808370362191222) (.w4 182747652291203979 131800999473774938 291822882386547778 145737240592810331)) (.seq (.w4 139967669184299850 100982719291228247 39055239373848958 35539933280670998) (.seq (.w4 46376814365318650 57494354314728510 195423475245319774 184302636743070890) (.w4 195556498912643810 35819067440956438 42010151055196722 182471670717289546)))))) (.seq (.seq (.seq (.seq (.w4 104507074950271990 191338553265292914 270043738883297378 135322546129275265) (.w4 135179261682323238 312648422974620238 92678472986593646 176555353251843494)) (.seq (.w4 121245528883791262 72552814591549542 59887475811619958 63826604960843710) (.w4 120261916871951086 57352281057467366 80300360149303642 310963288122139254))) (.seq (.seq (.w4 194571345084353434 120687870337946942 121108287661741490 74523112503616174) (.w4 28362815246503054 92959690313761610 11751904711609766 192323354891714570)) (.seq (.w4 12173975406841674 315330011492584794 121250833208772842 86485104384221286) (.w4 121114081333544546 124769747160730978 57915248229556870 70441241190663846)))) (.seq (.seq (.seq (.w4 56937898283829014 147569095729808974 315367059824514026 74943578065145761) (.w4 224834225892690198 57493903418527498 56789313934001758 57915248200190238)) (.seq (.w4 179374432360273306 196545904994094438 12212728940402966 18929778475735341) (.w4 179797623919018358 12177535827738795 251291009784286586 135462274440304166))) (.seq (.seq (.w4 19774113203945642 42011413732196354 180783172907242570 142641784645160830) (.w4 182475776649269046 121250833206809594 57352281057468518 72974627598829322)) (.seq (.w4 184301743507180938 310963288192652722 120402688721095578 63826600665220774) (.seq (.w4 56789314158133998 179374432360273306 5392833168477542 295200672134267054) (.w4 5560065081281394 132086412924748054 121250846091317262 46660740537229414))))))) (.seq (.seq (.seq (.seq (.seq (.w4 263537520510304258 145174990751864338 179797619774659894 196267333239116858) (.w4 176031178282177970 144898373324054845 243127861687686338 121249755187189458)) (.seq (.w4 57493456670367846 186131322159564382 98029285109601402 124769751337731690) (.w4 57915248229556870 179374432360273306 312369009395699046 53276244570770862))) (.seq (.seq (.w4 122794281109357862 5425314810106922 6122576860348958 27515272061060406) (.w4 36248697471959050 179938447451292930 179797624067658754 57352281095345214)) (.seq (.w4 186131292201094538 98029285109601402 124769751337731690 57915248229556870) (.w4 179374432360273306 53309840619539814 45113784842260377 291822882349453198)))) (.seq (.seq (.seq (.w4 11725534541714866 53278148046684170 299143048663597926 120545354867477878) (.w4 20903204305964382 26390433052164442 124773316159800914 57915248229556870)) (.seq (.w4 184301730515195342 57352281095348958 179374432360273306 132470787926986086) (.w4 131942772096573438 53269309116452510 12174430817160566 56929119411832598))) (.seq (.seq (.w4 310963288300521038 196400932432972698 314061329707374002 194571327903959934) (.w4 120687870337946942 27799649393156866 130678505321994486 295760014526061018)) (.seq (.w4 46936448483394078 352683420353074 45107299441647814 9786772448939662) (.seq (.w4 12174430594998382 180219922498129242 182330903152366598 57494423000129638) (.w4 310400252225193566 196405128744735862 58057403249397210 70581678030915182)))))) (.seq (.seq (.seq (.seq (.w4 56937898283829014 147569095729808974 123225203847402474 47218162867741442) (.w4 13164532198212782 192323294751556286 145315869936389918 179797645542233154)) (.seq (.w4 131660090286182291 39450811309957222 39900162471167538 45106375788660022) (.w4 181904138018562246 180786441504363554 182330976049111350 121106358982478718))) (.seq (.seq (.w4 98030556381254826 120406889198716522 140248637390915238 315331815221823714) (.w4 56789313890223894 104507074950275758 191338553265292914 195417685682884706)) (.seq (.w4 19740059753190518 13167963872755722 131100958322131814 292100955750076066) (.w4 122232950456124906 184305213823451482 104507074950272434 59887475693651570)))) (.seq (.seq (.seq (.w4 56937898283829014 147569095729808974 123225203847402474 295339183766872834) (.w4 191617820843252214 231444386595802458 6123659188700378 137994720136332218)) (.seq (.w4 74219298034882 198797975328063498 182751826999051426 192318883800744094) (.w4 130819698179118098 315322714302648130 179797641247134786 291822882388907062))) (.seq (.seq (.w4 57352281095341818 186131322158781898 98029285109601402 124769751337731690) (.w4 57915248229556870 26390226900027046 194571310723572446 120687870337946942)) (.seq (.w4 315045275687297710 315085636446654410 182755928832806861 41738279750010270) (.seq (.w4 182466477933395970 103521328412955638 312370551277422178 124769777235856738) (.w4 315079241361203846 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1418,96805883203314117701223837542730839079228845712438172184953426412451202711564),(42,3367818170472494946006321882474660489085476878),(996,39881018555060376783059632931620642835),(2240,72541526624603296618373139),(2238,92389195596322466659208717305022447635)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194571345084359417 120687870337946942 53691362595873531 31881221236564166) (.w4 39060169949250974 142219576472440794 125893301953699790 101270237271886646)) (.seq (.w4 225957802275312762 289852707822179446 105486078369140194 196267900136918502) (.w4 196541652740934698 58057403252286086 147569095729809006 315079842476528618))) (.seq (.seq (.w4 243124176693825557 131664329275408542 291822882386940922 62245581377574006) (.w4 59218976922732178 295478522158579885 179936901234884766 5387657713751042)) (.seq (.w4 6122439383515294 192323354891714570 182470579784847406 121250833206678522) (.w4 103521955478052966 195417681274275426 104507169612959194 191338553265292914)))) (.seq (.seq (.seq (.w4 145068849223766114 39058692480501149 132650599770293094 100983170253655694) (.w4 145033780657856622 289289697916423598 109145592385571810 289852076579819010)) (.seq (.w4 69737579522754802 182326221764364054 109567169131906642 186131326453746494) (.w4 98029285109601402 124769751337731690 57915248229556870 196686629363582630))) (.seq (.seq (.w4 57352281057469150 179374432360273306 291822882508180838 182722068317807278) (.w4 180783172865295522 11052301755023686 291822882386547778 243405973800526587)) (.seq (.w4 2885610303201106 194435104416137218 137434592133322126 179797624066872386) (.seq (.w4 120545354709275706 310963288124495282 120402688721095578 291822882274215590) (.w4 122236511036184110 57493181986969534 147569095729808990 310406114899596266)))))) (.seq (.seq (.seq (.seq (.w4 299845695385605138 121952678076423630 186129093000629446 98029285109601402) (.w4 120406889198716522 279443188857112210 196686629494527770 62848821429734802)) (.seq (.w4 19783089717708386 182748910677459406 182471670553056602 314065195111355382) (.w4 194571345084353434 120687870337946942 145037800998735899 121249626212474538))) (.seq (.seq (.w4 56789313926793210 196686629494527438 225959666282465122 195556498912643810) (.w4 57493181895215330 315041213717349982 120832756739940102 58057403249397210)) (.seq (.w4 147569095729809006 184301704675791850 312370551336280798 268461257072943206) (.w4 63832880103099714 115062369552633206 57352281065852246 196682373048895306)))) (.seq (.seq (.seq (.w4 58057403249399246 312368885036942958 184302636743070890 194571336494156514) (.w4 120687870337946942 122936503806825910 123075515565804934 65234001544940958)) (.seq (.w4 196684335909509314 19777304526263422 64533061724898234 122935203398879150) (.w4 162625915178652162 162904224891476270 310963288074294278 120402688721095578))) (.seq (.seq (.w4 27520705290110630 160375279291138610 157982664812597690 155449325595726202) (.w4 153197444175040814 151227067796754678 149397416021790906 208647847078072454)) (.seq (.w4 123357699181707290 179515178398190954 148975164939636838 42010151013259518) (.seq (.w4 179655082638642542 315324372174046850 184302636743070890 195556498912643810) (.w4 70444599886156802 314061707664492178 194571327903958778 120687870337946942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 312375761132266102 140675896507666571 148971557018079098 163897234270783442) (.w4 165582691052361014 168256780642882166 171071612016726718 173604968413991694)) (.seq (.w4 175856841244480342 178108714074837910 179093915149603794 124342801655075566) (.w4 274656314795168742 46381796474950686 182329696374686978 72552178916329606))) (.seq (.seq (.w4 169805773380453970 178390322188063802 121247152307637598 196686736737244954) (.w4 225959666282465122 195556498912643810 62845814827978130 174453589420213858)) (.seq (.w4 167835427178747006 46937045618459650 182748910677460414 315041213443151194) (.w4 195417689923460870 312370551336277110 182471670831849574 314065195111355382)))) (.seq (.seq (.seq (.w4 194571345084353434 120687870337946942 137855932769406867 115061690927353682) (.w4 184302636743070890 195556498912643810 42010151055199634 180777791450321994)) (.seq (.w4 310963288177054786 137713399788800922 213853055370597934 196686629363582630) (.w4 57352281057469150 179374432360273306 291822882508180838 125470852210205358))) (.seq (.seq (.w4 57494818291649742 57915248235710046 184302636753556918 232851005607808247) (.w4 116745502795563954 113372587541073378 292391158060620914 16256758436138826)) (.seq (.w4 27515272086356922 36104742817300490 182471670553056602 65656231068374006) (.seq (.w4 120406914967733842 208084076702795430 66504465647474222 98030556381254826) (.w4 122236476547335786 57352281057466302 279443897424355958 124767470950092142)))))) (.seq (.seq (.seq (.seq (.w4 57915248229556870 179374432360273306 314061329706585446 291828714897476962) (.w4 13159550031794067 282253299946685286 36522755003850514 144611959308357394)) (.seq (.w4 71846833680882998 59181941474135474 196264524489362806 184442158645843414) (.w4 57633764656879894 213853055358670262 310398280820393722 315326034444755706))) (.seq (.seq (.w4 104507074950270314 191338553265292914 195417685682884706 121108287661741174) (.w4 41734241532093102 11475622365560834 315041209265754062 120832756739938074)) (.seq (.w4 291822882386547778 62848821343363702 184299419694204514 314065195111355826) (.w4 194571345084353434 120687870337946942 129972447301509891 10203955505860182)))) (.seq (.seq (.seq (.w4 104507074950267202 59181941415937650 122236511036184110 224971935358719934) (.w4 291822882510014306 69463423108320622 63411861431715426 184442158636795474)) (.seq (.w4 57775730586229014 147569095729808998 314061673234371562 146297995950719431) (.w4 15978156790059038 104507074950272434 59181941415937650 196686629494529798))) (.seq (.seq (.w4 100277378355236242 121254878959966458 310398319534219366 315324092912830390) (.w4 186127061422245642 98029285109601402 191338553265030762 195558423171240034)) (.seq (.w4 10207420364333790 184304646630871050 194579162131014402 312372329477903678) (.seq (.w4 50315083399794022 56230203656176810 45111882082485466 142219576475583510) (.w4 293441494 0 0 0))))))))
def a2 : List (Nat × Nat) := [(359,2832475063126265359277470912605095701332344851),(420,120900256586208286841356424),(829,7849923941599877374010824913764478),(2240,89070710693907),(113,729669461028118547),(2238,23021327157812114187735755920244863462065425367059)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15978053876125493 66502193636510498 279440633293248046 179797709911693246) (.w4 56789313924695990 225959666282468786 57633764656878710 104507074950272438)) (.seq (.w4 59181941415937650 62848872953353674 191338553264768610 310400213669187682) (.w4 315331875611807094 9781566945793983 254953378831769702 291822882340408938))) (.seq (.seq (.w4 57352281095348910 194571336494156514 120687870337946942 314061329735029882) (.w4 254953378824037122 199777146163629750 103521955637038454 57775730467997282)) (.seq (.w4 147569095729808998 225959666221519850 213856963957560438 45115158075777794) (.w4 9222270830740050 129101076823740074 80053352238612742 291823139925724833)))) (.seq (.seq (.seq (.w4 315076539827654547 179933048548819097 13265624167027714 20483487418486142) (.w4 30901029322165938 131945443343928626 125048524760354382 105490416288075098)) (.seq (.w4 315044688131858478 6122576834658694 492587677319730 42011426655764490) (.w4 179516234990687306 179797624067658754 123362406567316874 58057403249397210))) (.seq (.seq (.w4 199783214941668974 196260233601026274 57352281057465814 179374432360273306) (.w4 291822882508180838 213854893669950126 140289675919696642 140248925096578657)) (.seq (.w4 315331927051280486 117026048860329918 26532960483248658 49190026415769078) (.seq (.w4 123503324572486570 39062725447717918 80012550048908846 93384879162330250) (.w4 195701441220905902 225959666282466738 57633764656878710 59181941474137526)))))) (.seq (.seq (.seq (.seq (.w4 41166808596288970 634463357306166 124483414446376114 251290455513042342) (.w4 62848761221548266 10625854370416226 121108287380196726 128854076334613166)) (.seq (.w4 6127572058317570 192323354891714570 124769270417658898 58057403252286086) (.w4 147569095729809006 199817548910498794 66783406480102965 199780839739559514))) (.seq (.seq (.w4 5707537054498970 129412052595181802 291822882386940922 62848821343363702) (.w4 120543409029056922 184302636743070890 195556498912643810 6126360877540098)) (.seq (.w4 182748910677459278 179797709967398234 104507169612959194 191338553265292914) (.w4 199815732193988706 39062725578261641 208119359837767214 34525484459952353)))) (.seq (.seq (.seq (.w4 37789349248832882 132654697182594622 225113622051100442 179655202792865922) (.w4 120544508600722094 59183788379935862 57493181879227850 291822882508179038)) (.seq (.w4 35817748899108798 42010151049823202 182471670717289546 314065195111355382) (.w4 194571345084353434 120687870337946942 254954693091755014 312375761132261330))) (.seq (.seq (.w4 98025410892204926 191338553265030762 184440161591169122 140254491537250582) (.w4 110269121490092159 72412923231276826 28361810226123966 19076022350712198)) (.seq (.w4 105203091571411078 112945057796525406 59889764957620702 195698778423625362) (.seq (.w4 303362506154119234 184302636743070890 195556498912643810 46235424056088010) (.w4 45107780378755226 10772944095741238 121249626163973474 251290455620788326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 199783214833666282 57352281057469046 352030719550126 180783173035426986) (.w4 310963288177054786 57915248229556958 179374432360273306 288975341618269542)) (.seq (.w4 31459104419022918 59604669337764746 184578949050337294 62846957326768062) (.w4 58057403249396666 315045336679646830 312369705246066922 184442158866440822))) (.seq (.seq (.w4 57775730586229014 196405154513880678 57352281095348958 179374432360273306) (.w4 289048522437365094 126174364677639345 115053478884478342 352447275928494)) (.seq (.w4 180783173035426986 105627292666631234 225959666282466442 57633764656878710) (.w4 58057403249399222 315044155563640430 195416852422789354 196686629363582630)))) (.seq (.seq (.seq (.w4 291822882508179194 57494564717535918 147569095729808990 314061677529338858) (.w4 199783214833672214 296187745910693911 136028870679005266 315044155750023758)) (.seq (.w4 105626932004456926 108159970385529438 72974120784562214 196405137333884030) (.w4 225959666282468818 57633764656878710 104507074950272438 59181941415937650))) (.seq (.seq (.w4 291822882402276810 80298405812834194 310402627467542654 57352281057469150) (.w4 179374432360273306 105034171765165414 136451083146430554 186832303726336854)) (.seq (.w4 205550947997127874 146305920168434766 4435681396072470 73397900957649790) (.seq (.w4 195416229574805074 184442158766953914 57775730586229014 59181941544126054) (.w4 57493181879227850 291822882508179038 42010151055205038 182471670717289546)))))) (.seq (.seq (.seq (.seq (.w4 314065195111355382 194571345084353434 120687870337946942 289045713609622786) (.w4 46377351184979473 291822882332936426 57352281095348854 184442158766822858)) (.seq (.w4 57775730586229014 147569095729808998 314061673234371562 74526604590288786) (.w4 142501021316615326 57493903541478006 58057403249395294 225959666282464878))) (.seq (.seq (.w4 57633764656878710 179374432360273306 140254491547733350 74523281155198759) (.w4 312376328086162762 57352281110808986 58057403252286086 147569095729809006)) (.seq (.w4 126175438357861354 75230275768063531 105203911900862006 72974120784562214) (.w4 104507074950272466 59181941415937650 121254818951665098 62848873004212326)))) (.seq (.seq (.seq (.w4 191338553264768610 312370538506162274 74526588326289379 117870934562506834) (.w4 267619616341693994 205550952355271878 28925718065255954 34551218862493094)) (.seq (.w4 37938054097472858 10775237691770074 45107471158023962 103516118672544762) (.w4 56789313934003202 195701441232439322 184442158766953934 57775730586229014))) (.seq (.seq (.w4 59181941544126054 57493181879227850 291822882508179038 34977545990382254) (.w4 352202356360502 41728667484619946 182471670717289546 314065195111355382)) (.seq (.w4 194571345084353434 120687870337946942 141513818912757295 186974230788506422) (.seq (.w4 303367982056017354 145882075581847250 129975423454218474 121250846091316906) (.w4 62848821519655014 57352281095342490 208125050818598346 0))))))))
def a3 : List (Nat × Nat) := [(1519,89070979129363),(113,4868087824042287716499671822491667),(259,703197095033093798015285747724),(996,89070173167635),(568,9087150928327663274479812024197184),(2238,9087150928327663220434967228309568),(31,7084279387167017140243),(969,8264871007882549084179),(1419,594260185702741656002695127059),(1478,198306702564990483023926983167694167867234832917330296114724208659)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57915248229553945 184302636743070890 194571336494156514 120687870337946942) (.w4 213860236722640310 22026831239417746 138135178449853054 303363506697867090)) (.seq (.w4 304489754462066194 208081482673491766 353276098183798 182472022895690922) (.w4 120544817838363638 225959666282468814 57633764656878710 104507074950272438))) (.seq (.seq (.w4 59181941415937650 62848872953353674 191338553264768610 310400213669187682) (.w4 315331875611807094 208121077921552318 34270641679041493 46655905466482694)) (.seq (.w4 105033875162209734 74981704479606874 56930554050973461 57915248200189518) (.w4 196260233601029586 57352281057465814 179374432360273306 312375761132260710)))) (.seq (.seq (.seq (.w4 314061668959586538 200025452347854738 287316542534125638 186831302931841614) (.w4 272822909091779778 126038201340597970 194155034139103262 145318030249099530)) (.seq (.w4 142359927406530370 179797619774658330 103515062055539770 195701441220905902) (.w4 184442158698796494 57775730586229014 310963288191731302 59885568728304538))) (.seq (.seq (.w4 314061707664492178 194571327903958778 120687870337946942 312375761132266102) (.w4 180781583926502146 140811613128136475 205555401979008198 28925718039043150)) (.seq (.w4 179934036361022886 121954520647930882 186131322073188762 98029285109601402) (.seq (.w4 124769751337731690 213856615827836254 125047176340639066 105486078446081290) (.w4 196267900136918502 196541652740934698 104507169612961562 191338553265292914)))))) (.seq (.seq (.seq (.seq (.w4 19777300215435362 10767094331670702 121249626163973474 136489712125288550) (.w4 4442055003934781 196261586750869286 225959666282468814 57633764656878710)) (.seq (.w4 208082835672077750 104507169612964470 57494607679129202 147569095729808990) (.w4 200027320481944554 28925497714902890 180219844963408606 39055899886198886))) (.seq (.seq (.w4 291823114270867586 66786042658655698 227361698306657886 186127967879103538) (.w4 98029285109601402 315328310570845802 289852707836598206 312368773341580634)) (.seq (.w4 109145188718810378 310398989553044406 57352281100981706 6123337215186386) (.w4 192323354891714570 124769270417658898 58057403252286086 147569095729809006)))) (.seq (.seq (.seq (.w4 227397698581631978 291823225825201781 131378731115519539 291826120877739306) (.w4 289853137401881346 310968953265260786 57915248229556958 194571327903960106)) (.seq (.w4 120687870337946942 137016769052318015 42010151223234342 179797709978145866) (.w4 184442158766820222 57775730586229014 310963288191731302 59885568728304538))) (.seq (.seq (.w4 314061707664492178 194571327903958778 120687870337946942 312375761132266102) (.w4 227402947087634322 131804297838268445 289855795920047718 310405436376156402)) (.seq (.w4 195415752834092074 58057403252286086 147569095729809006 213860236542546922) (.seq (.w4 199499531359719314 159812273635787342 162204888249471442 190915400300433934) (.w4 251432571834405438 170790137040016062 173464222335570698 157983158733312850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156857293185291122 155590694443750290 153901878941651902 153058076780729298) (.w4 152635258747687218 110132442710083666 186833429012481274 183175422514238658)) (.seq (.w4 272827951376831578 198797975370932654 175014774322699342 304350687715987466) (.w4 263113074699865918 151649284545648410 213856568668524742 178386572579906306))) (.seq (.seq (.w4 169804940277255642 196543667316660502 184583179722364366 184301709041144954) (.w4 182469832584664534 182190234384012282 149960383286938998 148271481754161306)) (.seq (.w4 147709472397398126 154183401157367082 62848821519651830 57494564773497726) (.w4 110410799499249246 72975576778344018 57775730468521586 147569095729808998)))) (.seq (.seq (.seq (.w4 261816498118661098 10629608141948258 123077684512886302 117869817852790054) (.w4 254952027051068930 291822882387071998 71849647044758898 57775730467997282)) (.seq (.w4 123644779382638182 196405154504838574 42010151022429494 24137752710808766) (.w4 124769360481288206 57915248229556870 179374432360273306 179797709967396198))) (.seq (.seq (.w4 306183900073853647 5419808520343042 131942037432108086 45107698628759094) (.w4 121250846091314182 257200609969250406 57493130448932238 352030595679838)) (.seq (.w4 310963288179803306 57070797519919190 123639616592480878 57915248229551550) (.seq (.w4 179374432360273306 179797709967396198 89865204124456282 254954285976717286) (.w4 145874451812778138 6131703737028266 124769360481157130 182471825361150598)))))) (.seq (.seq (.seq (.seq (.w4 121250833206678522 103521955478052966 56789313953138682 94084778398649242) (.w4 57775730467735130 123644779258512998 314059431388583258 57352281055890878)) (.seq (.w4 179374432294475162 214837190386095422 45107698892342326 304908878790466670) (.w4 127586588619512266 315330544102741114 291822882386547778 98033193432195702))) (.seq (.seq (.w4 225959545903711850 314059431388581306 57352281055890878 179374432294475162) (.w4 90708138700936510 46937367675740670 45107698644353034 145879983729214038)) (.seq (.w4 310968008294862390 291822882386547778 57352281085911726 194571345084353434) (.w4 120687870337946942 123221540296270558 213895270772050394 214839570693688177)))) (.seq (.seq (.seq (.w4 308285470433025154 43707191464630902 2182073405605122 230042513764451338) (.w4 213854507223686478 179797710092701038 121114081551912310 57494238354416302)) (.seq (.w4 56789313953138270 98025402302007922 191338553265030762 314059388366426210) (.w4 123782394347721738 110691985874062766 113367579546950226 55103187099130994))) (.seq (.seq (.w4 213006959689933310 36241279829214502 121113514457371646 116462464281813678) (.w4 57633764656875298 314059431388584214 122232258889320138 185994063705606266)) (.seq (.w4 42010151055201442 219208127959864394 93944015139703410 123782394190169682) (.seq (.w4 194571345084353434 120687870337946942 192323264828216338 272822432299128767) (.w4 181769746 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1984,18635573293821679204215264696972246459613754581004),(532,1213256805145107219785025101965),(31,1094414560672545279163059486879),(2231,10872823827),(179,12053414741822824223738128313194872640148026390095825971044371),(2240,39880754814404840895772690301468401683),(1519,326707463775391720857462479390479644745747),(1386,1617788522101210879853446227333591444520758146567490242719858943590430)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 213855065384097193 121252035812464078 103521955478052966 56789313953138682) (.w4 98025402302007922 123644779143825002 123788205341744270 194571327903958730)) (.seq (.w4 191338089492319590 184442157709370114 254107214427821494 216105551015512634) (.w4 308286883673083342 36241279829215938 56937846991424886 97462903363274318))) (.seq (.seq (.w4 57493130270153870 268747857002563166 123785710066278750 213856568646893630) (.w4 57775730529736982 147569095729808998 314061213672870890 98030187024031054)) (.seq (.w4 191338553265030762 225957720655990882 203407382437367226 147281848155446102) (.w4 119143133792638002 179516733321052878 257200919189589366 57493130448932238)))) (.seq (.seq (.seq (.w4 196405154530920030 353276131344386 310963288179803306 57070797519919190) (.w4 123639616592480878 57915248229551550 179374432360273306 179797709967396198)) (.seq (.w4 25298940102645082 146161433131554453 179373779457213734 290028685420598254) (.w4 123081017501352477 289997787492587522 291822882512506946 93381666542002862))) (.seq (.seq (.w4 57352281054448838 310963206519983546 194571345084353434 120687870337946942) (.w4 88885308235121238 120269462272844406 9081594752730978 5985618930110058)) (.seq (.w4 21049104363622170 25266285568786494 291822882252850434 312370551513091466) (.seq (.w4 65655788570478518 213854339554812638 46936555848269826 182748910677459406) (.w4 94089700666707418 56931180983551578 104501362642716238 191338553265292914)))))) (.seq (.seq (.seq (.seq (.w4 180780986893930594 25303432772129858 25266831175913545 121252035812464078) (.w4 57352281095348326 94084744037861998 191338553264506458 123641566621667426)) (.seq (.w4 294177307254263230 36384263635015818 195136421272428886 291822882418262734) (.w4 57352281089706878 194571336494156514 120687870337946942 123644779258258142))) (.seq (.seq (.w4 310541212108950974 224832304863219286 56930554154258174 147569095729808974) (.w4 138243520144282602 90433313200212322 29626123938107134 179933155892727206)) (.seq (.w4 312375761132262402 57352281079482974 58057403249397166 147569095729809006) (.w4 132610670535578602 3448839533174526 121246761632072306 310400252447760486)))) (.seq (.seq (.seq (.w4 57352281079482974 22166341290757550 124769360481157130 57212660406231686) (.w4 56789313953138262 58057403075071418 147569095729809006 182471670650573802)) (.seq (.w4 43700096267523062 132645127991886455 291825081284101078 22131643313753530) (.w4 186970425485626770 126174755456617930 101548164743764150 312375761132265222))) (.seq (.seq (.w4 98025410892204926 225963621827675754 34979259665946558 182748910677460278) (.w4 94089700666707418 56931180983551578 104501362642716238 191338553265292914)) (.seq (.w4 180780986893930594 36245772491756610 72693284885333210 266353515806002422) (.seq (.w4 136026615865347582 312370706065071542 57352281110808758 225955796397394658) (.w4 46941585389194682 71672305877002 180781111451124898 137573164924998722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58057403249402486 147569095729809006 5383886573081578 131945146988430390) (.w4 180219845209819722 57494113975733622 147569095729808990 128004506015437802)) (.seq (.w4 79033632475652830 224410075197973110 117448996844013586 77761931468410006) (.w4 126171834884359418 90426247961706594 43707316047646534 78470682727089158))) (.seq (.seq (.w4 57775730467997282 213857509418403430 6123513288134138 124769360481157130) (.w4 57212660406231686 56789313953138262 58057403075071418 147569095729809006)) (.seq (.w4 182471670650573802 141484687216153590 5424099192668286 132088925313631286) (.w4 145876676830759750 6130406656905034 124769360481157130 179938447491539590)))) (.seq (.seq (.seq (.w4 310405436349813762 57494423022150318 56789313953138270 94084778398649242) (.w4 191338553264506458 314059388366426210 123784490249686458 251718551258634174)) (.seq (.w4 304909922685354242 312375761132266246 268747818286909010 98030556391219550) (.w4 191338553265030762 315501947622068322 22454387574375049 138557008647619914))) (.seq (.seq (.w4 182468715679256450 179797645542364154 122658229528499218 44830415703279955) (.w4 21891527964691914 305902253245009678 273948358118018362 315466771755507998)) (.seq (.w4 96905558484258142 43708398344407238 230042513688036362 195136421272427854) (.seq (.w4 179516235076410838 310405436295287798 71849646840816302 98025410892204754) (.w4 191338553265030762 314059388366426210 192321551176766474 272861331866455486)))))) (.seq (.seq (.seq (.seq (.w4 122937033195456629 90426247961710198 124201110500343962 222580261409984338) (.w4 279437382230939650 291822882386940922 76781772561785518 57494422997109342)) (.seq (.w4 56789313933215326 184583205424669406 58057403249399246 147569095729809006) (.w4 278561467504202730 74385846618359650 137575359570053318 42010151017191606))) (.seq (.seq (.w4 184586705824453706 179797709972117590 121958566611586422 57493082983309942) (.w4 56789313953138270 94084778398649242 191338553264506458 314059388366426210)) (.seq (.w4 123784490249686458 300270275564181687 272826413849321822 93388856492758974) (.w4 57775730467997282 147569095729808998 225959545962435562 136979287933652410)))) (.seq (.seq (.seq (.w4 291823054139621646 140810633875594827 1477909098464054 291824681977970958) (.w4 57352281079489198 179374432360273306 299701152748637542 3733475752347414)) (.seq (.w4 116467064227168538 184582891987733590 352030584542650 180781111451124906) (.w4 279440152369763394 187119478161608138 291822882315507410 312369954336350942))) (.seq (.seq (.w4 310398800511305314 57212660406231686 56789313953138262 58057403075071418) (.w4 147569095729809006 315499598220301290 119697906125577653 9222160279871814)) (.seq (.w4 43708617422212618 111115801253839878 184582891894544662 353276125058490) (.seq (.w4 41728667484619946 104507074950272074 182471670592112242 126179686147232758) (.w4 187119478161608138 57212660406228690 173246038 0))))))))
def a5 : List (Nat × Nat) := [(1386,2098810481892991122),(156,451937189424284909615551017935474533179411),(1519,72542670349726123863678995),(1938,7084333436411201306643),(1581,25944441917139281232107405067391134356995961937937),(1321,37460674098019681486959671345353491487536654265603440684416847310252649331396437250078450570200596499)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 56789313953141925 291822882315505082 312369954336350942 194571327903960510) (.w4 120687870337946942 128148275761288359 314065177884562598 182748910677459118)) (.seq (.w4 58057403249397210 179797709967394414 186973543848940890 312369954414990534) (.w4 57070797519919190 123639616592480878 57352281095343550 179374432360273306))) (.seq (.seq (.w4 101586187948068198 45107698624824613 9503810408514570 186028681039777750) (.w4 185988479969332793 198795552834657866 312375761132265222 314057455517633406)) (.seq (.w4 46941946176149438 124769360481157130 57212660406231686 56789313953138262) (.w4 58057403075071418 147569095729809006 182471670650573802 116709662290416630)))) (.seq (.seq (.seq (.w4 256215395827654418 66502279368085570 293512230416490494 142497194447798378) (.w4 124766882365116466 291824853813240454 57352281065857710 104499318176156270)) (.seq (.w4 57212660256015986 57633764656875094 179374432360273306 123644779382639974) (.w4 255195350852111806 214844763305478026 103095937674844530 121250833208776702))) (.seq (.seq (.w4 312370551513096294 57494423006283910 56789313953138270 194571319313762930) (.w4 120687870337946942 36384414148529598 186029359621279274 256925620360518777)) (.seq (.w4 291822882334903122 123786676387777978 294495253881331347 187675848264456242) (.seq (.w4 275359490985497766 310400230950378398 58338848162647410 94084744037861194) (.w4 300553107676005978 294360512147036618 97461821025353834 313074320323577442)))))) (.seq (.seq (.seq (.seq (.w4 291825708598362394 195142111992286762 98027433978694470 191338553265030762) (.w4 275391763440799842 185007874558074873 101967108685892814 275356712087397006)) (.seq (.w4 56937846991424886 125893237525382734 232294244900348254 96904287226241198) (.w4 195138036019037194 57775730625022790 57352281089705574 179374432360273306))) (.seq (.seq (.w4 123782394429771110 298439490006982291 256920079633029118 257201945417023942) (.w4 233553876995350162 36390048869190338 263960179750806186 268744189105480030)) (.seq (.w4 182190165666630470 121113514457371710 67203883762000558 57494238324917962) (.w4 57633764656875102 179374432360273306 225959546142526822 101583808538545594)))) (.seq (.seq (.seq (.w4 279442063738740677 312375761132262522 98025410892204926 191338553265030762) (.w4 314059388366426210 251711134937817031 89448228278573662 268747216947841730)) (.seq (.w4 219207801716933642 291822882485636650 103514542542627446 93944023729900242) (.w4 57212660254967378 57633764656875094 179374432360273306 225959546142526822))) (.seq (.seq (.w4 101548624166456762 129839079984499395 112943863860497186 296323084536187834) (.w4 184442111628875178 128009917694545982 291825708402150082 57493383850435190)) (.seq (.w4 57915248229549662 194571336494156514 120687870337946942 213889571267224286) (.seq (.w4 37934678199836417 36950164258226218 145315264400527010 310965435753500210) (.w4 182472143166576078 121250906220729326 57494423232520294 57915248229549662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194571336494156514 120687870337946942 225959554608079582 180886880418467258) (.w4 35114821568103850 70383808480010 122934361440059570 200766328723148166)) (.seq (.w4 79033215845861486 180219845010852362 121250910515565574 312370551513091466) (.w4 188944452608133254 93947945163363586 59608925588620882 191338553264768610))) (.seq (.seq (.w4 1481426729242722 291828766492397098 187430923525751862 126174755600933365) (.w4 29629469772810830 70547028770970 121814723852831226 76359645952937310)) (.seq (.w4 187396151405904470 9077613131408066 180219845156086106 310400252428619126) (.w4 74803794066475142 127579660676433506 180500203334738654 188945809791591086)))) (.seq (.seq (.seq (.w4 123643555206337794 194571310723566190 120687870337946942 123081321431403950) (.w4 64672726604783590 230320045953327606 98730507142505010 36947363874932306)) (.seq (.w4 99855350547680078 121254818851129270 21043946095452262 312371230115434298) (.w4 194571327903959034 120687870337946942 209391782688263722 245519570062478497))) (.seq (.seq (.w4 209353024918594118 182331134975216406 71849522471570806 225955787807198374) (.w4 180500203334733306 185849812815258286 56789313953140154 179374432360273306)) (.seq (.w4 276065917621210470 121247186820335590 71856020598104166 191338553264768610) (.seq (.w4 123641566621667426 44690725135291402 179516235053995722 180782812257653750) (.w4 24844428633146946 143907734759481354 103096642049346286 120122605531499894)))))) (.seq (.seq (.seq (.seq (.w4 194571327903959034 120687870337946942 274899286508374862 71426446505741738) (.w4 194012557015717342 352881002485086 47078122226515982 224128635908588846)) (.seq (.w4 3731572906468034 312235066533151002 121250906220467406 57493456686751846) (.w4 147569095729808990 36947432653919210 123647502391905834 213854635926293326))) (.seq (.seq (.w4 301782079519527946 123646789136221238 314061213679289370 50883578422199514) (.w4 311391114281815974 103521955637038454 191338553264768610 180499511917219938)) (.seq (.w4 23404585802340630 63828713980232610 312226421003066354 39626813809170786) (.w4 352571754874374 268176707886448642 194153285979542934 103098390103004638)))) (.seq (.seq (.seq (.w4 252136856296560438 101829291776875990 315182732783064514 180077638706335722) (.w4 121250910517924870 56937846832439398 57352281095341646 194571336494156514)) (.seq (.w4 120687870337946942 123644779258258142 195418431889184702 272687616565944670) (.w4 310402494419375530 104499335356550342 57775730468521586 147569095729808998))) (.seq (.seq (.w4 313184418647970794 290561720989980126 93388856492759270 191338553264768610) (.w4 225957720655990882 30478426082287683 290562073097995826 270856007511117734)) (.seq (.w4 99718469942842622 121114081551914146 93944023729900742 191338553264244306) (.seq (.w4 144048502433189986 315191189510095898 131808979477400398 145180252086540566) (.w4 287288664958769086 312235453031187298 126174781224325030 204707942))))))))
def a6 : List (Nat × Nat) := [(1460,7464520984052910121181294801313809),(1519,8855166791302079160339),(936,72543850941362785334435859),(1031,1008918473160114195),(1937,599230988507798144889291128851),(1924,8855423532765863845907),(1561,941216230507338664143782472468143502357167959054079788071603645337556189236584465)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 186413183616751717 270855943036540078 144050795961191246 272682777209807614) (.w4 121251872556125858 312370551513096294 57352281095343302 179374432360273306)) (.seq (.w4 225959546142526822 9504003689778618 122653410565885466 121389835442002658) (.w4 74523818017097834 285910159677789910 41732421305958402 187116068057712614))) (.seq (.seq (.w4 257201348588672190 124767002774280194 264805364769557362 196408654911840006) (.w4 182472121692525690 179797645542102014 310400252428619126 59604669514059122)) (.seq (.w4 109566000945892222 63403988756793338 104499318176155466 57211749722949234) (.w4 57633764656875094 179374432360273306 225959554732461414 123784490280488378)))) (.seq (.seq (.seq (.w4 209068625106474179 5386296031644542 92679447979956486 197953322604104738) (.w4 197673582910970866 9078725784177466 180219845124628954 109566984686343158)) (.seq (.w4 125893503760664162 94089700627383306 56931180983551578 123644779205428814) (.w4 194571336494156514 120687870337946942 80439289399152046 310405436295288766))) (.seq (.seq (.w4 186975261868101162 23997277266286023 45530057343043070 305897193746531750) (.w4 123077701757111710 92678455859285818 120966579496100238 119282836324554182)) (.seq (.w4 180360586852763886 312376328226803062 213852363808639582 230045009104408106) (.seq (.w4 186976442941905354 93944015139703410 225957815031105106 57633764656876986) (.w4 179374432360273306 66366712087547238 305898658537871730 121248316297517054)))))) (.seq (.seq (.seq (.seq (.w4 57500796785860710 268744760385406558 57070797519919190 225955770626804334) (.w4 194571336494156514 120687870337946942 123643868847874222 97364741904602306)) (.seq (.w4 220895276966418273 294495262472079242 236937521086666230 291822882309740342) (.w4 312370551513091466 74805134073989254 268745322911434338 57070797519919190))) (.seq (.seq (.w4 225955770626804334 194571336494156514 120687870337946942 123643868847874222) (.w4 97364741904602306 277747570097332213 101972090931583986 294352759981935310)) (.seq (.w4 219206839536132778 291822882393230890 57493383850435190 56789313953138270) (.w4 98025402302007922 191338553265030762 314059388366426210 213854386895131658)))) (.seq (.seq (.seq (.w4 90144531506499006 48488091400734562 26952876255806262 141371767025501690) (.w4 189508815674998910 146441207182724578 80440986069830686 291822882387072002)) (.seq (.w4 71849127353716082 105488745626930662 57494607871807302 104507075123152478) (.w4 191338553265292914 140143037131329634 136027242843145137 80153850165658398))) (.seq (.seq (.w4 242707899801472426 256215864150394854 293517182454796354 54680789998698602) (.w4 27514782447632846 182747695240511498 124767002744524614 184445968401636710)) (.seq (.w4 182472138808828254 121957939387503606 61159971483099766 57352281065851946) (.seq (.w4 98025428072598426 191338553265030762 314059388366426210 123644779258516490) (.w4 196156651998091198 88881868061874017 201363883128461542 294355186440674401))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105908574389871274 310402236648071510 115055746512790190 93944023729899598) (.w4 191338553264244306 314059388366426210 123785147326470422 118580169935001030)) (.seq (.w4 129839079984500007 9501809919331106 118434945381368090 310965435591363722) (.w4 300549371173082238 291825167315832374 109566254541906550 58057403013203554))) (.seq (.seq (.w4 57633764656875118 179374432360273306 123644779382639974 293371637945046974) (.w4 196405120232267802 103521955548042674 57775730467997282 147569095729808998)) (.seq (.w4 289189938530030570 125188450576960533 298575472880552983 140951276859105234) (.w4 277043775292515010 293226859786993934 188946475572208298 300835716645852406)))) (.seq (.seq (.seq (.w4 96062280325076990 143347108519414606 196122120551206442 291822882418265574) (.w4 103514542542627446 93944023729900586 58057403012679250 57633764656875118)) (.seq (.w4 179374432360273306 225959546142526822 121674419018894778 121536186438851298) (.w4 72974627596739190 37653250341013106 56789313926800046 179374432360273306))) (.seq (.seq (.w4 121570911294524774 232008122588143645 90426247961709950 205551033907348206) (.w4 291824746243883294 56789314156569206 225959992619239606 46937711209417442)) (.seq (.w4 192323354891714570 124769270417658898 57915248229556870 125893456578546486) (.seq (.w4 57352281093243954 179374432360273306 302376209742630246 119805010880963294) (.w4 45109133373541874 121253195389011942 120128979103981670 57352281065850570)))))) (.seq (.seq (.seq (.seq (.w4 179374432360273306 192321577028619622 77728264254063618 90426247961709950) (.w4 182334244652256654 99433430258229878 195138491220166242 57775730529736982)) (.seq (.w4 42010151055197798 182748902087263422 179797709967398234 58057403249397210) (.w4 147569095729809006 126321123648541674 213859519288377610 224832012964569822))) (.seq (.seq (.w4 46374456377544082 117449250230573694 249880997685169398 66782070794421046) (.w4 180360591215629522 225959992594997878 36100924606057186 353276141699854)) (.seq (.w4 180783173035426986 310963288177054786 100980915328060314 37791857586802130) (.w4 184438228742376254 26397506856223962 9362897743842846 65663571196841482)))) (.seq (.seq (.seq (.w4 191338553264244306 121249029319626850 196155097333309542 267621570471204781) (.w4 71144177015261714 291822882458635798 71848354259602802 191338553264768610)) (.seq (.w4 192321460939067490 314062231749329922 74383471372441847 224831863615981766) (.w4 78470622478278686 195415752834091786 98027433978697130 54677946651313770))) (.seq (.seq (.w4 71672305877002 180783173035426978 310963288177054786 127158088162151322) (.w4 126452919020225582 56930317932894142 147569095729808974 291822882331497450)) (.seq (.w4 311525811896951518 128707965828271598 127297941065893318 224833860753754050) (.seq (.w4 37648083559847366 72835509260717574 291822882387072002 111817938209022638) (.w4 67864146 0 0 0))))))))
def a7 : List (Nat × Nat) := [(718,6110752675416363740864316794409073196799885404),(1430,25512912539821855634899482616378137707107613765612144384270474),(841,149916136770212030999699629),(773,1228109365459637175721183944877),(1519,89066884931603),(517,37461166427206896342020635348659422917387680670873833415690511485880790921318643965347351592820121619)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195558131014239821 98030556391216570 52847766597207658 192323354891714570) (.w4 124769270417658898 57915248229556870 125893456578546486 57352281093243954)) (.seq (.w4 179374432360273306 56225960357072230 101302333739049362 53695103576115785) (.w4 49329990871226010 303647270899355026 302656640874780282 101264417570489482))) (.seq (.seq (.w4 182053168965551678 93388856475454838 314057455517633878 225959992642573322) (.w4 57633764656876986 41166782692525058 42010151062406454 182748919267656746)) (.seq (.w4 179797709967398234 58057403249397210 147569095729809006 37791857584051178) (.w4 26637661088716734 89865101952746918 180218109872114194 83390480523039750)))) (.seq (.seq (.seq (.w4 126033880666415430 273948126092893587 257200171680079250 205553756815296486) (.w4 291822882386413118 61154104531946890 124485699435431930 195701110589822910)) (.seq (.w4 352339833324302 180783173035426986 310963288177054786 125891450766953370) (.w4 294502667016539566 101262652356502238 123644779271889582 195415761424288482))) (.seq (.seq (.w4 191338553264768610 83425829324132450 45529769383757305 89865089077153718) (.w4 137750572760893970 92962890222995617 122092182841657458 71149756302697146)) (.seq (.w4 121108330590702966 78463999540404910 57352281065850570 72974120784562190) (.seq (.w4 195701441292083934 57915248229556870 179374432360273306 310399238659312998) (.w4 90714655074591419 83390928501678778 56930317913751838 54683040544785998)))))) (.seq (.seq (.seq (.seq (.w4 192323354891714570 124769270417658898 57915248229556870 195142060378883938) (.w4 57775730529736982 147569095729808998 40851601949397994 56231517877245298)) (.seq (.w4 128148352958137562 291822882386416618 312370551513091466 36102964776870622) (.w4 92646231861298226 193444350096248210 205553993226983478 121954516352828634))) (.seq (.seq (.w4 41728667737328222 120260679912063758 66500582988122018 119847443967577462) (.w4 37789263499955698 37512048975875534 291819489234321426 57494929864987702)) (.seq (.w4 213854412739642974 120969650197564250 41166074088459070 42010151013254114) (.w4 182471670717289546 104507074950271990 225959992580572786 57633764656876986)))) (.seq (.seq (.seq (.w4 179374432360273306 141477862624922982 267197524094945670 309838062540882990) (.w4 40890418723491438 124344691430072830 88740765295905090 123218761396717410)) (.seq (.w4 291822882388644870 57493903541478006 56789313926792798 195136326671337758) (.w4 57775730529736982 52846984893105766 54676872894153698 634463345508362))) (.seq (.seq (.w4 180783173035426994 310963288177054786 194571345084353434 120687870337946942) (.w4 101302333481750010 291819497793851029 127438094323717383 23403387663095046)) (.seq (.w4 40885720191272322 39062820121155158 180360569725846778 36105034951889910) (.seq (.w4 143063116788439239 294495142281156806 57352281107402098 195419635613109334) (.w4 71672305096122 42150892817286306 37789293376373126 312376439800530786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98027433978697130 10066679693510250 46942225293837530 192323354891714570) (.w4 124769270417658898 57915248229556870 179374432360273306 10348558395837798)) (.seq (.w4 195733752358314086 201185792280561101 277892349109800866 102251499782213602) (.w4 205551283075878350 10067083407459902 310405436351906086 57352281079489198))) (.seq (.seq (.w4 225959992642573322 57633764656876986 46937208693654530 634463345508362) (.w4 180783173035426994 310963288177054786 194571345084353434 120687870337946942)) (.seq (.w4 101266401785351674 51973291093465022 267618473794274682 193168101943353342) (.w4 225111332799453458 120969843512118842 125890836626871558 310400252428620786)))) (.seq (.seq (.seq (.w4 36102964776870622 34974878618294206 42010151055197330 182748902087263422) (.w4 179797709967398234 58057403249397210 147569095729809006 199322559298343914)) (.seq (.w4 199393558290171970 5982758616241813 130816871982891070 128846319615153698) (.w4 121250824650297014 76781772561785518 65655788570478238 123647467792565842))) (.seq (.seq (.w4 19774890571793410 42010151026623798 182471670717289546 104507074950271990) (.w4 191338553265292914 101264305973170274 291825708316950802 100283614724391083)) (.seq (.w4 137997048063265930 184438211561981770 58057403249398910 57775730596316782) (.seq (.w4 147569095729808998 310399238656955370 130255124891997627 90426248151894610) (.w4 57494113975733622 184582844825142878 57915248229556870 195142060346510766)))))) (.seq (.seq (.seq (.seq (.w4 57633764656879894 179374432360273306 288204664412638566 181903313233974933) (.w4 227787380895187482 71144176920231998 179519460582299066 71848354081475958)) (.seq (.w4 195423586854307426 19774890571793410 42010151015351606 182471670717289546) (.w4 104507074950271990 10065820700313202 5983372898932670 123644779271889582))) (.seq (.seq (.w4 194571336494156514 120687870337946942 92959716067942399 90426248147574510) (.w4 120122296293854582 124491892723222114 310965113542481854 123217438488202138)) (.seq (.w4 225959992817551202 57633764656876986 179374432360273306 278634515204476262) (.w4 2189503629296933 278595830393406038 5990137316445018 225959992708637358)))) (.seq (.seq (.seq (.w4 57633764656876986 353276125840386 180783173035426986 310963288177054786) (.w4 194571345084353434 120687870337946942 291825708316953406 88878492223570091)) (.seq (.w4 132508277452639922 312376328226803062 194571327903959646 120687870337946942) (.w4 147284549891034803 88743179179462750 126172857022746290 312376328067940522))) (.seq (.seq (.w4 57352281106090590 57915248229556870 98027433978697130 191338553265030762) (.w4 101264305973170274 291825708316950802 112944894845157547 146721539836152762)) (.seq (.w4 10062913235127918 56930317931061350 184443004984952398 58057403249398910) (.seq (.w4 123644779271882350 194571336494156514 120687870337946942 213293840844819262) (.w4 90714547608552586 130015787717692842 0 0))))))))
def a8 : List (Nat × Nat) := [(156,777484682389387595714694299667),(1892,209827042853865321835742692194678587241515896688711968995306365079),(2222,36890154125264035240981876314219946003),(1345,864776900026572819),(719,72542965497647246135107603),(1416,129364397809718645776294028),(1979,42207857142186188286206993129567526931),(42,594271974500591006095006392337),(923,86401472897630025928821148708921848834335275523172188854206879919015060504595)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124487817038335597 213256446905615362 117027141006984278 127300547907226914) (.w4 115062429472593094 191338553264768610 88879406997901410 45115837860744774)) (.seq (.w4 31878520778690227 102247033260021370 182047907656175054 312370551495789942) (.w4 194571327903959034 120687870337946942 36102964829823710 237041082280515518))) (.seq (.seq (.w4 56510029441862162 127160360266827310 257201632000017454 126458717117153442) (.w4 312375761132263426 61152257696008326 56930317695387234 41171679105189454)) (.seq (.w4 37507822694762002 192323354891976722 124769270417658898 225959992631823290) (.w4 57633764656876986 57915248229556870 179374432360273306 314059628800314726)))) (.seq (.seq (.seq (.w4 79870759221699190 82264934086020626 296190546251155754 126174768294726830) (.w4 311952835683094090 88879763425789794 128567606278687882 291822882333851818)) (.seq (.w4 115055016587764342 56930553918588514 184442480998942286 225959992709682302) (.w4 57633764656876986 182748910677460278 179797709967398234 58057403249397210))) (.seq (.seq (.w4 147569095729809006 6019617968559082 89441734280945889 142922868745637002) (.w4 310405436191998238 184438228742375350 58057403249398910 189364320066799214)) (.seq (.w4 195142060577068990 57775730529736982 147569095729808998 296150900474581994) (.seq (.w4 89441734131654610 128564007096093834 120965900736728614 291822272339318022) (.w4 57493383850435190 184443004984952414 58057403249398910 123644779271882350)))))) (.seq (.seq (.seq (.seq (.w4 194571336494156514 120687870337946942 186692034543520575 120260186011147586) (.w4 56232810918249774 57352281063621682 225959992588569966 57633764656876986)) (.seq (.w4 194012552740537366 124769291890923498 57915248229556870 179516226402325494) (.w4 310405981725859274 10066688264834954 314059607252340686 56930317932894142))) (.seq (.seq (.w4 147569095729808974 291822882331497450 296151295593485746 145596155181730594) (.w4 142364157909209122 309696745113321758 65663511139912510 213860197828331090)) (.seq (.w4 310965444255093882 195134295037774746 57775730529736982 147569095729808998) (.w4 129235290097390570 242138988585362134 122936891256276106 216252387255714902)))) (.seq (.seq (.seq (.w4 76776021758774646 56930317701023390 264801383531611726 4442067895919258) (.w4 80434805518701838 109570124114759142 225959992620946898 57633764656876986)) (.seq (.w4 312368605657368986 353100032451190 180783173035426986 310963288177054786) (.w4 194571345084353434 120687870337946942 289253539566257202 65093925253744602))) (.seq (.seq (.w4 121250910639425342 57494298474520678 56930528156517982 147569095729808974) (.w4 66502223604159466 68231970113266350 39055612991178233 68191292515618394)) (.seq (.w4 189508815543012834 194571327903959450 120687870337946942 40853036645163694) (.seq (.w4 10062870272476246 88737299318771322 312375761054534206 124484226224688522) (.w4 195138521403430358 57775730529736982 126180669762242150 80434805518835750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196267900160118246 196541652740934698 41172241580362558 182748910677460498) (.w4 179797709967398234 58057403249397210 147569095729809006 140494014287909866)) (.seq (.w4 130254184037942626 141794211380790142 147426442633351258 42010151062407742) (.w4 179797709978145866 56930317913754998 213856130733901390 118440107902701018))) (.seq (.seq (.w4 125054095409745410 109147705569640574 196261646706084078 310962570933111850) (.w4 195134295037774746 57775730529736982 57352281079481958 179374432360273306)) (.seq (.w4 311707825176251750 75789458972675685 309696745186328862 80434805518836378) (.w4 109566477702864998 213860197828855394 195419635613767126 225959992709682638)))) (.seq (.seq (.seq (.w4 57633764656876986 310962570848308710 194571345084353434 120687870337946942) (.w4 50883522408194678 179797623949825558 198969292772278834 123075893571686305)) (.seq (.w4 122236291986691606 125611857201796658 39056042478605946 86486908353056738) (.w4 105486546588994902 312376439800530786 98027433978697130 41166817056720490))) (.seq (.seq (.w4 634463345508362 180783173035426994 125893490989798466 137008011495277618) (.w4 109148448694141222 57494607719505254 104507075123152478 191338553265292914)) (.seq (.w4 119595363831451746 142778583539319453 123077379659730698 71150207220911998) (.seq (.w4 180081435438292754 121113514457371654 257200979219122170 66500329593184990) (.w4 57775730596324014 109572215793190502 310968953124882018 194571345084353434)))))) (.seq (.seq (.seq (.seq (.w4 120687870337946942 87900137238597503 55243111789596070 129412379136036098) (.w4 291819497794244406 101268703967779094 310398280820395050 314062231569372422)) (.seq (.w4 182748914972557998 179797709967398234 58057403249397210 147569095729809006) (.w4 127125318693753834 85499503871854874 53697530223855686 30893268153994786))) (.seq (.seq (.w4 182047868971589350 66502262314568090 225959992817554694 57633764656876986) (.w4 353512354022402 42291634613060778 182471670717289546 126875999067247606)) (.seq (.w4 57494607719505254 104507075123152478 191338553265292914 11333050914115682) (.w4 109146103488905506 54718225072726750 28080996567947125 127300814280132838)))) (.seq (.seq (.seq (.w4 297310115482635806 121253165305765650 184438671183257702 109572215905127350) (.w4 58057403249402486 57493130338436718 312368884889355870 57633764656879018)) (.seq (.w4 179374432360273306 314059560116751718 278311065548266855 10211549006595602) (.w4 310405436309966374 101264396210869258 314062231569372422 192323354891452418))) (.seq (.seq (.w4 124769270417658898 57915248229556870 179374432360273306 286620932848192870) (.w4 112944563950259718 132367497010807074 57352281063628902 101263842121553018)) (.seq (.w4 57915248229556870 189364320066806390 312376439823338526 98027433978697130) (.seq (.w4 191338553265030762 101299490345259106 137011846901338061 291825145768512318) (.w4 101688030 0 0 0))))))))
def a9 : List (Nat × Nat) := [(484,1465241605773633960430339928153077980806624059997032742931),(1413,392126554042146487122631159361643444263103684969390094),(775,905312592053510163)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119806118885005245 79032459951933818 205515575691905546 119842156782230654) (.w4 121254681371280470 120122296312996470 303081980125185634 127578849006518382)) (.seq (.w4 180502355290301150 232295280028749306 123785310670363018 93944015139703410) (.w4 225957368354506322 57633764656876986 179374432360273306 257205513553415526))) (.seq (.seq (.w4 276907139478525098 305477567000677722 90712267165339406 263962567576980286) (.w4 312370555686425666 71848354033371742 313070661011441250 10348541246243102)) (.seq (.w4 303083689740537386 232294244943602398 94086788593425878 56931180983551578) (.w4 123644779191797326 194571336494156514 120687870337946942 23125541861131314)))) (.seq (.seq (.seq (.w4 28500962763014166 122662043372558674 225675399514492770 180360582527263118) (.w4 313072293099145822 37791857554293022 303087615200134566 121247801030419118)) (.seq (.w4 127578849006527094 194576104125833950 120687870337946942 123641214552183818) (.w4 500387526903271 53833753646792710 137148749016662910 39058954475734502))) (.seq (.seq (.w4 179797710083924562 179374432360273306 303083698349608294 256075637489864122) (.w4 310400230969116910 314059598662406086 109147430714286182 90708904071437423)) (.seq (.w4 305894616953430611 121254754418893394 57352281085911726 179374432360273306) (.seq (.w4 10348541246246246 303083689740537386 213860197890591774 256636220126110326) (.w4 120410243534881978 227932160014749454 179513425987313258 93388856492756342)))))) (.seq (.seq (.seq (.seq (.w4 194571327903959034 120687870337946942 10348541167215014 180499722212942530) (.w4 300267204806648542 109149977472475706 256113570673790398 43286099940935069)) (.seq (.w4 31886621226110242 2185694106950782 257201945609183822 44826082112773230) (.w4 312370551336935926 113929189461396322 225959554493384290 10072284575763922))) (.seq (.seq (.w4 127578849006520794 314064954645094502 219205727246030782 93944015139703410) (.w4 191338553264244306 123641566621667426 109149977717842262 124345094004379070)) (.seq (.w4 2188382741798014 135604755515639042 117031972775594182 102531106494554874) (.w4 93388856492756342 57352281107401730 10348541167215014 180499722212942530)))) (.seq (.seq (.seq (.w4 230044330530644702 147569095729813962 300267204647261162 123781952001483322) (.w4 126172882990304099 230041951165418338 123785310670363082 93944015139703410)) (.seq (.w4 225957368354506322 57633764656876986 179374432360273306 315048660031999334) (.w4 80434706815454506 97047906626508886 310400230797285834 93381056596091566))) (.seq (.seq (.w4 57494564766288938 57915248229549662 194571319313762930 120687870337946942) (.w4 3874079943498006 314059598662406086 109147430714286182 250305340550584779)) (.seq (.w4 279297215693657678 215398728255996458 44971823287174446 305896588232688214) (.seq (.w4 182190165663880258 69456800505073014 194571327903960406 120687870337946942) (.w4 88735104635573266 291823075502264262 310406115069465610 43700143450298826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123647502298580542 3307774612442142 40892398917715326 192459715939341710) (.w4 51581893666478238 211117001606250 46655905510129666 21885978875862022)) (.seq (.w4 227931597390155770 194010473925512030 125890836573259326 121250910517924846) (.w4 57494113994870130 147569095729808990 3874079940744170 142077202480964290))) (.seq (.seq (.w4 303087086906704166 143350604639445726 123647502267521482 314768709745216542) (.w4 90144309137578318 46654479806173058 21049014295533258 179797619774656314)) (.seq (.w4 57494113994871866 180779857218438750 315181912553488494 195980562661449190) (.w4 57915248235713982 179374432360273306 117032556889312614 88742075385060834)))) (.seq (.seq (.seq (.w4 194011023885935014 314059598662406086 109147430714286182 275219851949215162) (.w4 60308773563336902 117032556789042574 315187525918334434 57352281065857710)) (.seq (.w4 179374432360273306 142077202682023270 303087086906704166 310403057062972858) (.w4 232291599137183166 277297656253189150 56935995856848662 10072284636841550))) (.seq (.seq (.w4 305894616931307498 88744605062210130 10348541452689830 93388907911384618) (.w4 191338553264768610 312370538506162274 123641214539074934 307728944892057534)) (.seq (.w4 189230411534639686 195279911729829114 109566477702865582 57352281068603386) (.seq (.w4 194571310723566190 120687870337946942 123647132814874902 315184059961905130) (.w4 314059598662406086 109147430714286182 118579542876332662 185007891877007358)))))) (.seq (.seq (.seq (.seq (.w4 232291599248201098 303078496985614810 225960563858935338 194578483381081098) (.w4 120687870337946942 50003520307274358 23715411443647518 236372878743371790)) (.seq (.w4 144749655721313594 55102362501584470 144475872995378426 182193949485507178) (.w4 103521955637038454 56930317695387234 57633764656875086 183034693716481486))) (.seq (.seq (.w4 182049810495640654 58057403249397210 147569095729809006 179797709911430122) (.w4 184299638718270898 123398119363388126 303504050804952893 93388796345912694)) (.seq (.w4 263110484733005142 310963288302095918 123217438488202138 279438691965799930) (.w4 147569095729810866 144611452510475242 312761914211898486 267198151168428890)))) (.seq (.seq (.seq (.w4 66502872041197154 312375761134231302 127721003754784586 225959666282472158) (.w4 194571336494156514 120687870337946942 213856237950277046 121254604154637747)) (.seq (.w4 57352281095348326 186131322159568830 98029285109601402 191338553265030762) (.w4 195558423171240034 129557605007793463 9640825104436002 105626931966976442))) (.seq (.seq (.w4 310405436317305310 57352281063629486 58057403249398910 314062231586670190) (.w4 184302636743070890 194571336494156514 120687870337946942 68189625119380918)) (.seq (.w4 10065438514940018 119280808984125882 80440311588526834 121957939519622578) (.seq (.w4 57494607696700022 196404798032643678 57915248229556870 186134912768609838) (.w4 311000289363301498 0 0 0))))))))
def a10 : List (Nat × Nat) := [(851,383164810094855164591925516105546867408083276023201856),(2196,9087150924700885815635924500078656),(1519,10872266771),(2209,1153877088083133924765171073043)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57633764656882309 179374432360273306 144441338410765670 142224365240655622) (.w4 291824806483403398 179374432360273306 213860198066359654 138699004611830407)) (.seq (.w4 204991588728373946 63828868590276486 186413183734975802 310405436295287990) (.w4 58337439176002430 56789313943045962 179374432360273306 192886610041179494))) (.seq (.seq (.w4 192040707444646594 144476564766265318 120410478837733310 200765757391577730) (.w4 76781772630071342 225955770626804334 57352281054451714 179374432360273306)) (.seq (.w4 192182553119493478 300404214171243874 144335200215567918 213860103419532626) (.w4 186547555894335051 311389744187245742 103516122986648714 191338553264768610)))) (.seq (.seq (.seq (.w4 144470714898255970 314059603227508994 143206255018844262 237043242806223494) (.w4 55952486867470866 312370555705951774 194571327903959646 120687870337946942)) (.seq (.w4 127728438298616514 310968386428278718 139824535347959371 27655739180786382) (.w4 180222705450287118 121113514457371654 57352281065857710 179374432360273306))) (.seq (.seq (.w4 143206255018839398 186589251521290886 265366493661305253 305895699156509330) (.w4 122936856881730742 195842195883234890 192036580020658882 216252318600335370)) (.seq (.w4 121252241907060710 76781832866832486 57493546864674462 56789313953138270) (.seq (.w4 179374432360273306 310966007016394086 89862924343084703 257201945617571766) (.w4 312370551495789942 57352281065850570 179374432360273306 143769870850264422)))))) (.seq (.seq (.seq (.seq (.w4 207772886155595418 278029745140998838 300407894862792902 143767358135540814) (.w4 291822882397949374 76781772561785518 72551925499890270 57775730467472978)) (.seq (.w4 147569095729808998 213860197887841258 184721795429376646 50744593133835398) (.w4 46655450199950842 21041626947850122 121253195398846246 57493456630915174))) (.seq (.seq (.w4 147569095729808990 180646150635983850 493803164337686 182194168539717218) (.w4 200802775932013938 84944559678099221 79031897311219038 192880773075110410)) (.seq (.w4 193026978048841058 143350437182381134 291822882386286902 71849337807118966) (.w4 57775730467997282 147569095729808998 310969064853017578 59606730979478958)))) (.seq (.seq (.seq (.w4 285632395794485227 137158206695082618 312371242978184858 194571327903959818) (.w4 120687870337946942 131560004674328510 179797624102781553 22070073963651758)) (.seq (.w4 26784024889071473 218076915089212838 179797624067658754 50877561990715447) (.w4 218081454974501686 46936311011418662 263672966481773326 185568032837148506))) (.seq (.seq (.w4 180223878131816434 310400252428620806 99432768595365234 191338553264768610) (.w4 184721636567879778 192749523077371014 140386617643145271 54820926095824678)) (.seq (.w4 211458091575739506 1486095211234558 132227343729367322 192182918191585334) (.seq (.w4 179514680223929358 121250910517924850 57493456686751846 56789313969784414) (.w4 179374432360273306 101825392036220262 74245228218131118 90432080524285834))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143344239402878642 121114081551912310 71848538732831406 191338553264768610) (.w4 144329977409900642 306880929244481182 22027257394698690 46936448701239110)) (.seq (.w4 493863282737162 195980760278179142 264102523474219058 291822882353516522) (.w4 78463999759819382 58056440940529250 147569095729809006 310966006836302826))) (.seq (.seq (.w4 305158464744656302 143385222160646402 291823217235005041 95634162241280451) (.w4 9081529318347906 217794379514449574 291822882352601538 57352281095348910)) (.seq (.w4 194571310723566326 120687870337946942 312057277555221126 55103200145382474) (.w4 121249750824591870 147569095729815654 310969013313410026 46201486170855874)))) (.seq (.seq (.seq (.w4 21048331484594710 192605117760345454 60314256997193066 28921719334178646) (.w4 282391202762264514 305614494653287938 42016722312825462 132651059310958602)) (.seq (.w4 264239116322541634 179937283641118722 99440568474735618 191338553264768610) (.w4 314059388366426210 59607967930065542 264101677518983175 57633764656879926))) (.seq (.seq (.w4 179374432360273306 90710948679191910 305618101638767278 312370452650461854) (.w4 194571327903960302 120687870337946942 50003898089280642 51898656310756802)) (.seq (.w4 46937483549278970 125471785276867342 105060545794740038 41736772155546938) (.seq (.w4 216532672561480874 107318212713190762 146159689244019322 143485896046088242) (.w4 195839339845853026 90712546404404670 180360591167393278 312376328226803062)))))) (.seq (.seq (.seq (.seq (.w4 57494818176567902 147569095729808990 310966006836302826 105238276052423810) (.w4 254955127942223433 57633764656879926 179374432360273306 55106786309644974)) (.seq (.w4 139937416768332430 27659063440512854 141230084617340326 192605139321823874) (.w4 192042193576727894 90431634040360286 311242637257280910 263962563317399594))) (.seq (.seq (.w4 179517596574753242 291822882387072002 57493456687538862 58056767381112414) (.w4 57070797519914606 179374432360273306 310966007016394086 59609406744104442)) (.seq (.w4 76352782605946278 71116784962046894 60308773528344458 291822882313931882) (.seq (.w4 71848538943196530 191338553264768610 232009432655269986 310399741136930462) (.w4 15659097779932606 46936448556141958 27654927204287226 263671699505217714))))) (.seq (.seq (.seq (.w4 124772134992283046 143485896045957042 180219845017280354 291824669092811782) (.w4 310966007016394122 310399741136932262 216491493662985662 95635506488091118)) (.seq (.w4 67206001412998686 179374432360273306 59607963752664422 45636182799619518) (.w4 5422355657330146 6122576854846978 124771559490913590 215689724995895306))) (.seq (.seq (.w4 132649414428394666 264239116322541634 180219845017276418 191338553483136374) (.w4 312370538506162274 59607968047637214 310399741136932262 49999044938632638)) (.seq (.w4 146159710667081034 126174742568173570 263679782700123298 107318217008289802) (.seq (.w4 143486325536263642 90708436044423010 195842195850989054 88315104242503102) (.w4 291822882435173294 57494818369512054 3211743004254 0))))))))
def a11 : List (Nat × Nat) := [(2209,13490208787),(423,594272881194955759401306947603),(156,6369414486147756782057157734809619),(2029,111225898343048033700536337),(1018,7600959364065917034513),(2180,79763253601567997104684524464243998872),(1648,61963425702974738294530065),(2189,77076621982335015578238995),(1607,77077322967623614946623507),(368,4193041034176468247129605665688499292610363439),(747,1471354375192695815097320642926201377671199441863684808721)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 179374432360270765 184727443395775846 633684941571742 263675371702518062) (.w4 215687981354000914 127582439756208174 184723595003893666 121250828911052446)) (.seq (.w4 103521955478052966 56931327012701794 57633764656875086 179374432360273306) (.w4 123225161077820774 107455342321632927 130816167644825798 57493658728342134))) (.seq (.seq (.w4 147569095729808990 107492064332289002 228775150432488525 90708770953301198) (.w4 21044070711108226 128848450008981430 121245640432754034 121114081393713254)) (.seq (.w4 57352281107400698 194571345084353622 180642457018765410 195842101478495574) (.w4 217794379281012162 184721636579022054 46936792034386606 263672966481773006)))) (.seq (.seq (.seq (.w4 303787510336261594 310968695572603274 74526604413870814 28925438717136030) (.w4 115338230979828446 42010151013253294 188240198366600518 302380131048169878)) (.seq (.w4 59611597286613386 312372338098246650 57493903539637642 147569095729808990) (.w4 213860197887841258 192045233227145862 292708281336401894 121953219371011969))) (.seq (.seq (.w4 93388856412545670 191338553264768610 310400213669187682 192044963790364583) (.w4 92397917168017318 84514556318124006 305474500299134162 114355572399479654)) (.seq (.w4 114074819135212398 100423974217259046 292669244351646666 88885020592644750) (.seq (.w4 300263708640349486 304915823978942442 310405436295289142 115055746732199282) (.w4 74804167698615166 56931683494987362 57633764656875086 179374432360273306)))))) (.seq (.seq (.seq (.seq (.w4 123225161077820774 88883937231603358 310400939486547246 254774414082774974) (.w4 302801085049802030 194578483378851830 120687870337946942 302836265282380462)) (.seq (.w4 290134543516114429 185706923510009346 312091962745363530 191338553483136374) (.w4 312370538506162274 95640364131751870 118720709960765418 95640299710386258))) (.seq (.seq (.w4 143350664841596278 114353059997065571 100001770220883782 217798987811326922) (.w4 146019596038512482 57494775418003810 147569095729808990 123785147323716586)) (.seq (.w4 302841131324216450 311813202118643773 314065238078333342 310652062923694726) (.w4 310969065022628314 302657667637879199 132512070068932230 59611859110794558)))) (.seq (.seq (.seq (.w4 124769528227373446 302098660475997118 314064946169979526 290099141407348670) (.w4 304630165577991726 130815789751278618 302520975854734270 301961500695270534)) (.seq (.w4 191334434619728314 312376328226803046 59647000619983582 194577637445017725) (.w4 120687870337946942 231698516874044078 144470671870991342 56789314137427318))) (.seq (.seq (.w4 194571327903959934 120687870337946942 80435295258089406 5813100010087030) (.w4 122942874064846850 92537718241036794 226666390344767230 217795053654581622)) (.seq (.w4 290696604563742558 179936518941909566 93388229251372034 57352281100979070) (.seq (.w4 56789313963231854 194571319313762930 120687870337946942 125189756425541566) (.w4 184723934390716654 310399766914733190 232015282521317954 38322617774447598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124201793423869350 122936856815669170 153478902026406482 156012245482279190) (.w4 158264122607866214 160797470414803362 163049338950324718 164738240376934954)) (.seq (.w4 167271592453673562 169945682044195494 172760513418302194 175293874110665546) (.w4 176842068089049990 44408894582493802 34411155574686798 177967757538820106))) (.seq (.seq (.w4 98587819665329990 270294393063805898 198372605933068662 200345138448765602) (.w4 251853542988259114 192880773054273582 180642431261283686 146020433684140098)) (.seq (.w4 232012585127841446 180219845122397250 291822882388907014 149538157805244610) (.w4 147989993892155534 190633435712655466 179796846677921918 109566984508214666)))) (.seq (.seq (.seq (.w4 98730215025346146 94084744037862306 191338553264506458 213854296657432674) (.w4 80435295083242118 195841397107002814 106048620373152826 312376280997765750)) (.seq (.w4 59610003744559814 308432851216471094 104785556337794126 308856095621843618) (.w4 103521955532575726 57775730467997282 147569095729808998 59611910650401770))) (.seq (.seq (.w4 73113995008576419 65374554291115426 70443118100944574 179935715771877890) (.w4 93383023806059522 82122860694669066 302659729005938290 251859268353204802)) (.seq (.w4 98592355214498882 106048564552994102 184719695128889970 98733324707761618) (.seq (.w4 263672966481773326 266771953170451930 57352281100979174 10066662539070950) (.w4 302524794236240146 303784791512385774 314058903149418430 56937786879706782)))))) (.seq (.seq (.seq (.seq (.w4 147569095729808974 26919977876657130 87190879122425254 132507624614071718) (.w4 291824686273200402 266777442144821658 57352281100979174 179374432360273306)) (.seq (.w4 310398985258077542 16256019626658466 124771830087352330 302102289613791638) (.w4 310962678405470142 89864770326471390 122935078773262930 262546070367571462))) (.seq (.seq (.w4 6131497577025094 266769191225589814 124767054336433478 302098660283457942) (.w4 80434672481149318 180219845010197990 312375761132262386 56789314154728842)) (.seq (.w4 57352281100978782 179374432360273306 310966007016394086 38218668828495278) (.w4 223703665817617482 192319145832029194 179375497579270054 213856177855599606)))) (.seq (.seq (.seq (.w4 79032416050324102 353276358496066 223708098469233834 103099373650513346) (.w4 268746538449967694 66505475071874662 59048780441786966 308851487204250754)) (.seq (.w4 227089418847592574 121958566611586422 57494423006283910 57633764656875102) (.w4 179374432360273306 120973361264135526 308893075173738970 285630875133613905))) (.seq (.seq (.w4 144749939160187622 209066821110530058 187817985880563018 57494423028572790) (.w4 56789313953138270 179374432360273306 55103135569874278 120823264863781650)) (.seq (.w4 123219371180491062 121106427761074278 180079107645842094 273664061143848302) (.seq (.w4 143347658382315494 90144312285045322 230322910566483950 209634134701706006) (.w4 10910842581489650 180081967915008338 10194294 0))))))))
def a12 : List (Nat × Nat) := [(2079,113263389196307),(1018,62569438305922930134745107),(1787,8892249483965731962899),(423,106113744994323),(2194,927847636982824979),(77,9958366104845883242060634009294739495236852744184674895004486895787090470574801168382321682760687787648833741672779801059345)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 103516118514868325 98729098333980666 58057403012679250 57070797492127342) (.w4 194571336494156514 120687870337946942 195838034077748654 310963850860762562)) (.seq (.w4 213855022434684906 245485739849360046 217800662827734494 144471406505829010) (.w4 291822882429538318 57493456670368430 147569095729808990 310966006836302826))) (.seq (.seq (.w4 11861509179508382 147150430981391678 192743059342429006 143769767615074358) (.w4 184719755498035246 312370551495789942 115055016349730386 194571327903959934)) (.seq (.w4 120687870337946942 59605034408026758 127693448552981110 213860198061117418) (.w4 146018213193490959 184719755498035246 121254771809524718 103514542542626918)))) (.seq (.seq (.seq (.w4 191338553264768610 88738669509546082 141063574372681374 221313374797767238) (.w4 187815494664921730 1767269766208882 46795217025828002 21041627017184558)) (.seq (.w4 179655250140401470 121958566452728894 57494929834713718 147569095729808990) (.w4 120967631597671402 292670502720833182 291828766443241582 192182553119495506))) (.seq (.seq (.w4 125899173197452650 308854944533251646 25123095564165647 279858426312593254) (.w4 217794271916394298 21891459292403394 237076441833476114 305895699142089038)) (.seq (.w4 179797709851402766 71849337807113590 65655818635118178 194571310723566326) (.seq (.w4 120687870337946942 124491781056170458 192886609883371798 313079474413309926) (.w4 314062231586668830 98772022455378506 285635389174383917 265083249189266126)))))) (.seq (.seq (.seq (.seq (.w4 195279911729832490 57352281065857710 194571310723566190 120687870337946942) (.w4 143209978740021526 117032556796385214 59605034567933410 252807804392514166)) (.seq (.w4 105631716530394378 287885114533152710 144897334005013490 3879835174636278) (.w4 127723684033921310 312375761132263702 115055016349730386 57352281089706646))) (.seq (.seq (.w4 179374432360273306 310966007016394086 124491781056170458 256642559301493322) (.w4 44826081896635402 182474191811712346 213856169263567850 314065195284496494)) (.seq (.w4 353275022385254 180640760614559670 254105291178054994 126034078226388774) (.w4 61154104531946866 197669601408387066 57633764656878762 227086094413141122)))) (.seq (.seq (.seq (.w4 59605034350355178 69463483274044022 191338553264768610 121249029319626850) (.w4 314065186414600674 263954875367104614 272508995470959238 137403291398375622)) (.seq (.w4 197665920685514806 254104303621834286 124767011348749454 227087992845833830) (.w4 98025853277243526 213860197829117546 314483555162202758 310398349568968334))) (.seq (.seq (.w4 57493383850429138 147569095729808990 291822882331497450 89862911471814347) (.w4 85820496940174754 285635410649220397 93383169778587946 143767143368297814)) (.seq (.w4 210904710639460998 210474629851845922 85788924594818246 59048973526439982) (.seq (.w4 184726859193976758 59611798951496402 194571327903959450 120687870337946942) (.w4 24137197698130606 493528272929142 211464538243272598 125048542033155966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102393044898617938 141655947921263122 10064446378019206 180642431261283690) (.w4 143767259413680198 195983599173834022 184719755498030794 179516161977813714)) (.seq (.w4 121250833206154246 69456800505077862 57494818185742746 58056767372592734) (.w4 147569095729809006 310969064853017578 308857890801650138 138556927308892187))) (.seq (.seq (.w4 213858651718487866 27514991923798662 141239078305857546 300267617030575118) (.w4 118575089972217606 252696980074596162 312654367074099002 121813976453684694)) (.seq (.w4 106055011405203554 184723594960902458 310686937218744606 121954537828325686) (.w4 72552178914101382 57775730467472978 308857908218496614 88737213423493714)))) (.seq (.seq (.seq (.w4 93383084056708766 191338553264768610 312370538506162274 210582185591377270) (.w4 189230411534639686 307728477730968826 76776021777912994 57493546835184682)) (.seq (.w4 56789313953138270 179374432360273306 59605034584968550 121817768789870830) (.w4 243691377563375894 122655326046064130 139825531593228290 263814369754809506))) (.seq (.seq (.w4 186130974318862326 305893238322042106 56935209728675814 57775730479269454) (.w4 310966007016392294 72974842573955658 123225143660972506 194571327903959646)) (.seq (.w4 120687870337946942 195845120774054574 312651166309518726 10069157957143050) (.seq (.w4 186131072988154246 227223911500417122 188945715433768590 72974842399495614) (.w4 123217490056389194 121958566611586422 69456800285663862 57352281068603802)))))) (.seq (.seq (.seq (.seq (.w4 98025393711810574 191338553265030762 314059388366426210 314064838645286927) (.w4 266460384217995198 72559665269907630 314064653961568431 142470472293360262)) (.seq (.w4 314057919496921238 132082422864584855 253124698864689078 310405436299747606) (.w4 314057919496921734 305615306692692814 293510950567352366 46941426439755162))) (.seq (.seq (.w4 124771830087352330 294358296015607794 189406423797273734 291823547947880121) (.w4 3589448183484091 272826284930701602 312370903673146346 194571327903959702)) (.seq (.w4 72559759633748066 94229626296405438 312089050649532462 42010151015358614) (.w4 120688978418277702 299283910701290814 264621790431748238 5422317008388958)))) (.seq (.seq (.seq (.w4 127297227977465654 127441706391244362 46936139373936758 126179204970905610) (.w4 305615263564111706 215689725082274574 291824681977976878 57352281091547822)) (.seq (.w4 179374432360273306 184720167814499686 95640072017089670 6166248318378134) (.w4 210336091218579117 179656882228761918 314061179338170470 50877423576123406))) (.seq (.seq (.w4 140812218665730942 180218402122960534 282399260387644422 57494298475301646) (.w4 217800589860865630 147569194421916802 60314339827717098 72559707932794666)) (.seq (.w4 42010151037117150 132229452463414598 184867674057018726 128537078899614010) (.seq (.w4 127441723571902434 42010151037116202 292531487507946822 94226787427880410) (.w4 132229516972589230 294361405732883102 180223487258989702 299316488045007878))))))))
def a13 : List (Nat × Nat) := [(1936,1059747705584222243092501471372),(609,133595269054334441373294749),(515,12953337875),(2126,91059967499017400621306185073265033235)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194571327903965497 120687870337946942 299315667704947422 33288244981990757) (.w4 30892769949718454 286616084905395454 287885178985718058 39621908758595422)) (.seq (.w4 40041307989284834 182474505217049362 182330976167465986 69457646611795318) (.w4 194571327903959034 120687870337946942 313076407902997870 192040733214441754))) (.seq (.seq (.w4 291821396292862246 292673140007308846 310963850891693566 63826629859448766) (.w4 66505054005431646 144755153347354786 100706673296744814 259458345273592302)) (.seq (.w4 179797710065703082 103516118793784694 194571327903959034 120687870337946942) (.w4 195844785788363066 145173826656608962 10353695257728338 127728176364720074)))) (.seq (.seq (.seq (.w4 292673140007311294 113510799552454603 291822882388910338 57352281065851658) (.w4 179374432360273306 299287801729453414 24283622814162935 56789313943047582)) (.seq (.w4 179374432360273306 72554515590352230 30189206133774270 141095583427270478) (.w4 189086590319140854 66501510709059346 57352281065854114 82122057527659118))) (.seq (.seq (.w4 191338553265292914 299281952089116770 145173826656608962 10353695257728338) (.w4 127728176364720074 292673140007311294 49751559197330031 71126937306454)) (.seq (.w4 41733082801447170 263816001836750302 186272446246620018 93947953821717642) (.seq (.w4 182467873993989318 56932014323602422 57493456670361166 57633764656875102) (.w4 179374432360273306 192745503171874150 9931547266192746 143206255019625294)))))) (.seq (.seq (.seq (.seq (.w4 72554515321266822 314062231586676838 269128130344460974 93946695229312250) (.w4 10348635919557110 292667947360916818 291823079920963598 310966007016399478)) (.seq (.w4 257026252540282894 310405436295285186 299281960801608366 125749794126601355) (.w4 68611456436866914 30478829624953802 27381286374154474 36663483926511618))) (.seq (.seq (.w4 121250850386550078 194571327903958966 120687870337946942 184864328211961790) (.w4 9931306854712974 291819498030828330 126039554362647166 72559665225598514)) (.seq (.w4 120966553669377879 215117266009234007 257097711021530722 138838380542362545) (.w4 294917500929640198 30477511266339310 282254893620858798 3733235062212146)))) (.seq (.seq (.seq (.w4 98031440981991906 237218673821156970 266486750126869290 310969065029961742) (.w4 57493383838238350 147569095729808990 310406063359988714 46768645408492918)) (.seq (.w4 56373634307915782 271034351560890302 106190002039229617 270999197393029614) (.w4 278173514841261314 115062429699480894 191338553264768610 213854296657432674))) (.seq (.seq (.w4 10352264993898602 310686911226650006 282258531495518942 47641157250818694) (.w4 237357354250994390 314479848491126634 69463483296188318 98025410892204926)) (.seq (.w4 191338553265030762 120967554342916194 305198716103890050 10352264993898778) (.seq (.w4 310686911226650006 305515036384895710 278203751399490481 210199640301700933) (.w4 91551684004743034 138846021395750922 259177407115888914 182467874034620586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58337881671537670 82122057527658314 120965638674516298 57070797519920522) (.w4 254946263235100778 184719712309283554 192886610011562638 237221074833051566)) (.seq (.w4 266486750126869290 310969065029961742 57493383838238350 147569095729808990) (.w4 310406063359988714 186098183354649974 89442241113037402 282258531462095190))) (.seq (.seq (.w4 263961291940633938 312375761132266110 57352281095342006 194571336494156514) (.w4 120687870337946942 184720167811621598 310405663950309006 273665487094193487)) (.seq (.w4 142641810415493454 302939658030092230 113366166729461158 123080497789471486) (.w4 94226641297803238 215683428771629710 310398332399719558 194571327903959034)))) (.seq (.seq (.seq (.w4 121107724895588450 217793292873698678 144613406607875406 142118812405665126) (.w4 145878721214353473 310969064998773002 113367884686500518 63830015191878398)) (.seq (.w4 94226641297803246 215683428771629710 121106801405662342 291822882312362234) (.w4 69463423108713838 217793292655330914 299282682238541134 194571310723565322))) (.seq (.seq (.w4 120687870337946942 128530447329338030 142076429513720102 263959741738459554) (.w4 191337028670129806 312376328226803046 136273487531418334 213569931130378482)) (.seq (.w4 226658581870478258 98454452433655674 100563337356319318 56373389353884870) (.seq (.w4 123778923813339242 210477387240244878 227084324966305342 188242191205865750) (.w4 121250828911054862 69463483472355430 57352281095343302 194571310723565882)))))) (.seq (.seq (.seq (.seq (.w4 120687870337946942 72559665176584926 25550160299663674 138699515902853847) (.w4 66501510555960022 271413936558116670 300835716605744346 293094940078315518)) (.seq (.w4 144476586046327466 3735520070926618 143209325918486822 310405436295286318) (.w4 69455683575685806 57352281100979070 98025428072598426 191338553265030762))) (.seq (.seq (.w4 314059388366426210 120966085586655166 296430103378600250 281974281912126978) (.w4 144047888175537230 10353283053461198 291822882508447126 69455692165882542)) (.seq (.w4 98025410892204926 191338553265030762 314059388366426210 125188210237315006) (.w4 106054830778684546 57669722320864878 217794138803735173 59042612676594338)))) (.seq (.seq (.seq (.w4 95077645988336770 191338553264768610 213854296657432674 226484705537368378) (.w4 30470445895190278 203865491247009722 147144112924465578 10344319455661682)) (.seq (.w4 123781543743004946 210336091405747854 188243286456733686 72559308572527246) (.w4 103522007104037510 57352281063623878 191338553500443310 147568739233500518))) (.seq (.seq (.w4 194613667750941674 232713515120006473 133071046920833546 309552271117847954) (.w4 214842654555964710 179938447399649322 188526771434099714 130535177983951878)) (.seq (.w4 133917683857163514 134476351728063498 89868403798152602 221452097980768887) (.seq (.w4 28923106516993482 290415868401880790 232717831627017930 180219922389730846) (.w4 192323294890497030 180499915659087590 37932856993713658 216764030))))))))
def a14 : List (Nat × Nat) := [(1685,1020129090191093645395996418188),(1826,38388006967729798114664467),(1976,6490846480831644696334814434205744),(181,5030354532139067626310803002925104),(1382,1327123),(2205,42207066108402791779982481250799722592),(1653,345766765769636479624674555175681533779987)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 232750559376641761 5422454307752037 1484343054901854 179938718040264034) (.w4 183741696830018562 133917683857167470 134056441275945994 225391252174509466)) (.seq (.w4 179797641247134786 133917683857165950 57391648794022922 1202116323774149) (.w4 133631127862578522 126600923583286426 238061020224364170 59746321640392306))) (.seq (.seq (.w4 57775906579875582 101973203138976538 232713283223227670 291822882331495890) (.w4 36245897061143790 180499915659087590 37932856993713658 232750559284760190)) (.seq (.w4 56931155272344273 121248088635938122 120019831162871910 119982786921308885) (.w4 134197312143429318 134476386080200114 133208318463774222 291823281660042890)))) (.seq (.seq (.seq (.w4 120019831155396318 76494074285590641 183735451958707794 313672398936675438) (.w4 191616338915690233 57357808733855482 313637570898237698 121250833208772842)) (.seq (.w4 125890789467034642 126595086650377434 9648912589980930 195418098104471274) (.w4 90709415254363870 130538111622647122 1204005072639386 275075486288776902))) (.seq (.seq (.w4 232713536550798910 134483575905653826 180499915659087590 194573668729160758) (.w4 246398896009157079 214978104748213713 133631209440478630 39204575418587994)) (.seq (.w4 182470270420583966 36245772492674038 180499915659087590 8093563114819066) (.seq (.w4 130542926071533070 90011194175886746 57775902398390959 191615827768710766) (.w4 28923304168201090 119982306148945622 147566939653212394 196264395481486314)))))) (.seq (.seq (.seq (.seq (.w4 134194301283800186 125895191754118578 134053615277376730 7814793934346966) (.w4 130542926280986302 225400533524649370 37935854964113442 130539507440223450)) (.seq (.w4 133917683857163270 194573668732834826 214837470547974615 102670594178617074) (.w4 56931155256740430 179797709882725706 196264180891979126 195418097866446286))) (.seq (.seq (.w4 133775073806192350 221422133200100054 46661033657434262 179797645542364226) (.w4 134199064387985510 134057966078727602 111921649930800854 82827411441257666)) (.seq (.w4 184160610716945462 194573685970507214 14144553539636279 22871308592422322) (.w4 28365362034704498 134618004022037910 31454989752015702 179938447497301718)))) (.seq (.seq (.seq (.w4 180782790781113346 128985953208571226 9647894669230338 2185543625285734) (.w4 195418097874701838 134478761247968990 56931463337842074 90708423212210942)) (.seq (.w4 247490929882763002 122232920335126218 59746368985565302 291400781476989066) (.w4 9647894669238350 121249029330767374 188523481492824166 195419631318142590))) (.seq (.seq (.w4 121953124784344798 133778084535667166 214843057031058842 76077127340723678) (.w4 56930648422816642 310402382465926702 291824669095430650 130539773729641574)) (.seq (.w4 134758857485648902 133209409340119510 133917683857169234 134900986554684426) (.seq (.w4 84656954709743002 84694721535479502 10633842980094589 70718805312854) (.w4 84657333746210966 5279908783528790 291400781535184490 244253534116584422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179938718040267478 179797645542362470 130539773830040950 184442468003681298) (.w4 134194301279999438 134758857485653426 31457279038524786 133778492556119766)) (.seq (.w4 194573668775694046 59182263545269655 93381241288198738 73678327917905514) (.w4 246224292734110062 41026401675318906 128992468640269346 9359216973644886))) (.seq (.seq (.w4 133631205232545234 179797709924663930 130542926177178678 196405154514932754) (.w4 134758857405830490 133209409340119510 134197277526530898 134057966078727602)) (.seq (.w4 115581344319082222 202036483752529026 56931296995380450 93522902186264170) (.w4 90708882803722842 246081948688911870 147566939653210518 188526771379573738)))) (.seq (.seq (.seq (.w4 133917683903960502 232713549551571978 258007437721538266 58056617083079690) (.w4 307163242737764098 133215551193023362 196684340216537450 241722599937349066)) (.seq (.w4 7814794001580262 258083307185447014 134616784168228773 133211788682137282) (.w4 124908191044012402 311106340693805642 249605557088487542 128989530957356198))) (.seq (.seq (.w4 7811164904558094 88876159959236838 183741696775490954 36245420258563182) (.w4 180499915659087590 232713549551570670 231830264887447258 196686247227623790)) (.seq (.w4 87475226569577938 57774991920533186 188525242368860250 180499915601677670) (.seq (.w4 111506154794585826 5284156371700082 37651352105452406 93804926970169178) (.w4 102671165390390898 133631119272644042 241720572698368262 121245640431829606)))))) (.seq (.seq (.seq (.seq (.w4 195560493353607270 36245901356242378 130534056997752538 195418097958323450) (.w4 194573668775694046 85923099317541127 243131606848965354 291822882444222894)) (.seq (.w4 196405154503267438 191756565294550434 194575330843625910 5706424828731823) (.w4 36248809033634882 180499915659087590 134052494290912482 54401229436458394))) (.seq (.seq (.w4 203155026179195378 62280013224283862 291398732779427790 70305752267296046) (.w4 275075284437637926 120688235442673926 188526771379573750 196264395551740946)) (.seq (.w4 180499915660006522 43984547694186230 14288915960762094 194573694498967266) (.seq (.w4 92677373482932487 121248015623853386 194573660193235046 62983374062520271) (.w4 120404711654361958 31596440447682142 118714500297199318 300974495572102858))))) (.seq (.seq (.seq (.w4 225395139910238430 180786209520029434 36245897061144022 180499915659087590) (.w4 43984547694186230 14288915960762094 225432209887006434 9648070860410381)) (.seq (.w4 201049199618624726 97889466632834226 114633869084527850 62559623998802898) (.w4 56930077177087586 191757471516920218 87475712818089094 291822882397293986))) (.seq (.seq (.w4 188523606050804970 195419631318142590 133068637585346270 126034524788294038) (.w4 232713549636635902 128954223211384538 111261379283976450 246786714254515066)) (.seq (.w4 114491989116520978 106330610665983154 66223153922513954 110552799749803250) (.seq (.w4 94648943866219478 93803273362278258 103232693666645618 103374848537070474) (.w4 124201007644871526 114529209247270494 0 0))))))))
def a15 : List (Nat × Nat) := [(407,505126688120311217768129257484),(2228,41875550150670018069541456211248259235),(1750,42207066108402791853814495740934889568),(2219,42374254127137195159998977968721731747),(1653,8855355995817910444051),(781,633901772088643221567960416275),(601,633901772088665741765120524307),(101,8855355984822793666579),(1833,15643744304145016053913),(499,633901772088638713573977620499),(1601,9372026965515676680211),(814,8855355992519375061011),(813,354944879808191014862004947385126766427438254738861198572334585988560939083353465880390755547883561019467255678233997738796151627788)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126033992194264245 133068637418363142 133778084535665046 182330915982349630) (.w4 291822882386153570 130539773733311722 196404793737287094 133917683857163270)) (.seq (.w4 194573668732834826 231442806091717079 20905764097951026 44826593029456326) (.w4 180499915659087590 194573681617994970 90994420785387195 291822882343159462))) (.seq (.seq (.w4 250199817464649114 103937244430404005 244116593213769578 120402336718720462) (.w4 88040178866261470 250161523544890142 191336732197192954 196686260112657782)) (.seq (.w4 196404793737287094 133917683857163270 126597461857211402 132786118988595470) (.w4 291823165903667426 204741582888441242 247493876326275657 116328676232338250)))) (.seq (.seq (.seq (.w4 71708905071119442 240738923505846122 195558440279018014 180499915659089018) (.w4 128986198105853666 132786118988595462 291823165903667426 294044940572366234)) (.seq (.w4 55803052059459618 299563860923455162 133917683857166062 5559429415113738) (.w4 7955720402570766 194578483387505110 37930305790976323 204743799102702810))) (.seq (.seq (.w4 179938421686993049 288623342158550018 122231146638806729 204710130997331238) (.w4 70547028772306 55803782108354710 179797645542364226 196264395536928118)) (.seq (.w4 36245772507223162 180499915659087590 126593540551675630 132786118988595470) (.seq (.w4 291823165903667426 204743799256190678 133210448732823201 194573441145705578) (.w4 45107003052170915 57350563135954594 56366697708984578 192323294890497090)))))) (.seq (.seq (.seq (.seq (.w4 133917683857163270 9503871545578506 132786118988595358 291823165903667426) (.w4 204706793817968342 214415463237653914 99017453860095634 99293603237796730)) (.seq (.w4 57774476339513986 103374848536544858 243127054223089310 299563856622980346) (.w4 204706793633946394 7955531640278718 196406266737131798 195560729573397938))) (.seq (.seq (.w4 134057966078727638 291822882388907326 201437633191939710 218638099985144770) (.w4 121249029330767562 184304393388499046 89863547159909786 221310261158778555)) (.seq (.w4 41736711958758818 44967051600658434 179656972576686678 123643632503690230) (.w4 192182553119495506 184299827842323810 43177162463184414 28929179794476753)))) (.seq (.seq (.seq (.w4 218641935274151638 101824781898550986 9077613321195090 180360591150874898) (.w4 291822882388907066 27658612460035962 133920071734461554 238450737930900598)) (.seq (.w4 234404899149777418 78745934095783534 63122672694396498 191338862740441766) (.w4 121250820291366246 134480410522755174 133917580825005694 232715061519259070))) (.seq (.seq (.w4 126564434688413434 192042240774709806 206537927263820411 241716960615140714) (.w4 291822882386153570 195840301887329646 60028217535827674 194575202174962342)) (.seq (.w4 128952505101518458 62559593846612514 133779635014934630 238488025582469458) (.seq (.w4 133915416040771270 194573681709225078 90426265259909667 234404899149778318) (.w4 78182580427232878 60027466090088018 55104973844978298 179374432294475070))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184722057482802410 283521646863521106 134900965171729526 3559869797438874) (.w4 233272389208572018 122234574014979978 202030986168178918 76634592609765990)) (.seq (.w4 57211552154584658 103374848537070454 118719289316545682 241719554775386918) (.w4 260438585533595690 191336337107126750 121250820291366246 184019873279844454))) (.seq (.seq (.w4 123643520786306274 195840301887198574 134903984488652666 54396462056183194) (.w4 125046209782290582 218644649875410642 180360591202913994 134483575851127798)) (.seq (.w4 192886605632705550 241719743771905758 194573655894335354 203154566604693659) (.w4 124905395214688138 294640625785179862 99292503688550918 93803273358477962)))) (.seq (.seq (.seq (.w4 103374857126479450 95634187907176294 1478403130330706 191336478751129858) (.w4 121250820291366246 184721937173782630 283521646863519162 194573638759552118)) (.seq (.w4 57212772044544091 121249029225520066 195841852366594150 250061270399262586) (.w4 194573642911914957 15271647632726991 2610835702882118 40884242517394594))) (.seq (.seq (.w4 244537830854559022 55669306887177470 103240154096140450 182468896214156882) (.w4 182330903152366574 134480419209022838 192040076161650302 133917602307183958)) (.seq (.w4 60028217546968434 232715061519259738 64813548876305818 102109147549991178) (.seq (.w4 201050475180532094 93099757756155902 56930077220735706 78322798197278298) (.w4 133210792318932574 187960664784047478 195841852366591202 283518597367926130)))))) (.seq (.seq (.seq (.seq (.w4 263642580842779766 27662220054168750 15129282170914094 28646158435819402) (.w4 133073989171351254 180220600994433994 192603236521677830 232715061379929450)) (.seq (.w4 204743799102836442 58199059855249089 62701705773390918 76634601223161434) (.w4 260014835662260722 120688235387095470 184019873376177526 184304393337640174))) (.seq (.seq (.w4 58902360690985654 58939761158981866 28923106517123837 27656456262454998) (.w4 134764496715448334 180360591146556650 126593617907879646 291819416300617950)) (.seq (.w4 47647358993143194 87050244929556174 77698216821922 103232371677535834) (.seq (.w4 104078007692232434 197245335887225210 261703749818846690 60167705159472734) (.w4 183879277462359754 188523606050804846 96484200661587074 273664061188671006))))) (.seq (.seq (.seq (.w4 133635869577776886 71791706740122 300131037154188142 55099635077153554) (.w4 192603026068545122 241722260634670442 291819420593357030 300163816136969926)) (.seq (.w4 103942157872990265 134615809396379330 6685496899469862 41730321206025542) (.w4 301536294399836162 291822882386547778 32164393930920974 194573694501455102))) (.seq (.seq (.w4 111536922873730991 111115676673971998 57774510741588582 220186396936178566) (.w4 213289358092471022 187963821426151122 133915824186922210 118716188417922494)) (.seq (.w4 201999990439874266 57211526411132066 84093481910078038 133215495432636914) (.seq (.w4 191336362859502882 121250820291366246 283521646910840934 100420258922959990) (.w4 213328785891462446 89617759055841021 0 0))))))))
def a16 : List (Nat × Nat) := [(1777,628934295379207250393944145939),(2050,10478453255337446703123),(1653,131955086819347),(306,4158250533867913594169699239878668),(414,1337062292651104172474337067027),(1776,130269321084333258699816979),(1454,9372026940776665055251),(418,507613753160947787346988998675),(2132,623983744369102140023412858899),(1515,2832539045850117052020298704130651241159319571),(636,3940753)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120690369954911969 184304393484701046 194576954368133814 27656357462575603) (.w4 15136583615323462 5422063434665674 5841780483753026 28641043306708994)) (.seq (.w4 125892747991650006 128987705645408594 7811164904558094 134903129742180582) (.w4 180360591200556098 291824746404451318 180640339554406126 133917606602151254))) (.seq (.seq (.w4 194573660234388598 115481137248245435 92819511264347958 93241740792237290) (.w4 87194220630968310 184726859193978274 102390218715239870 184304393301985810)) (.seq (.w4 194573660242775318 31039924193494839 191474776689154198 310822417643408866) (.w4 179797645542364226 193030117762731382 192886605632705550 21043950500122334)))) (.seq (.seq (.seq (.w4 58939761165536782 93668033443990085 85078949281072754 58900346251578094) (.w4 121247328469975862 128985953259293534 133774579805913346 9647894820490954)) (.seq (.w4 192044955344244238 64991473212002014 234407278597707809 59464485884860014) (.w4 103374835608782418 55947259849149290 134758127351570990 179374432294475070))) (.seq (.seq (.w4 123643520789974390 121110585301472594 95631400482966366 117874748397657978) (.w4 130537883781634774 204708614729703526 241858544122234679 92819085966122906)) (.seq (.w4 115760662464110514 282817705956150754 93664189485749870 58055951367739870) (.seq (.w4 103374852831512154 64954192817756982 117876225818821206 1485120354192030) (.w4 182470016984744194 180218036941034814 147568820840240118 134483575851127786)))))) (.seq (.seq (.seq (.seq (.w4 192040076161650302 133917606602151254 283518794997896638 204705445135979638) (.w4 247172197306404570 245094509969348866 103659789649382878 57211552224577666)) (.seq (.w4 62700473284100918 121958583594458334 291822882386547778 192182553111106662) (.w4 90709398086030690 184304393302247082 13441415050663322 183598566924943906))) (.seq (.seq (.w4 41736604546833734 70456809161626 125052720952706350 117876225960906442) (.w4 179656882286303958 192045208588456950 192886605632705550 102390218715238110)) (.seq (.w4 133773750959808378 194573681616422110 239925516999628831 40884242551735389) (.w4 244538926074234158 217232112180332094 182330976290934470 192603236521680998)))) (.seq (.seq (.seq (.w4 126034503368250726 133211711463165298 64952182768868002 283519757132043962) (.w4 312970927739180150 120823153091608877 120267487583864130 285486456842821534)) (.seq (.w4 114773206371341934 57211552153538262 103656310797834970 272401224825899898) (.w4 182473530525158182 180218036941034814 147568820840240118 130542926177178602))) (.seq (.seq (.w4 180642456966861954 195842101478495574 120544783477837310 260443408791833854) (.w4 134478752781373174 60027466027175626 133917580843616054 194576679551311738)) (.seq (.w4 237079525650373339 93241972725454630 87475695607678966 184726859193978274) (.seq (.w4 102390218715239870 90711249208942458 239468909333548286 46654479743517554) (.w4 15130154289273490 9362979507343062 312933918031813338 60027466027175626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121107733402945334 179797645542364226 130538124562599286 192182553118580602) (.w4 184299827842323810 126036358739073494 79595035143411386 188380811154099186)) (.seq (.w4 188101389287101546 194575202174964974 90009557973043894 111647948844895650) (.w4 92542468676717770 112385050070812526 67064443403700838 56931318448588930))) (.seq (.seq (.w4 103235055898134130 245096043316579206 262545949998783842 70418141742382) (.w4 133631127838333078 182469875316628702 180218036941034814 147568743528600582)) (.seq (.w4 184019873217319914 192182553054876802 184304393395310302 117870590704815698) (.w4 7814794218245834 130538072758754006 218254597983903846 93100505063033421)))) (.seq (.seq (.seq (.w4 202030118433525454 245097340393164530 147566939653217282 184726859193979882) (.w4 101686432461690302 90007248326957782 235496483331051226 233137815114028230)) (.seq (.w4 103232693665860566 147566939653213050 195839988347245546 122799396553957242) (.w4 52004209322138083 233139348417743598 183599541947007122 260154851411565894))) (.seq (.seq (.w4 46795217025828002 7674129577608494 283518773515455158 312933870772360310) (.w4 8099782194040334 29767316941246142 232711419326172870 90005607510904558)) (.seq (.w4 245416933236479674 102811559241783777 260861042894506354 260301524712228406) (.seq (.w4 184721653664521022 195840301887460706 117870590704815698 133213657252039498) (.w4 241716874738868926 291823165810606310 134762804570951386 134481772042585910)))))) (.seq (.seq (.seq (.seq (.w4 120401133043684762 284924469208882406 259872233986260994 29773944032530134) (.w4 180077728985059014 192040076114859010 184299827841668110 96475782463426046)) (.seq (.w4 7814794218245834 64954403185171158 133777229983452798 241262184868157910) (.w4 86349559486680482 272400563418498930 126596473979341606 132786067231152854))) (.seq (.seq (.w4 191336697976129334 291824746402745702 232715061519257214 83675559147443610) (.w4 71004264100072534 121249420079204118 90887171021414502 286014425376560821)) (.seq (.w4 24277219103153174 21469779187008814 21747998792158918 52990436795818146) (.w4 493609898935706 134763990112866006 133917232930165826 218498814109488574)))) (.seq (.seq (.seq (.w4 283519722818571086 194573694429369462 261842099254762795 293931724069471634) (.w4 285205458807492338 121250850386414102 101829549396795494 194573694641442494)) (.seq (.w4 260716207941263275 200206269123724458 46655647773433126 70418141742150) (.w4 285208598251903126 55810430806592294 179938352968044282 179797624067658754))) (.seq (.seq (.w4 123643520834540598 192886605632705550 7958336033984222 9788632055615058) (.w4 291819472132967078 194575202174963326 98449453175446827 24848075907963319)) (.seq (.w4 30617471211341386 103373852067434194 91134870304917494 195845120774049186) (.seq (.w4 194573630047718830 262545948832531026 179371649266425186 1618771193697274) (.w4 221450440118042790 180642070472098654 133639150929641630 246519194))))))))
def a17 : List (Nat × Nat) := [(636,626459624447889090954826350611),(1704,5172529494556993794647743479791694),(1481,5172640908555623901248396886917139),(2223,77077322958609817414017043),(1847,77076585034800372954529811),(1656,654745648210012742107766123733110460874771),(1454,131951864840211),(645,5152281749389398117319697194270739),(154,96718751551107552250355753),(2026,190088477435382876155293554892489396654373724810887187),(1866,9371869313137553973267),(1645,1188499515922457468946686877841),(176,1563313836039032231860837501462376105597620038326533996563),(1880,2074181660431806526403429040791663232036323347)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 192182540224765281 124911708760087907 5419812841655642 210755559307152250) (.w4 134759712164093882 5841780483759458 133631170965078018 239891114107667138)) (.seq (.w4 132788747378302250 126600038832478934 9218603994906782 192886704428613902) (.w4 192041815630353762 184721726719860602 182470137451582582 179797645542364154))) (.seq (.seq (.w4 291822882388907062 244784779605380846 238059782099799458 244392411684735962) (.w4 279718169812994838 15411229692726986 43003108965811394 46795217025828002)) (.seq (.w4 55100279364977966 182470266345030874 188386033891218422 192323294894429286) (.w4 195418097874437126 204706755009908462 134057966078729134 182712920106146262)))) (.seq (.seq (.seq (.w4 70963636017690 2182073196419702 120266126095748810 93666963987964354) (.w4 58055951316486066 103797048074372698 118718623671716730 249322707775848890)) (.seq (.w4 120688235442671294 121250820291367926 232713128695504998 195560257080856282) (.w4 134194301279999098 134480178543793586 194573441199443682 79033374937350587))) (.seq (.seq (.w4 59322713496028762 257762447293483606 133634319051199818 128989664055985038) (.w4 2744632402584090 126593845482299754 121250820291368254 133778084585742438)) (.seq (.w4 184442446515080954 133917683857163270 194573668732834826 15137086330012091) (.seq (.w4 133208039171231446 246079852735174330 182470205964360622 192321469633727862) (.w4 120549035564666598 180499915704307398 238585582724124378 73397428673121794)))))) (.seq (.seq (.seq (.seq (.w4 87333463470443094 256638565994270422 79594911714714138 11612039218007754) (.w4 15558937913001186 232715190376009078 44825996163616474 180499915659087590)) (.seq (.w4 194573694502637282 133068637699998139 77761136734444670 184019877523425430) (.w4 39058756901602310 180499915659087590 43285532115178906 31884873176785334))) (.seq (.seq (.w4 132927225847808062 37655153163177682 65656278216412166 86204355223029354) (.w4 121249093805083130 36245420353721578 39058756911695098 133917683857166074)) (.seq (.w4 291819489315066890 3174424515941786 43700143376242650 179797709924540194) (.w4 134194301317619814 134480178543793586 303614703300316898 72690217455070)))) (.seq (.seq (.seq (.w4 303929166779451590 66507742553768558 258048320384601794 76633677736248366) (.w4 65937761801014162 232576123411695194 121250833217033282 187960531539399914)) (.seq (.w4 195560257130796258 128987014210851962 245661364267450654 39058516608879074) (.w4 195418097874437678 134478761247968990 133210792461537018 112240995829257626))) (.seq (.seq (.w4 132935072736544814 202452123825706394 238621822572364986 21923662878016110) (.w4 228489560864787037 132929150004693198 256634812198093422 245660960507895670)) (.seq (.w4 121250901882374666 291819489315062790 55662868615864282 133917683857163514) (.seq (.w4 134900986554684426 21890886969562522 303641133443515426 21048090940873854) (.w4 126593678094565438 291824737812157418 134476368824828934 195418097958323286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194573668775694046 17381468534250311 4575216228835494 12034363082343854) (.w4 211125599929174 47365988197400578 34129306973570354 253688138408595190)) (.seq (.w4 133209375176073426 120549104331329222 182190157030431558 120969620326911350) (.w4 36245772448897494 134476368899015930 134197311887443030 134057966078727602))) (.seq (.seq (.w4 57493511563613594 123082215943511802 43984139741633662 243970864991902874) (.w4 8805277927673546 15553191159208774 195418097866441978 134057966122372830)) (.seq (.w4 133778084535410790 207764193033391866 88737398087162682 183741696775490954) (.w4 283521646851462254 202000978282353782 93803273370411562 120688235369532278)))) (.seq (.seq (.seq (.w4 195841852358070370 257661094770450298 66361396053215137 2466984121010610) (.w4 259453672468979302 257626210991934766 90431333257642598 179656882240428102)) (.seq (.w4 120967975354436982 193027325877359746 232716637632927074 101827436237231550) (.w4 184304393438039742 1767311636534682 46796423911638218 55098741989508210))) (.seq (.seq (.w4 121956178463497826 120967975252464698 133917580768123350 241720688646753806) (.w4 43177162516930426 244822247753320849 641988100296098 291820605930536962)) (.seq (.w4 235950486068596078 283519722688288190 26643957577225334 258186759955219326) (.seq (.w4 114777587431967922 27516118215756182 103230958499333714 134618124217813882) (.w4 134759957103187634 266910066270078506 43140101358952374 101831434782311678)))))) (.seq (.seq (.seq (.seq (.w4 120688235442671294 147568743529255938 192182677619020778 235950486068729186) (.w4 241719554862946774 194573441145970554 133637647693683867 68618865104979718)) (.seq (.w4 103373809093909574 57211552136758754 273666384788258830 59043488989779958) (.w4 121956178420631750 182330971816924478 184019873376177526 123641575169791214))) (.seq (.seq (.w4 195843316994608862 184304393438038686 16543274701133210 203725561241738502) (.w4 38211273951872198 46655664997597186 134764496912711694 182049428175656002)) (.seq (.w4 194573681667937342 307622477979913582 28219290247567509 63265312923387166) (.w4 251997626232150050 57211526395267722 122794422906456950 89020084434050306)))) (.seq (.seq (.seq (.w4 259449669416722982 182472740108960358 179797645542362470 120967975258230134) (.w4 192182553119493562 235950486068729186 283521646955535062 8237079408874614)) (.seq (.w4 194573441246108826 92396542751053815 85078979303246438 134760253319355650) (.w4 215824788882392618 232713540949708134 128993284855635834 134897357422395626))) (.seq (.seq (.w4 194573441246105306 281686136877258743 46795324399878150 120972588119164206) (.w4 21046132351637974 281727205232807438 264381657654565905 95493691014584838)) (.seq (.w4 103232710845728462 134760253441510274 32167112517551658 8237079607316170) (.seq (.w4 126601232826040398 179374432294475070 188101402272402806 184722070317108974) (.w4 232716637632925114 283523046987208126 257661094613292150 0))))))))
def a18 : List (Nat × Nat) := [(1653,16107405331),(1454,16307791058702603378845),(82,3184697348772158505688031316656147),(2038,41875550150667597819465159916940058641),(1619,4077242232619620376817397597011987),(110,1144046260438171667),(1745,61964569486687250307850259),(306,4868285912583862840295921495031827),(2185,2810220602643468963738666263037015094617841677),(2001,39879760857481438283719271127732871182),(1830,9372026932526301315091)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 260437456171110089 47085041664331510 11892319913968802 133917606602146118) (.w4 306845643988341878 197249755447626626 261703096964548202 79588958836426494)) (.seq (.w4 120688235465475758 291822882386153570 187960531539530986 195841852366591202) (.w4 194575202174962334 124907229112473339 134482210125975238 192886605568874966))) (.seq (.seq (.w4 247105783143796446 87331672490842681 46654479801851722 123646789247769454) (.w4 95637100004183774 44967420850020218 134481772044685002 12737654533100954)) (.seq (.w4 1337472159515114 30055500604575138 41737334690480630 46655905466482694) (.w4 260442021779276354 182473693593274850 123643370508194794 95637099909158230)))) (.seq (.seq (.seq (.w4 133209405142015866 89579731425761018 291822882331362950 15558869309525358) (.w4 134900986646564570 197392639446586778 179374432278354042 283518588993867126)) (.seq (.w4 220504138701411446 68615248863892901 69316715795519738 89023189504296718) (.w4 55100421181214450 10488630304640514 257623651128642034 120687887605504562))) (.seq (.seq (.w4 134480423503990134 134900965171727726 184304393395311746 68722941882073530) (.w4 87329636717239578 15411259758024726 203725561241738502 120261229663028422)) (.seq (.w4 46656094448320514 273531454024515654 179516234947829346 121250910515696626) (.seq (.w4 232713128695373926 192604765584561490 259453612208753162 194573681610392166) (.w4 71996616426954147 57211552197446362 187960664585210042 242883697151775970)))))) (.seq (.seq (.seq (.seq (.w4 221311794282962201 133349270692366086 209214323280904294 41729122713672358) (.w4 70379484283266 301534125441353014 77337627232110798 266911363326614262)) (.seq (.w4 245661346835930318 182470219042851338 182330903152366574 183879277621742966) (.w4 232713128645170286 193027325877359746 133917606602151254 126598995299341758))) (.seq (.seq (.w4 3561119701339838 314487295903075678 104359035992479314 86484949731706466) (.w4 89868885772142998 284082367832197554 227791542718758914 128993404962669822)) (.seq (.w4 126593639220448958 187960664784047478 184725055370368226 133917606602151278) (.w4 55667301168256446 46626791138070254 7254120506263050 125049310821682902)))) (.seq (.seq (.seq (.w4 307731578637060598 202035817995503774 56931211068508146 63122672693610098) (.w4 60167705288574710 120688235442671306 121250820291367926 184723569307361382)) (.seq (.w4 192886605632705550 184304393395310302 245659079198311982 228388861138243322) (.w4 186128384281090297 57774682507381474 179374432294476770 120969624621878646))) (.seq (.seq (.w4 58760828590953602 283519349134790334 240979709164065910 11470107713015202) (.w4 132787763848479038 133774674477911414 184299827842457466 262799431448991130)) (.seq (.w4 133070969659263450 180081955315056838 120967975195579394 120545745616571834) (.seq (.w4 194575202174962342 121111710686971526 32194682133086414 20345129326418737) (.w4 32162628762935194 55669173722618562 184299514254793882 182330971830157754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133778084522823406 236794347119285658 229337907285657746 120831674544359210) (.w4 273954796275042218 66219193948768234 93664189481815282 66500402490182726)) (.seq (.w4 57211560777812758 103797069725763234 212728555551132538 132788932227965018) (.w4 291822882331497790 126034112522163422 180499915648865718 90571950472761058))) (.seq (.seq (.w4 212414998369865434 56931296990665762 120684786486806106 194576954429347054) (.w4 306034546955683627 59464224075619474 103374732529567666 6825770530839414)) (.seq (.w4 256638870950972878 77902015956714790 180220193016973462 183877228818011142) (.w4 36245772492674158 117869615922089702 227502233762601686 280428351177166538)))) (.seq (.seq (.seq (.w4 180499915594993370 134056570130340310 212409870178914030 56931296990665762) (.w4 120684258189706842 194576954429347054 237074384578321563 65797621318223674)) (.seq (.w4 85081805520442838 205836730928629655 58057076646938458 201052626870274954) (.w4 57212965235788870 55947259836696470 188380828403435162 134480423407391966))) (.seq (.seq (.w4 196545896286852534 195414086389664270 179374432360271218 133778359397850266) (.w4 128989999202111198 15555557861687530 194573441246108118 106334703783806619)) (.seq (.w4 57213042557127870 237075131761756514 89024083004164910 133068637472624122) (.seq (.w4 60591425147046086 227505845748302058 147569095672662542 188386033891218410) (.w4 188523601752167530 64534102144782062 133778359397850266 15555583587716830)))))) (.seq (.seq (.seq (.seq (.w4 64569260693199318 93803565428180965 212728555594128246 132788932051541786) (.w4 133915566585089398 241720233410237450 90008952303097242 57212497117776278)) (.seq (.w4 182750783406807578 41735157370787762 74163354141226 179797709842488446) (.w4 36245772492677222 21044349802446910 257204702909238798 257625936056618382))) (.seq (.seq (.w4 180499915702209814 191338089492319970 232715374912405946 180081791827345603) (.w4 65204818137388034 93803556830911550 267897603886091146 147566939589642758)) (.seq (.w4 196689545704182762 195418098015606198 194573514101558550 202172110074845087) (.w4 81560233042975314 103795660800198706 97748321302023042 212726798908984206)))) (.seq (.seq (.seq (.w4 187960664625187186 180784405696419042 117868752623441334 122090245866724054) (.w4 133917683857162302 128990011938509834 194573441246101738 19915795586261299)) (.seq (.w4 132926959348679326 212728787539790190 180360586852633094 212765835933584782) (.w4 134756353458247377 134619271059934958 122097620412866866 241720233525319090))) (.seq (.seq (.w4 179374432350179038 232713519376438590 6866890474456874 245946313821461609) (.w4 116607174753721378 97745215863065686 58055951323302530 103233514004874858)) (.seq (.w4 92819528320355206 6828484984641494 8237079684781982 21048103773736306) (.seq (.w4 64531864297080066 180218036951649806 291822882386153570 195560257072600302) (.w4 195418097866445946 241720233525317358 134057966078725850 60134810))))))))
def a19 : List (Nat × Nat) := [(1725,1067168394570258709771348861085),(452,7563872218935028072467),(1712,507602871795553560619720622099),(110,139654083379219),(1830,120599796388053415902314515),(485,6066149823391374260407009656239004255035064344),(1616,631411082373494641951615729683),(1903,2028473717273983950991653267988494),(1511,1563313835034093756424633805579926840758845659861724848142),(458,631421963111699544335310127123)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64570424571527609 93106883074530477 202031651736847970 212450739928374306) (.w4 179374432294475070 195560493450202486 117873640296224202 79590728560614102)) (.seq (.w4 22977485730549466 17100294194136382 88457254619513182 202173072091844006) (.w4 93667595546074286 57774510702528562 79589139263064966 121250850386283022))) (.seq (.seq (.w4 241720233410633830 232716882445271482 256742453888749274 120400923472495714) (.w4 10773360768778566 121250910517923518 126034503301275750 180499915659087590)) (.seq (.w4 10807540248678114 113933501632944657 57493173230569882 267896796287140730) (.w4 102671792594818670 191339098872159050 121250820291366246 196264395544141926)))) (.seq (.seq (.seq (.w4 241720233468302458 195418097834855778 28781977281467802 34692965569201110) (.w4 193162204929262066 90009799472254678 182049428178275754 133073164481139774)) (.seq (.w4 133917683857162306 38532825354408970 28780818532467177 122793920424516826) (.w4 120261358712856422 253399748537289494 97744107761505902 57211552153536918))) (.seq (.seq (.w4 212446393422383990 10770113680705206 68472853313428262 120549104226075874) (.w4 241720233525315370 179374432294475070 120969624621878646 15555338731067862)) (.seq (.w4 196264395551740946 134194301279999098 134480178543793586 78146460906753762) (.seq (.w4 79031661189072466 134056127708991174 46343967541628618 43700143385417690) (.w4 179797709924540194 195418097866447318 134056561667804894 15416988110001562)))))) (.seq (.seq (.seq (.seq (.w4 43982189730529766 133071403387650850 237076368739863954 267197996537683562) (.w4 65797019999472218 291546591321198294 182468243237178622 183877228818009446)) (.seq (.w4 180784405696418926 133917683857163270 128989999159251978 90711459614753054) (.w4 64537044033801918 201506836869611962 71993360893157169 57211552197446362))) (.seq (.seq (.w4 125047618561181882 183879277462361694 188523606050804846 133917348906867158) (.w4 132788588494525450 15553461977547002 201506836869091034 66499333192093389)) (.seq (.w4 56932392299337986 88737398262932178 120260216055074502 68470121707406910) (.w4 191338183969677090 179374432349523302 195560257171950958 134194301279999098)))) (.seq (.seq (.seq (.w4 134480178543793586 90705618455301858 64537044033801918 247809470538514874) (.w4 266211459772914813 122232864551535842 92682871174926022 110975059393715818)) (.seq (.w4 291539453093546586 120689957637524734 195561841973726582 133917683857163270) (.w4 128989999159251978 8800145408327966 133771457335730278 201469389106384586))) (.seq (.seq (.w4 46093033010927199 37789731711812746 182048053879964890 15555338731067862) (.w4 64528445617013766 41167328284450918 42010151059653942 182748919267656746)) (.seq (.w4 182471670663415026 195418098011804662 194573668775694046 134617132250203315) (.seq (.w4 133071352057365730 57212200714439258 89020032921572686 42010151055197362) (.w4 201469530700584010 179795824478326474 180784405696417142 195418097866446170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134056561667804894 132788588379049554 15553461977547002 225221315241250522) (.w4 308993225290089258 182468161616682410 180786209520030710 133917683857167706)) (.seq (.w4 42332737535284234 76634816068919181 124344278978201178 1061804229594822) (.w4 43700143385415002 10069832271333274 45115270640766654 180499915659087590))) (.seq (.seq (.w4 286934492301954786 56509896417281313 132930666117530810 37655153178384970) (.w4 65797020013366354 89020032921568858 232715190217149798 128987014213864958)) (.seq (.w4 8800145408327966 133771457335730278 134194571685858702 134057966078727602) (.w4 194573681680122454 106615912631012435 61012409232197762 120260216251420358)))) (.seq (.seq (.seq (.w4 45109751663370202 191336478929784206 232713541003841634 133917683857166042) (.w4 64534076328055818 267754826177091167 52005094028676518 267613839617498874)) (.seq (.w4 56225874535717502 192321478077383730 124488272137356294 232716882445272290) (.w4 128986129342598894 133920114807341298 194578483378197514 100278898680962503))) (.seq (.seq (.w4 106612150163147726 93241427209553490 125892400009649642 179374432294475070) (.w4 187960664784047478 43986093847806394 232715585468436166 134056540192968414)) (.seq (.w4 268148323658829550 283374934990718418 134194301339901058 132786041579312562) (.seq (.w4 120547167196618378 225779420562134426 62558881080741210 78180956882141194) (.w4 193304299685614666 269446033927245282 258748636226850142 121250833208774346)))))) (.seq (.seq (.seq (.seq (.w4 15557108304257126 195418098011804690 133068637529507626 133918822086155030) (.w4 134478761204454410 13441415000200602 274227578046319986 62559675500268894)) (.seq (.w4 191762823018776154 51021417681586686 120260185977330734 204000413184491954) (.w4 56230702104517670 121250833208771634 15555338782056550 196264395551740946))) (.seq (.seq (.w4 120543628052600154 45110091025941730 244535490040631014 232715585468439738) (.w4 133775073806192350 2330343190533530 123077701796823246 242245393076527206)) (.seq (.w4 84661435439841282 288870195325633662 43981571244236902 133917683857163522) (.w4 89022399302276106 256607020517890518 182473547638965366 43981571336901622)))) (.seq (.seq (.seq (.w4 133917683857163522 194573681617343498 17381103451151987 84654653671670766) (.w4 291827997723526278 45110425950422022 180499915659087590 194577040282160866)) (.seq (.w4 4259893736049122 26532703802425738 281554319828910398 42995455175106770) (.w4 634557833609770 46655922846367746 132934926675544422 92823909202464158))) (.seq (.seq (.w4 62701396492224234 291546591321198294 179938374442880370 291822882386546022) (.w4 196684331676538090 133068637529511370 243975898611649934 117030323378787934)) (.seq (.w4 258746862567362294 134197299021809450 180782812212696498 194573660032143074) (.seq (.w4 84094027514680699 31738028177821426 2330344313654866 43989370732478706) (.w4 232715585468436166 32447728574991614 306632908768353466 0))))))))
def a20 : List (Nat × Nat) := [(458,1080976067197927443),(1431,1080976070419152915),(1838,1080976065050296339),(1801,1080976069144084499),(230,5172492351516237787199094764462099),(1721,33617392498401815117055377371928340551199979888654),(1948,23386847568267032287825033577241382582689204387852),(1374,8855355977125272748051),(2178,190835578569432277888505852874362067288218398974271507)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195418098118233837 134057974712045278 306637740671041978 115624868379821249) (.w4 74163385468102 247488297293517858 116319996060311154 57213867200023550)) (.seq (.w4 132794717559133562 134759716395753994 122091147913010214 243972496996506810) (.w4 134194301160986206 180501345825920434 188386033890692834 133778084535407854))) (.seq (.seq (.w4 64563797494273434 68050683847706425 217934893465142838 133074762261012070) (.w4 115482962668751054 282815919380962922 111115805498611310 106610432061278822)) (.seq (.w4 56928565375732362 57211552154585706 103234811155387874 103374848537070474) (.w4 306324693526978490 235949317752687894 147566939653216982 134483575851127786)))) (.seq (.seq (.seq (.w4 184721799826312558 195840301886672314 133211316355402254 64533762934636986) (.w4 242849851851642266 60167705299819167 239750363723140622 232718342734291646)) (.seq (.w4 283521307450871514 312970927582549110 6938815007628097 180073841873460742) (.w4 79628171952985090 46654587153882481 232713128521433202 192605143477060026))) (.seq (.seq (.w4 21042223923269342 194573681783934478 123075889436597479 124911295392224666) (.w4 3590225565257050 70491194203366 8237079645980886 125052751097823310)) (.seq (.w4 192040076106997690 133917606602151278 94930070967880522 93803741550806618) (.seq (.w4 120688033597426570 191338089492321726 306318293816908294 184304393438038686) (.w4 121249428599019990 126594012933333094 4052140707750590 94786700666804853)))))) (.seq (.seq (.seq (.seq (.w4 125753006964940002 66501991689035346 197528760810545070 21040377027829082) (.w4 126034112471830030 122093857989004730 117870749831209662 57213042542577586)) (.seq (.w4 103654923314858874 202031832126524658 147569233099953282 56935467485959146) (.w4 241719554965834614 15558594363334522 64537044138528474 41588293958735258))) (.seq (.seq (.w4 122231928133059906 251147944314604906 134480144196771770 133917606602149230) (.w4 57774661077502794 124906314176465794 56935467311503750 103373431189605238)) (.seq (.w4 184304393301991938 133771457492354858 194576954529353078 80715649145543175) (.w4 24981649483697870 122656249495097042 224969006307155050 4715055909506410)))) (.seq (.seq (.seq (.w4 197532918328524802 234401961256228930 202028787052906118 86345432048012530) (.w4 56930253282019186 103797048073848434 101686432657116026 191339992245144222)) (.seq (.w4 180218036941034494 291822882386153570 133778084522824942 192041940019908094) (.w4 195840301887329646 194571547065393018 13441414978970302 15276530851971618))) (.seq (.seq (.w4 203725561262578734 34270173306355762 492583356924830 191479814729172274) (.w4 182330903152366658 123641729880100206 192886605632705550 122091740562394846)) (.seq (.w4 132788588661113430 133771457547403514 235952337145235006 46942577600529311) (.seq (.w4 263672966481772598 56234112063571190 193025238624832878 192886605632705550) (.w4 235948368641855198 134484220101198422 16967557428909466 126034524706773650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 192605117760340410 64533762795312490 312935743274811822 121252654229258723) (.w4 239505958724640870 3588808143995361 179797710024021938 192605117760345454)) (.seq (.w4 312930447580403050 132794502663573230 89023662015316218 121249428874006262) (.w4 195843316887527526 194571547065393018 93105083544804051 282820948647282246))) (.seq (.seq (.w4 31039988610172150 89020032844238550 120967571645206262 192041940122802646) (.w4 312930447638073054 90712619245965038 184304393336589150 10066666769418026)) (.seq (.w4 235955304960295162 227615076608970458 13165348233740646 245241415052758722) (.w4 260579520664110734 17663012239246474 211117007241586 46796647250198530)))) (.seq (.seq (.seq (.w4 259596140771607854 179797615479686718 183736491332015162 133778084522824814) (.w4 180642457030561278 192886609928066390 21044053590085342 132788944977207998)) (.seq (.w4 283522871076258042 15557430315652214 28220462966151043 239325823642832626) (.w4 192182553057106250 184299827842323810 117032127191518802 194573655736782582))) (.seq (.seq (.w4 13165215092218187 17663145566077730 19493415801258354 46655905466482694) (.w4 133630706931276106 89025143855320774 180219922461298422 120967571523179526)) (.seq (.w4 133917585116174806 312930447569393086 102389291107946222 64533762934640318) (.seq (.w4 8796400232497594 194573660237406310 23292778255652739 493317841683102) (.w4 18648290830779566 241575995595883766 180079184998763930 126034524833125382)))))) (.seq (.seq (.seq (.seq (.w4 128995458062161238 184304393308274974 8800145408329514 15558693247716878) (.w4 79981451324231386 93100333415598338 117031904107234898 197534550467480034)) (.seq (.w4 102389291109911902 126593639230672574 120967975354436982 15555338731067862) (.w4 184304393395311746 312933531423409962 88743006205352498 291822882343028970))) (.seq (.seq (.w4 184304393302248802 239332144570537370 70383815427386 192886605464404306) (.w4 63687400720597319 120545350572510582 133498847329812799 31740381920304410)) (.seq (.w4 291822882333721466 184304393395311746 31774565423191450 28221974787329741) (.w4 46522430820388318 126034121159418234 192886605632705550 291819442070422082)))) (.seq (.seq (.seq (.w4 134759716459448802 133912070220358150 123641987581154422 232713128580023942) (.w4 133771457295224162 312935743274811822 13165215092218911 19358596597874726)) (.seq (.w4 221450491626324470 70375204783266 182473882489783602 179656908054008810) (.w4 122095636094325750 134757113634295178 120967644589924870 133912070220352866))) (.seq (.seq (.w4 21042047783212150 90287172773152554 15554239219302830 90327833193025242) (.w4 27515757590807285 44692199213170698 90005701888772614 182330920332760130)) (.seq (.w4 306459993354472958 120545350415882802 184299827673366846 312930447510408942) (.seq (.w4 194573660032141098 235390683156814294 46515464447135474 192599727521079674) (.w4 20345219368293738 89025367007366738 306459993418829530 100877681450746174))))))))
def a21 : List (Nat × Nat) := [(458,131955086065683),(1703,631413500741804853006857134237),(2223,131945690677267),(1744,8397548991528153544684523339620494),(565,1272650117604257595472849559566),(1676,131947838308371),(1701,549703715123957124734457724947),(149,131951059533843),(570,61964569405607062710616083),(81,10662727021497342599187),(79,87050222884468381880401939),(225,42374274322887669892136604997733572627),(639,1080968918224707603),(716,10160179505217877504604825470711131023636342046292589829654511523691913232)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134481870807829297 120965664681692602 232715374807420258 261105973060372266) (.w4 208784439910140274 15270547931072070 263678876357696306 1759615905367194)) (.seq (.w4 70375187219618 182467577477924162 180642053292102634 128986528814011734) (.w4 182052503476699378 134759716535345050 133912070220358150 123641987581154422))) (.seq (.seq (.w4 120965840538641086 15552134673144278 261104491394043610 17387558849282398) (.w4 1338730611543794 70426742825330 18508261805326346 41454493996358982)) (.seq (.w4 134759716395090118 7248240781233746 20336917117603186 180079090400042234) (.w4 291824669092811778 15555574942338798 192886605621956026 312935743322001118)))) (.seq (.seq (.seq (.w4 21042047770237490 7361500073887530 247211774218536458 124906236783952078) (.w4 134760223283812418 260014960097958538 58765866529135850 235947041437584038)) (.seq (.w4 192605139249341118 64533762795315066 180219849374237114 232715374913069158) (.w4 133351358036869563 260720305340353822 123077710514425558 15694637352816322))) (.seq (.seq (.w4 108297993428998274 27654927270873274 244390663600539242 89441747130324042) (.w4 181627280136537294 248754925985271262 121250833206154306 184019873275647210)) (.seq (.w4 8659407838976470 9925929276218070 36949107702833254 44825364687033690) (.w4 195418097957932794 133071386364415710 15834274257278362 180360591233320354))))) (.seq (.seq (.seq (.seq (.w4 184020015005766642 63269151626597786 57213858623326526 133492662384402042) (.w4 91271407386433686 77339044569483802 108297594131776498 38071253884274874)) (.seq (.w4 134758874645732130 255795962141153250 35678226795922506 70375201637130) (.w4 133069702612583730 179797645542364226 188380828447740982 232713128691307626))) (.seq (.seq (.w4 10351582008512190 15560398087196242 196259555108785866 134898250714781134) (.w4 133917683857166062 78924484512388106 220750828641519765 182750027469496086)) (.seq (.w4 244391922003281514 46799005186850822 1056946554471726 44827297483916514) (.w4 179797709924664882 184019877574806902 241716900514431082 133208507593982246)))) (.seq (.seq (.seq (.w4 192321881713218578 180499915659087590 71110024575651554 56930519693592418) (.w4 191335787348560490 121250820291366246 195560677985689702 28084002209109114)) (.seq (.w4 297311760353532830 57493658504333462 223569096017775326 56366697934429850) (.w4 126033532611403546 121250833208772802 3736645341221994 10351582008512190))) (.seq (.seq (.w4 180781368993456230 134199064344855578 134057966078727602 125752434506175898) (.w4 57210718901701822 220191400572817110 15696338203643166 35818187064280050)) (.seq (.w4 41729509258756098 248477612706825386 181200837043227438 134759957052855346) (.seq (.w4 179375497565635878 179656908054008814 232715052778198006 128986223982870634) (.w4 36949107850543386 78887036746798538 134476038085084722 180499915659087590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 35858813074738914 120262299129939869 27802210271039182 30477940518882170) (.w4 15835696985479774 257485799843499766 42996481831273678 193162694566937762)) (.seq (.w4 256634812163624398 133068388352591154 182049428175656002 184020014951240766) (.w4 180777606707744110 249322454431106074 192318093742774742 132788227648982366))) (.seq (.seq (.w4 133216938357489910 195418097957930234 194573668775694046 220749222311396347) (.w4 78604376280862082 244390676500125870 3590251325227026 43980497366489050)) (.seq (.w4 44833361897524618 179516234947954226 183879277462885366 9922106860442734) (.w4 134475797562071766 180499915659087590 78885215613685474 15555355794411198)))) (.seq (.seq (.seq (.w4 35858813074874470 238802271381556949 12458847783685873 155165110428048246) (.w4 153760364063953130 152915964902707454 152071570036560150 151508671622091062)) (.seq (.w4 133495776269242702 122794315678810970 157138214110567042 180219849373581758) (.w4 149538157805244610 147989993892155534 147708497469313130 191337148924106026))) (.seq (.seq (.w4 184019873275646962 133209886238903890 46936796368276986 12878762232578510) (.w4 211525030707202 158404864414909606 161078953981841830 163190080733778418)) (.seq (.w4 164878982160388654 167412334237127262 170086423827649194 173041992690111226) (.seq (.w4 175293874110665542 256921660308788102 177264615470730590 178390820412789698) (.w4 188101522422699246 172479528076645214 101969874480858210 493721557603054)))))) (.seq (.seq (.seq (.seq (.w4 195418097836169710 132789666667365954 182473530475741430 291819484909605878) (.w4 195559922130682298 182049569899746362 180499915659874978 159389309528507418)) (.seq (.w4 159425894116299890 3595014341460453 159388927152554818 71801132352798) (.w4 182748910715994122 493803164212358 56366697891305966 35821537024614170))) (.seq (.seq (.w4 134199064293084510 180778431346054578 179375497458816010 182330976166941678) (.w4 132785934296616686 126593686680830198 78924484402028646 90994025470958873)) (.seq (.w4 59043489035652822 134478370361776638 232712505864819842 192044882183656894) (.w4 283515986197024478 15551756727424118 191445314468388966 118150545522101730)))) (.seq (.seq (.seq (.w4 293937002686513154 262268387745923866 180218109872638498 123641575157470214) (.w4 192182553156455210 134898585750014798 10351582179303222 134474934387679098)) (.seq (.w4 3735481405345502 182471640487895142 259029706573060606 187960531539530986) (.w4 214949235227301090 307590484676248418 39758415659210746 191474776689147986))) (.seq (.seq (.w4 234124815791885794 281127249767898318 192180147847108678 133920372560565262) (.w4 184301378261027626 179516234946382018 182330976166941682 132785934296616686)) (.seq (.w4 128986223982870774 15560398195851546 14003956764218778 351845886793366) (.seq (.w4 3594383007220898 203015238018729166 179797619771774018 2187300310683022) (.w4 36945293906346862 133917683857163522 189109258 0))))))))
def a22 : List (Nat × Nat) := [(110,16106651667),(1989,1190965420591971324253786325011),(1696,133593313609374690680717331),(1840,39549036084578883707626478119276363822),(560,131951059386387),(1442,4103663814687820154539008726728601089026973713)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126593484781324481 194573681506984038 251993520407090827 73537590429288042) (.w4 85216658936761690 13163063421245614 53975509075952994 235102552191995606)) (.seq (.w4 41730321008107458 70388187333162 203015250778332286 134898585571892946) (.w4 179797619717116994 188523472903015798 8659407838976470 9925929276218070))) (.seq (.seq (.w4 180781029691039846 196545870528447514 45110228343002458 180499915659087590) (.w4 277645818070501570 256916300062327905 280139690720565742 179797709916408658)) (.seq (.w4 3736645339649082 10351582008512190 134475797566922854 133917683857162302) (.w4 78889300133352458 103239359633850823 60870709670906586 277608755655575238)))) (.seq (.seq (.seq (.w4 124343433029033102 203015250973229058 45106852622304110 195418098011799614) (.w4 180501345735610078 147568743539479618 3736645295084522 10351582008512190)) (.seq (.w4 194570052516908558 134722089304264078 120409522224570282 46663073890762754) (.w4 55809202357470410 128986172343389946 100562572647923994 283518588846807510))) (.seq (.seq (.w4 241717763804042358 15560398195851558 30335445319914906 117308774739807986) (.w4 285774709387364838 124908337212889738 123219371375793474 101829549365725378)) (.seq (.w4 259175461676714654 43144748352603714 3729807705571622 134475144989183502) (.seq (.w4 133069097150385886 194570705205008854 87898561075386523 79012480223774) (.w4 133069097185117486 100562572647927158 133917585116175062 134761769623950782)))))) (.seq (.seq (.seq (.seq (.w4 232709752715812782 15555355794411198 194570705205010534 297309690121586883) (.w4 78891718206495418 100562572687117686 283518777883037406 134757865459750006)) (.seq (.w4 232709752715812782 291823045435920062 134475144751812322 207525472200922522) (.w4 70392405361990 71248403947257914 69038139753826094 91129549004277338))) (.seq (.seq (.w4 273811988527389370 1626575095530718 78887036768816474 285349370124113670) (.w4 195839322544342218 180642431261283690 184721022345224058 128987035631424630)) (.seq (.w4 3729846360283862 182470016983826726 134483575851127798 15558594304349594) (.w4 75930604641091831 57212127725422710 79171303327729398 183741696775491270)))) (.seq (.seq (.seq (.w4 133911984527316078 211921411008173066 30505703180410393 121112243070508661) (.w4 133917683857165666 223393853901442810 38076046979701350 50739977077066186)) (.seq (.w4 7108439535453690 121250910517788926 120548760617427046 54259930497745142) (.w4 133631673270207562 180778577420419938 27379310725370946 44826305276346370))) (.seq (.seq (.w4 36240558274971186 180499915659087590 211884405569949422 271097243909292474) (.w4 133631901026944678 27374715113112418 44826305276346370 179797709924664882)) (.seq (.w4 36245772492669174 180499915659087590 211881630910710370 194573681617342154) (.seq (.w4 42576670208066811 56373909171407722 121252723085347666 196258902322126950) (.w4 195418097866446286 194573681660595934 71115732518768126 71994821182031714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78603633204464346 291822882331494578 121110237465613550 134481029070227635) (.w4 71115732420466074 56930498218755938 214839446232041202 124342784326960246)) (.seq (.w4 265924908284575746 132928947972935138 59886599707101394 120688235442670962) (.w4 147568820840371190 183882434263847914 8659034390074478 134194301272659382))) (.seq (.seq (.w4 121954542080169394 211881630910710370 194573681617342154 114315853540691454) (.w4 223428268324358018 202036062851238862 99293551579301630 57774476372282074)) (.seq (.w4 103374848536544858 134619520136845426 46379503077756418 179374432294475070) (.w4 188523601756228982 195555004322486742 134194301272659402 121954542080169394)))) (.seq (.seq (.seq (.w4 133214498842542690 241718004322602722 132786075933933822 194570052516906662) (.w4 7531064131229607 193585774866273354 134480157114176902 134199064387977658)) (.seq (.w4 132791328683529650 117312587653420442 25970140503411238 223527109556765374) (.w4 133633318347545194 122935091605081846 232715375059602806 110697590538731962))) (.seq (.seq (.w4 261846170946701658 126172887160265606 180360586907943858 15555252832375866) (.w4 194575541338314074 124348985202019838 56937370074682990 73678315091592802)) (.seq (.w4 132928982476594354 27938120277099234 7389446181028798 46655914056417294) (.seq (.w4 241720572768360358 132786093000294638 121949688684152486 120688235396798342) (.w4 183879002609492070 15558594316932198 195560742294588770 196545896286852554)))))) (.seq (.seq (.seq (.seq (.w4 194573668775694046 244393996527638407 134758874645727334 121246761641512414) (.w4 20905132861628518 132786294909109506 134194301269254506 134480178543793586)) (.seq (.w4 133069084291174114 46415288521659802 76916295340597133 244391810371489274) (.w4 43283334051335626 33712205685790694 41728719020425558 70375187218446))) (.seq (.seq (.w4 46655905510524218 179375497559082278 182330971871974386 123219362851261814) (.w4 55803052114644322 300971171163997038 195418097866445842 134056561667804894)) (.seq (.w4 194573638597416838 295866801377181942 493721561531926 181627280136543126) (.w4 179797710081819938 45107002854282294 133917683857168262 134476373202899978)))) (.seq (.seq (.seq (.w4 291819493605840282 124208089029902778 225110933408651226 1761024808390358) (.w4 214780615923678 46655905705426946 58618579128099254 179656877991333574)) (.seq (.w4 120972776969016310 180777568045177302 184442468003681750 134194571717580122) (.w4 134057966078727602 134897825459144242 46414652872922522 121676533211797161))) (.seq (.seq (.w4 61996764219247962 86203448990173450 125750971004684670 214983048267632342) (.w4 70375298766210 15271441311793694 295627909900734198 46376724043210814)) (.seq (.w4 55803357158510270 121250833208774394 232715057131626598 180777568045174190) (.seq (.w4 36245772507092438 45106839631236494 133917683857168262 194573681617343498) (.w4 57774661022815347 257620043397924534 100701240012249298 60487774853865242))))))))
def a23 : List (Nat × Nat) := [(433,120598652541302058610057373),(11,9924924834535348502547),(61,16107307027),(216,94905362794664010656882707),(556,1067181390301445118555084406803),(198,77077876451008411643256851),(1505,131955085918227),(1308,139654084526099),(429,7040633967616306578786221684177251611431716090313499869157445480936235027)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121250820291364533 196680904333795430 133917683857167818 211884014727926794) (.w4 194573690253938174 256214627151939255 97604474167040746 75648734358735486)) (.seq (.w4 8943189333315038 248757623182526134 147572162267649342 188523481492820970) (.w4 20900623146620342 134199661262078394 134057966078727602 133069084265352942))) (.seq (.seq (.w4 89480959958390170 237918470049045781 283237350082939330 121252722880747730) (.w4 211886256590495846 124204894419752050 211160129279962 179377030749947186)) (.seq (.w4 43282260203081058 46654479576142922 36245772494246930 134195924765970158) (.w4 134057966078727602 62700356138014106 256643707152827994 225814526402957046)))) (.seq (.seq (.seq (.w4 43283334052511998 34840334641207550 70375225491506 133070024735130930) (.w4 179655086987088962 188526771379573750 120542133586955630 196264429896663286)) (.seq (.w4 211881665289721178 180499915659087590 184160941430476514 112803787935353327) (.w4 223561571391573718 134764694326415038 121251421681025958 20900623191580774))) (.seq (.seq (.w4 134199661262078394 126035929242473906 134055187151131762 132751743100194542) (.w4 123075150686657454 56366951277462450 181766303812095482 15276719822936002)) (.seq (.w4 33715633030237910 13018756736162918 41729977457903062 70375187088138) (.w4 36241327076738362 182049428178273050 232715186081043518 20905386261941678))))) (.seq (.seq (.seq (.seq (.w4 134199661262078394 126035929242473906 89440016140670066 27977513728151266) (.w4 30618222965886673 215541217941326558 52005141271484354 240592482282832706)) (.seq (.w4 91129549011355062 42858643392766034 13019688730566850 27374753645659606) (.w4 15270019634233358 46655905510261706 295626836092587602 11329640552535842))) (.seq (.seq (.w4 121950375863193322 45111985099966958 195418098030019154 180781390635930746) (.w4 120687964814644234 182190234383619054 188523614737470526 123222772964724462)) (.seq (.w4 83813247215698362 230178093066689458 8374574314491598 38211437335610826) (.w4 123643447819965494 40041003163784530 494198311421278 243550018318835298)))) (.seq (.seq (.seq (.w4 71642447545762 44966570482009390 185428897456918218 133632927513123466) (.w4 184725252888796298 95921504041768382 232711230408429254 134475144769372406)) (.seq (.w4 194576043896147678 132899726184617026 243412837031674230 8940883015698194) (.w4 50743297108811362 70963636018502 222436972616418606 237782590212604498))) (.seq (.seq (.w4 133632927623091350 239187474130476638 121250833208774342 184721632218521702) (.w4 133917580869699206 184304393302250942 134898585551181702 273564430908195258)) (.seq (.w4 14568260656631377 21746667298949022 209206652265500366 79446765308415682) (.seq (.w4 261708538634633222 125049070226048166 191479462623911238 179514349554833126) (.w4 183879277621742966 188523606050804846 193023258543328622 95918484746212694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133920067631252066 179796245340816946 232712505919603130 283515934556358318) (.w4 206432649034798198 63655589078440365 283518597484060586 134898585551180918)) (.seq (.w4 100562873347408314 228883045460154838 57778389071104666 68611649653644570) (.w4 6970442126919430 285208215978049774 132932942231965390 88179293004564198))) (.seq (.seq (.w4 30473744515796726 14995292296512574 27374714991871050 211116972638594) (.w4 46655905510129666 180077681593226986 179797624067527662 291822882388907062)) (.seq (.w4 58763538645192046 95918574940132718 272258374185983866 123638358368780898) (.w4 192042180703227630 100561052327677662 211887390628584150 49754526846459451)))) (.seq (.seq (.seq (.w4 208784465798172146 19358991735653290 15270221701912234 263678876468576330) (.w4 281833333761574234 211194318226794 46655905656406018 122096559385936750)) (.seq (.w4 192045208645080046 192745868144350222 179798921093387626 21462516367561794) (.w4 55808038517284446 194573681506979578 120548760617420422 179657870073987318))) (.seq (.seq (.w4 251009366211531754 87756161337985234 218276913283574 43843805737716250) (.w4 121253191199032130 1618522031852198 55806501049008738 120965664515493626)) (.seq (.w4 179375411549769058 184304393336981166 8938774164475582 291819656905563706) (.seq (.w4 257099308778848502 259030132877889233 361037214189042 191481399645111466) (.w4 192043404701931238 134898585632444126 60169380367893090 184304393220984522)))))) (.seq (.seq (.seq (.seq (.w4 272256944077477766 194578483280418986 88179205880781962 263672614418582042) (.w4 46654479562769570 63691558364055090 272258507330227902 134905230064422602)) (.seq (.w4 15558594463468918 283518597436738914 8661821788329078 60167692432088671) (.w4 183879277462359754 8661108813927526 194576043896151930 18507191319633502))) (.seq (.seq (.w4 30335497918287218 87891401154957014 42017435276348838 269590705682193926) (.w4 191479685879635458 120969375409837054 192040076101881262 273527154941433186)) (.seq (.w4 56367780024884422 95916659428495094 283521646746863238 133915824025835990) (.w4 192921850152686710 218496894229223957 232718342723145406 184304393302248802)))) (.seq (.seq (.seq (.w4 273523572956403098 63269112856415650 226943273873639758 120408117629493998) (.w4 7107498718989906 270429766166711666 70594266996594 241719705184044334)) (.seq (.w4 291822882386940926 192182553118575970 20907426457783806 239187473943562442) (.w4 8657148772028102 15558594455737790 211885913103339246 75093046291043738))) (.seq (.seq (.w4 234686073374712054 57493379352954610 71567205462771282 63827244911495158) (.w4 235809718628978386 132792488259291998 79165475225272574 134483575851126470)) (.seq (.w4 58763538645189050 283518597436742102 8661821788329078 126172173070343774) (.seq (.w4 71122777080758 241723394505640778 7111299883010598 79453645905264894) (.w4 240457912574217918 133209868927048354 180360591145374786 56071158))))))))
def a24 : List (Nat × Nat) := [(1505,16107798547),(1643,940873120169152680562619064365),(1943,17047617555),(562,16106487827),(427,31708029613075867083622948779036673000191528111906254500212995525752177066704184075886611)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188386033891215021 188101389287101546 180642426901697774 283518597436740950) (.w4 273523572956402806 134475144791130722 120823469890311578 120972776969013010)) (.seq (.w4 11470369553717718 184299827736413870 11511227590580102 17670751904667849) (.w4 70375225498850 46655905676197926 239606469466456110 179375497451210306))) (.seq (.seq (.w4 120545350468178930 232709701190749626 184299827841668110 121957381046212486) (.w4 134475144791130722 91801892687386010 197528593330276678 202035397000234854)) (.seq (.w4 62982515058216178 57774510696896990 103656327808222810 134759712166447994) (.w4 11473801126942038 241719705099109438 182330971816924478 291822882386153570)))) (.seq (.seq (.seq (.w4 184721632220613998 195843316829588922 126030685226732198 15552147559358046) (.w4 134476506487131534 194576043896147678 17670505936160970 46655905466482694)) (.seq (.w4 1338842461050198 291822109135536174 79165492354027230 58763839305875898) (.w4 8659034390072686 179375411631951290 494018068780019 243828899056262658))) (.seq (.seq (.w4 132788945019281190 95912944067353810 79165492238426010 283521531029425662) (.w4 211885913093770974 134481771964596666 291824746404582454 122935945373652378)) (.seq (.w4 216250441635925470 36382403895559842 246087893174255658 188526771379049790) (.seq (.w4 119277476136947430 134760128717724374 184019873228333154 134057966078727230) (.w4 112100807939560858 296045414945196402 120261775201731922 52424880037369498)))))) (.seq (.seq (.seq (.seq (.w4 28928311988125862 246365051466876326 7811164797341266 130535178014887614) (.w4 180360591200556098 196404682157134838 195418098011805138 183736852211109622)) (.seq (.w4 134057966078727278 134902446943833406 123082536804259226 60871349854078650) (.w4 36384693094514766 88738849991498354 191336732216859414 180782777865674854))) (.seq (.seq (.w4 291680899372224230 182331032005185222 133212123852771038 280245872142129878) (.w4 90605322440083982 9640765169143485 52116609745887334 124906073572579594)) (.seq (.w4 76075898992266586 76634197620754550 243266503169607506 80436961585732050) (.w4 55245427866534914 291682557082799866 88740550709548134 132788579789114962)))) (.seq (.seq (.seq (.w4 130541465893273850 76921943124811550 134057966078724622 133320684532993738) (.w4 65802062466980590 76633299777030546 183741692493105278 194573514158576750)) (.seq (.w4 273948834723306243 56930077210511546 133637531783989662 184019877671144822) (.w4 88740550613079278 183914650824673802 50878197666481665 255790391579055210))) (.seq (.seq (.w4 76072424271713654 52425962288913154 182044999931724942 55240565954513134) (.w4 195418097958323286 183741692493104178 10065438564095086 126593639334742538)) (.seq (.w4 133075848788908822 133914484053188710 194573642962637834 256776928506451319) (.seq (.w4 180782790783075490 133917683857167706 76175547659260938 40887910605331202) (.w4 37226317701780854 232572373893840898 8796400236038666 130541465858018830))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55240656068091678 134899229904143362 291824737769032206 134758599856033510) (.w4 184019873228333154 134057966078727230 245805618060170650 291822882310523782)) (.seq (.w4 36382389956744602 195418098104467498 130538111574019806 62988857566926234) (.w4 291406403589179486 188526771379572070 58057566376102502 241720276309969638))) (.seq (.seq (.w4 75406047303242814 124343334142544745 181482879121819390 70546990370138) (.w4 132785891159382166 28921599072077918 179938447408956470 180782790781113346)) (.seq (.w4 134199064402531798 184019873376046838 291259090741825238 76916763445499346) (.w4 121251095213839818 109852410858381414 133069749905196658 119279112505593566)))) (.seq (.seq (.seq (.w4 194573660187466454 132786071716927679 92676746333061706 243971144158749266) (.w4 109009699620329662 93664150791331926 241720276326483570 188101402272402806)) (.seq (.w4 196545891988475366 180499915659087590 182329477130817250 194573660089290126) (.w4 62702057974437331 184019873373948022 182331354080545006 133631128101358787))) (.seq (.seq (.w4 29629309998831002 92960922920879710 76493666097240174 114915829470266962) (.w4 80437227816686910 37793979310474242 183736852211109622 180499915646899310)) (.seq (.w4 128986202400820962 196548808224473354 76531947210082810 134760128974621102) (.seq (.w4 184019873228333154 180786488703652926 196541004271913098 180499915659087590) (.w4 133323162729123554 65798854126410478 76638986313730554 184019873376046838)))))) (.seq (.seq (.seq (.seq (.w4 76672684693984318 90143905377488593 133917683900550570 50636249353753610) (.w4 37653130136192841 31878001161998038 50602082782483990 34134417980325898)) (.seq (.w4 76072282621936598 52430892794185846 71616464487458 2185367449182070) (.w4 243971144158740766 39063837929841366 182470270421239330 291822882388644854))) (.seq (.seq (.w4 80437343836247278 134194296921852042 134762143057253810 183736873538232418) (.w4 180499915646899310 57319142286233314 120264261987402550 80434981507113034)) (.seq (.w4 37793979310474242 183736852211109622 134057966078727278 133776546927807762) (.seq (.w4 196543886079364622 52393038136025190 56090849310344714 133493615958360946) (.w4 236651235863371778 65943332513450566 93664189481815282 58055968531745862))))) (.seq (.seq (.seq (.w4 62700477413656154 180360591145374786 188526771379573750 80437343839655350) (.w4 183741692493104178 182329009021850734 195418097866310554 122939713131974366)) (.seq (.w4 88316843505684182 42399864713973466 43417715043794966 251290455561404570) (.w4 128989415032949198 130534314663546382 179797641247134786 80437343836250214))) (.seq (.seq (.w4 195418097866311818 291682557230646322 184019873228984006 134057966078727230) (.w4 71113232850949530 202036483761571682 56931296951601138 93522902186264170)) (.seq (.w4 243971144328743514 120688235385525358 291822882386153570 80437103331841262) (.seq (.w4 32443717119839942 134194296877551058 180782812212696498 194573660200701666) (.w4 2187 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1295,1966099),(643,1148528418851512339),(697,2495134944541278227),(1396,918787104837042195),(546,918821739453317139)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 8800076831591949 196542249811509478 180499915748871878 133108417528925922) (.w4 17106363016872433 133352844004623222 82968561293396310 248333443751939494)) (.seq (.w4 79730546951264210 179797645542364226 180781124437609846 121954997346964826) (.seq (.w4 120688149644772970 258046241598409318 119278017174898742 133915802706320086) (.w4 203123201697190922 213432479162368498 179797709913655802 195418098011804690)))) (.seq (.seq (.w4 121954971620282078 70902675374114 29484879818850790 84516935658046346) (.seq (.w4 180782790783076694 45528614103749978 180499915659087590 54395572977374618) (.w4 133631205307783318 84093481937734070 199921414189818254 133214713551979790))) (.seq (.w4 180219922389732838 188380828445381638 192323294898230494 109848468144066278) (.seq (.w4 21181028605692894 9081504576769730 58056471223668350 214422396227488486) (.w4 133071017007318690 119283914164733694 241722389483557950 134057966078725478))))) (.seq (.seq (.seq (.w4 82411305337329050 236793656914282298 71148523515353670 93803475228231686) (.w4 103374857144436314 257205209685891734 126036607807064914 126593647921137718)) (.seq (.w4 191336599200931874 291822882386153570 195419992095397334 121108669734917582) (.seq (.w4 112382236777187942 62983021832768754 291398732780865186 180499915646897470) (.w4 241722389483556578 279541660645528986 133215542734823154 133917348906865726)))) (.seq (.seq (.w4 275112543279715338 126594481025655381 291822882261500234 180499915659087590) (.seq (.w4 248299806541682074 227505992014170362 122093462798278426 59749310961229450) (.w4 58055977111455438 241720276326490202 179374432294475070 133917683901994222))) (.seq (.w4 194573660142507018 121143489045138826 242004869408686245 123077676027806510) (.seq (.w4 180360591200556098 134199064387982326 194575086071518642 214421231305981986) (.w4 182714354502272662 5841935059190946 179938447512766046 192323294890497026)))))) (.seq (.seq (.seq (.seq (.w4 133917683857163266 1205174271022090 1237390940245630 1200020331633825) (.w4 62559550968501870 9644381350729878 291822865217425022 195560304366915682)) (.seq (.w4 134057966078727290 133071017010335450 309415475333270898 248338185293860558) (.seq (.w4 86625661450783318 133632910411240778 37789701608119258 278734712539383014) (.w4 182468586836003338 195560304375436278 36102887476892794 180499915659087590)))) (.seq (.seq (.w4 134056518551015038 291822877933506130 51167084711613850 19780057417712374) (.seq (.w4 133489969697325430 123077675987308246 179797645542364226 133917683857167378) (.w4 194573642856600586 248899945715502507 97892198372549198 57493074378950646))) (.seq (.w4 86484923962426970 191762827341400470 147569095662966458 188526771379573738) (.seq (.w4 133917683903960502 121953116151157770 126595803996163782 35959511852094874) (.w4 20055098533682278 133917683857162798 87333239023703450 123075532997988054))))) (.seq (.seq (.seq (.w4 45536413650851478 133776461079577686 1059514857620482 133917683857162302) (.w4 133208649180976138 133073233150150874 130536685648511551 133208649181758362)) (.seq (.w4 134194296923818202 180782812212696498 194573660130447074 248192306890314875) (.seq (.w4 121249029238884954 182329009080049766 65763185429122778 133357667490268762) (.w4 120683274611789558 129027030362166510 180778650305240989 133917683857167706)))) (.seq (.seq (.w4 44162324888228874 45396127171412977 35255559194481758 634154101965986) (.seq (.w4 310256327819591682 133630707022496998 2182047522952314 10062762703916746) (.w4 180360591202913806 192323294994830326 36103226768297690 133917683857165682))) (.seq (.w4 130539958366704650 218923638025916135 106471249378745030 86625661450783318) (.seq (.w4 87333858638107978 188523606050804970 130538081454724530 134200705066928378) (.w4 134057966078725850 218926493004305818 73677829750197250 19668663358136058)))))))
def a26 : List (Nat × Nat) := [(945,112154481360915),(860,918821741600964627),(444,10953006326262946928339293880590474),(927,918821745627496467),(836,42373219600448568370559075980203786259),(313,460551779799216341309836312595),(953,918821744822190099),(952,9371864826583443832851),(139,31832542560356578637040855274253936074034626016256915160320875911995125295292173145759758)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d62edc5db0bb0175c2eb05d50ba9174e2e985478a7214e0298c5310a6014b8296c5218a3d10401f603ea07cb0e5416d42a004bd0976114420403c9076c0d94169029d052808e011a019102ae05340a580ce019803180158014 else 0x287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc) else (if page < 3 then 0x28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c else (if page < 4 then 0x297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c else 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c9298e5318a6294c429865308a6094c0297e52f8a5e94bc))) else (if page < 7 then (if page < 6 then 0x2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd else 0x2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d) else (if page < 8 then 0x2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d else (if page < 9 then 0x2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd else 0x2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e else 0x2d7c5af4b5e16bb2d745ae4b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e) else (if page < 13 then 0x2dfe5bf8b7e96fc2df65be8b7c96f82dee5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf else (if page < 14 then 0x2e805cfcb9f173c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b809700 else 0x2f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba11741))) else (if page < 18 then (if page < 16 then 0x2f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc11781 else (if page < 17 then 0x30005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c1 else 0x30826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b98163028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc011801)) else (if page < 19 then 0x31026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c219842 else (if page < 20 then 0x31826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c419882 else 0x32026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c2))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x32826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c819902 else 0x33026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca19942) else (if page < 24 then 0x33826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc19982 else (if page < 25 then 0x34026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c2 else 0x34826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a02))) else (if page < 28 then (if page < 27 then 0x35026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a42 else 0x35826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a82) else (if page < 29 then 0x36066c08d809b0035fe6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac2 else (if page < 30 then 0x36866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b04 else 0x37066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b44)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x37866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b84 else 0x38067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc4) else (if page < 34 then 0x38a47144e281c4c38967124e241c4638867108e201c3f387c70f0e1d9c37386870c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c04 else (if page < 35 then 0x396472bce571cac395672a8e549ca8394e7298e529ca439467288e4f9c9e393a7270e4d9c99392e7258e4a9c9439247244e481c8e391a7230e459c8a39127220e439c82390071f8e3e9c7c38f671e8e3c9c7638e871cce391c6f38da71b0e359c6a38d271a0e331c6338c47174e2e1c5b38b47164e2c1c53 else 0x3a147424e839d063a0a7410e819d013a0073f8e7d9cfa39f073dce7a9cf439e673c4e781cee39da73b0e759cea39d273a0e729ce439c67388e709cdc39b67368e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cc8398e7318e629cc439847304e5f9cbd397872e8e5c9cb7396c72d4e5a1cb3))) else (if page < 39 then (if page < 37 then 0x3ad0759ceb31d653ac8758ceb11d613abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa47540ea79d4e3a98752cea51d493a90751cea31d433a8474fce9f1d3a3a7274e0e9b9d363a6a74d0e989d303a5a74ace951d253a487488e909d203a3e7478e8e9d1c3a347464e8b9d133a247438e861d0b else (if page < 38 then 0x3b8a7710ee19dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89daf3b5a76b0ed51da93b50769ced31da53b487680ecf1d9d3b2e7658ec99d923b20763cec69d8b3b147624ec41d873b0a7610ec19d813b0075fcebf1d7b3af475e4ebc1d773aec75d4eb99d703ade75b4eb61d6a else 0x3c8c7914f221e423c8078fcf1c1e343c6678c8f189e303c5e78b8f159e253c487884f101e1f3c367864f079e0d3c167828f049e053bfa77f0efd9df93be877ccef89df03bce7794ef21de33bc47784ef01ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee89dd03b9c7730ee59dca3b927720ee39dc6)) else (if page < 40 then 0x3fa88090f5e1ead3d567aa8f549ea83d4e7a94f519ea23d3c7a6cf4d1e993d307a44f481e8f3d1c7a30f459e8a3d107a1cf429e833d0079f4f3e1e7b3cf479e4f3b9e763cea79ccf389e6f3cd879a8f349e673ccc7994f321e633cc47984f301e5d3cb8796cf2c9e583cac7954f291e503c9c7924f241e47 else (if page < 41 then 0x4570835513aa2ca43a486712142584428a8329324a5b94dbc85392f4a5c03ffe9a2107f263f4b9283752eb24c74b0c7ecd0cf25c1416e9c6d305210c4c849f112f7a7cd41609ed923f9fce4da296b90bd26a941129e7538327ad44d8928533ea21e44c492bd0f3a4cd49067ce1096a7d742a2807112b20bd else 0x1fa445a28b49029225d))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<7961 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-7961)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 5, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2629) : wantedMask i=outRhs i := by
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
  · by_cases he21_31 : i<1984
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := outPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := outPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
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
    · by_cases he31_36 : i<2304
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
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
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
        · by_cases he39_40 : i<2560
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2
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
