import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3540d403480d1033c0ce03200c603140c402c80b102bc0ae02ac0a702880a1028009a0254094024c092024409002280890220087021406301840600174055015004d012c04a0124048011c0460114044010c042010403f00f803d00f003b00b002b00a0024006c01a00640180058014 else 0x618184060818105f417705cc16e05b016b05a0166059015f057415a055c151053c14d051813604cc13204c413004bc12e04b412c049c12604901230488120047411a04641170444110043410c042c10a04241080410103040810104000ff03ec0fa03c00e8039c0e303700db03680d6) else (if page < 3 then 0x8c422f08642180858211083820b07ec1f907d81f507cc1f207c01ef07b81ed07b01eb07a81e807941e4078c1e207841e007741da07581d4073c1ce07341cb07281c907201c707181c507081c107001bf06f81b106941a4068c1a00664198065c196064c192064418e063418c062c18a else 0xcd03330cc43300cb83270c983250c903140c4c3060b5c2d40b4c2d10b3c2c00afc2be0af02bb0ae82b70ad82b50ad02b30ab02ab0aa82a90aa02a70a7c29e0a742960a5429309e427609d427109b426c09ac2670998265096c25a0964253094824d091c24108ec23a08e423808dc234)) else (if page < 6 then (if page < 5 then 0x107841b1068416103040b102840910203fb0f643d80f503cf0f383cd0f103c20f043c00ef83bd0ee43b50ed03b30ebc3ad0eb03ab0ea83a90e783990e2c38a0e243880e1c3860de43780dd43730dc836d0da83670d983640d8c3620d843600d7c35e0d4434f0d3834d0cf833d0cd8335 else 0x13004bf12f84bd12f04bb12e84b912d44a6126c49a1260494124c492124048f123848d122048311f847d11f047b11e847911e047611d447411c0465118c4621180451114044f113444c112c44a1124444110c44210f443b10e843910e043710d443410cc43210c042f10b442c10ac420) else (if page < 7 then 0x15945641584560157c55d1548550153854d153054b1518541150053f14f853d14f053b14e853914e053714bc52c14a8527149452414685141444510143c50e143450c142c50a1424508141c505141050313f44f113b84ec13ac4ea13a44e8139c4e613904e313884d213284c513084c1 else 0x18a4628189c625188860d180860117f45fc17ec5f517d05f317c85f017b85ed17b05ea17a45e817945e417545d1171c5c4170c5c216ec5b616d45b416cc5b216c45ac16a85a916a05a6168c5a0167459b16605931644590163c58e161c57815dc57515b456c15ac56a15a4568159c566))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1ca07271c987251c907221c846f11bc06ef1bb86ed1ba86e91ba06e61b946e41b886e11b806de1b546d31b3c6cd1b306cb1b286c41ae86b61ad06b31ac86b11ab06ab1aa86a81a8c6a21a586951a4c6921a106831a0867c19c466a19a46681998665198c63318c863118c062f18b862a else 0x1f407cc1f2c7ca1f207c71f187c51f107c31f087c01ef87bc1eec7ba1ed87b31eb47ab1e587951e5078f1e3878c1e287891e207861e107831e087811e0077f1df877b1de47781ddc7761dd07601d7075a1d607551d507521d2c7481d107431d0073e1ce87381cd07331cc87301cbc72a) else (if page < 11 then 0x22b48ac22ac8a9226c89a2264898225c893224088e223487521d087321c887121bc86121808532120846211483520d082b20a882920a0827209882520908232088821208081f206c8182058812204080f203480b201c806200c7fe1fd87f01fb47ea1f707d81f5c7d61f547d31f487d1 else 0x25f097b259c96625949622584960257495c256c95a24f893d24bc92e24b492c24ac92a247891d247091b2468919246091724589142448911244090d242c907241890323fc8fb23e88f923e08f723a48e423748da23648d823508d323488d023388cd23308cb22f88bd22f08bb22e88b6)) else (if page < 14 then (if page < 13 then 0x28e8a3728cca3228c4a3028bca2e28b0a2b28a8a2928a0a272898a222848a112840a0f2838a0d2824a08281c9f827bc9ee27b49ec27989e327809dd27649d8275c9d627549d427449d027389cc27049b026b89ab26a89a0267c99e267499c266c99a26609972654994264c98925f897d else 0x2c0cafd2bd8af12b7cac32aecaa72a3ca8e2a34a8c2a2ca8a2a24a872a18a852a0ca8229fca7e29f4a7c29eca7a29e4a7729d8a7329c8a7129c0a6f29b8a6d29b0a6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a582944a502934a48291ca452910a422900a3e) else (if page < 15 then 0x3b54e9b3a64e973a4ce8f3a34e7b39a4e5538a0e0e37c8d653590d633580d5e3574d573548d4d351cd4234f4d383498cf633d4cf133bccee33a4ce43364cd4333ccbd328cc673194c63317cc5b3164c4730d4c223034bf72f74bc32eb4b712d3cb222c84b202c74b1b2c68b132c38b09 else (if page < 16 then 0x4111043410903f40f503c40ed03840d9019406101740510124044ff63fd4ff13fbcfee3fa4fd03f3cfcb3f24fc83f0cfbe3e8cf9f3e74f9c3e58f903dc0f6f3db8f6b3da4f683d84f5b3d58f513cd4f343cccf303cb8f2d3ca0f233c78f193c50ef93be0ef43bc8ef13bb0ee73b8ceda else 0x44c512d44a9126449111e4465117445110e443110b442910644050ff43f90fd43d90f443c90f043ad0e943a10e743910e243790dc43690d1433d0cd43210c643110c343050bd42ed0ba42e50b842cd0b142b90ad42ad0aa42a50a8429d0a642950a242850a04161057415904f413904d))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x47c91f047b91ec47ad1e447851df47751db47611d347451cf47391c747151c347091b946dd1b546cd1a9469d1a5468d19b4665197465918d462d189462117f45f917d45ed17945d517045b916c45ad162458515e45711584551153453d14d45251474515143450513b44dd13644d1133 else 0x4ac52af4ab92a74a912a34a892a04a652984a5d2954a4528d4a252884a1d2864a1528149f127849d927449c927049a12664991263498525f4961255494d251493d246490d242490524048e923948e1237488d221488121f4879219484d212484520f483520b482120248011fe47f11fa) else (if page < 20 then 0x4d713564d553544d4d3524d393484d193454d113424cfd33b4ce13364cd53344cc132c4ca93284c9d3264c8931f4c7931d4c713164c513124c413094c213064c113034bfd2fb4be12f64bc92ef4ba12e74b992e24b752d74b592d54b4d2ce4b2d2c64b152c44b052bf4af52b94ad92b4 else 0x50c543050b542c50ad42a50a542750994255091421507d41d507141a5061417505140e503540c502d40a5025408500d40250054004fe13f54fd13f34fc93ee4fb53ec4ee93b64ec53ab4e9139d4e713974e513934e4538d4e293884e0937d4ded3724dc53704da93654d913634d89360)) else (if page < 23 then (if page < 22 then 0x528d4a252854a052594945249491524148b522948952214875215483520548051f947d51f147b51e947951e147551d147251c546d51b146b51a94675189461518145f517945d517145b51694595159452514144f5129449512144751194455111443510944050f943d50f143a50d9433 else 0x54f553854cd53154c152b54a95275499525549152354895215481511544150f54395065411503540950053f94fb53e54f853dd4f653d54f453cd4f153c14ef53b94ed53b14e9539d4e4538d4e253754dc536d4da53654d8535d4d253454d0533d4c052f14b952e14b752d94b452cd4a4) else (if page < 24 then 0x59a565d59596495921645591164158ed63558d163358bd62c588d6195849611583560a57f55fc57b55eb57a95e257715d8575d5cd57315ca56f95bd56d55b256c55ae56ad59c5669596564d592563d58c562d586560d58155e157455bd56a55915635585560557d55e552954154fd53e else (if page < 25 then 0x5e5d7955e5178a5e217865d997575d3d74b5d217375c9171e5c517105c3170a5c257085c116fd5bf16fb5be96ee5bad6e95ba16e75b996e35b856df5b796dc5b696d55b4d6d05b356be5ae16b35ab16ab5aa96a95a9d6a55a8d6a15a8169f5a7969b5a556925a3968d5a1567b59c966e else 0x63098be62f58ba62d58b362998976255894624987f61e5872618d8626181857610583b60e183560ad8246065813603980b6025805600d7fd5ff17fb5fe97f65fd57ee5fb57e95f857e05f797db5f697d95f617d65f557d45f097bf5ef57b95ed97b55ed17b15eb57aa5e7979c5e69798)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x667d99b6669997664598f6631987660197e65f597965cd97265bd96d65b196b659195f656595765599546549950653594c6525948651d94164fd93b64d193364a1926648191b646991764599106431909642190163f98fd63c58ed63ad8e363858de63718db63698d963618cd63198c3 else 0x6d19b456d05b3c6cedb346ccdb2f6cb9b296c9db236c7db196c61b0e6c2db066c11b026c05b006bedafa6bd1aec6ba1ade6b15ac46af9abc6acdab16ac1aaf6a41a8b69d9a7469cda6c69a9a5a6965a306881a1168199f367c59f067a99da67459d067399be66f59bc66ed9b566d19b1) else (if page < 29 then 0x72a1ca37289c9d725dc897221c877205c8071f9c7a71ddc767191c61712dc4570c5c2f70adc2a7079c1a7051c106fc9bee6f7dbd76f55bcf6f39bcd6f1dbbe6ee1bb16eb9ba76e8db9d6e51b8e6e29b896e21b816e01b796dddb6e6d99b606d75b566d55b546d4db4f6d39b4b6d29b49 else 0x76dddb676d5db376c9db176b9dac76a9da976a1da67695da47685da07675d9b7621d857605d8075e5d7575c5d6f75b5d6c7591d617571d527519d3b74e5d3674d5d2974a1d1f7469d12743dd0d7431d0b7425cfb73e5cf873ddcf473cdcf273b9ced73a1ce37375cdc72f1cb972c5caf)) else (if page < 32 then (if page < 31 then 0x7a95e9f7a79e9b7a3de8e7a01e7579b1e6b79a5e687999e657991e627985e5d7955e537941e4e7925e467909e3e78f1e3a7869e197851e0f7839e0977fddf777d9df277c5df077b9ded77b1deb77a1de77791de37789de17781ddf7779ddb7769dd97761dd67755dd27731dc77701dbb else 0x7d49f507d31f4b7d25f447cfdf3e7cf5f397cd9f357cd1f337cbdf2d7cb1f297ca1f257c89f1e7c75f1c7c45f0f7c39f0d7c31f0b7c25f067c15f047be9ef97be1eef7b9dee07b7dede7b75edc7b6deda7b65ed87b59ecc7b15ec27b05ec07aedeb57ac1eae7ab5eac7aadeaa7aa5ea7) else (if page < 33 then 0x8001ff07fa1fe67f8dfe27f79fdc7f6dfd47f4dfd27f3dfcc7f2dfca7f1dfc67f15fc47efdfbb7ee9fb97eddfb67ed5fb47ec9fae7eb5fa77e91f9e7e71f997e55f937e39f877e0df817e01f7f7df1f7b7de9f797dddf767dd1f737dc9f717db9f6d7dadf687d89f5e7d71f587d59f53 else (if page < 34 then 0x834e0d283420cf833a0cd832a0c683160c4830e0c282fe0bc82ee0b882de0b682d60b482ae0a982a20a782960a1827e09d827209a8266097824a08f822a089821608081fa07681d206e81b606c81a2063818205e816e059813a04981220478112041810203b80ba01f8062012802e007 else 0x8666178856614884ce13284c613084ba12c84a6125848e121848211f84761178452113843a10d842e108841e102840610083fe0fe83f20f883de0f583ce0f183c20ef83ba0ed83b20e9839e0e283860e083660d883560d4))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2226 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 50, refAt (2176+i.val)<8602 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2226) : refAt i<8602 := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he26_30 : i<1920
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3548, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2226) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3548, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4157423288656581 34275250054043206 144053145253643618 211854664003423762) (.w4 140671506920572522 270148394265412402 60168160429804130 199779207690787594)) (.seq (.w4 142924591064356402 137292188055965006 493329899168070 235665519117271698) (.w4 42996945809379254 142924591064356402 243520603090387918 94509542076254166))) (.seq (.seq (.w4 23159561136570922 492587674567470 313360794625967206 299704138676242962) (.w4 200627390837626010 34273940126896158 5392772875879778 3316150696607746)) (.seq (.w4 135854053804278182 80581770824975058 272823811196521754 144045865375698618) (.w4 185848283818038854 276342420043006070 76774454050726599 280844649589573294)))) (.seq (.seq (.seq (.w4 313215663439938266 235668972316592658 48488254770580886 144045865447530058) (.w4 299708914830615166 199785998086373494 142924591064356422 95212120578040498)) (.seq (.w4 307866990339890670 3452116593219474 23300126727668138 191760671406367066) (.w4 122940297197453430 352017689812450 145176846185989350 142924586843837602))) (.seq (.seq (.w4 72412352129965643 26251807846140118 121529464878203690 93524379715308074) (.w4 60168160585255530 299702412124955330 185848283818169902 114217045920550878)) (.seq (.w4 121957260932090778 13725622522809774 9084223055666098 313215328355287134) (.seq (.w4 25122417040887574 191480536351968622 126734235222873418 142924591064356398) (.w4 280880594318200066 307870254538889317 95493283060717234 60167138214348810)))))) (.seq (.seq (.seq (.seq (.w4 137292188094368678 229335420414108367 94935830599639598 61012130073479834) (.w4 97745177199183534 137292188289015278 38638919622393954 249742721215040962)) (.seq (.w4 300412494702379434 11611016762433326 351858766447286 189647517253829866) (.w4 191760671406366178 126734235138463998 142924591064356426 28965884471086554))) (.seq (.seq (.w4 83393325029070513 72411999795746126 60174817604864418 15976894054993798) (.w4 237362001140321626 74361030771294 220472016473759726 191760671406367382)) (.seq (.w4 185708779056601342 145176841900589174 126734213603202210 67804431939866590) (.w4 103938176459148181 100982586111102162 141513698550948534 124770966873375682)))) (.seq (.seq (.seq (.w4 221418336401558786 220889556000509282 225113390092716854 117169630695330974) (.w4 19073797293411690 32830102004761898 213576227437612422 220043696570441710)) (.seq (.w4 21322745282495758 24277218888974490 199923265145083854 3451755881109062) (.w4 32833735457309214 20759408783720902 21463487112486894 70375318422626))) (.seq (.seq (.w4 232428127380243394 100982882566741462 19071349363774766 299707351365386338) (.w4 126734235138462874 142924591064356422 104465483556127542 269873688327161518)) (.seq (.w4 93907577742100722 61012362019408522 232290426562482102 50033566783314094) (.seq (.w4 186688284867628454 24277674423156738 311529158746512854 191760671406359190) (.w4 4157423288654078 185848283818825266 126735287511616770 28925915439236434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 258327098105300871 107878834852535790 243548059786611610 33851684610574294) (.w4 143624069366091146 191760671406358982 119838854059462106 100983337720022790)) (.seq (.w4 26389207916454214 86765608639860614 287601049626411278 219768316147073714) (.w4 93524379715314326 60168160585255530 190633311066464962 185569248241325362))) (.seq (.seq (.w4 200625157272442014 63265862728093726 295167524929210898 24282914189803526) (.w4 121949628715179478 94513179944882102 185569248488261294 145176841718273182)) (.seq (.w4 90707241965917346 87616938949058886 256497609540573558 250450244178482866) (.w4 104787454805613674 112945139491211934 79589259514546930 60167138195998398)))) (.seq (.seq (.seq (.w4 98026665060272874 190916100303162074 63264269185256854 191480536334274366) (.w4 117167766662354250 84902972590072134 198090589931113702 81982204940850898)) (.seq (.w4 281690350255021718 218076498456415622 13862992875159866 141515837361160198) (.w4 121950075194507422 301674557982310658 310968987629064178 132645536140558430))) (.seq (.seq (.w4 310685188988930870 276344928364467522 145179852604506230 312792643563099298) (.w4 30578302349025606 19493072127853294 121951677221111302 93804390262443958)) (.seq (.w4 94506170507795698 313071416928305158 299702412124955334 185848283818824858) (.seq (.w4 205693870463750110 105486095550585514 104500782763017918 235668658976398830) (.w4 191760671302419074 200627386360471214 25688283322322974 24700762807107767)))))) (.seq (.seq (.seq (.seq (.w4 8937425583145350 295866719667815362 210335494343298454 79589963906485294) (.w4 205694120677017278 89588682113092230 141514334372694150 14847905959183578)) (.seq (.w4 137293566706126522 25685358300172274 117164841765637486 191482834266956474) (.w4 4160902296705278 199923699193548306 312511954605379614 42995580000445115))) (.seq (.seq (.w4 145176386657525218 91274597375906978 94511436324866158 101016219974699126) (.w4 83958486889335105 43703308817991342 86626185409922402 119275212637407754)) (.seq (.w4 135882296300216662 25122416913092414 34279085593791854 185570811774440770) (.seq (.w4 199785998086373494 185848283818825266 73680067437989854 299710027085844154) (.w4 114211032680604338 120267749462445290 278309016864361918 137290001902011294))))) (.seq (.seq (.seq (.w4 139826412109365342 280988397795974023 240593620470008146 81982204980431090) (.w4 119275212620631942 249457535467851182 13863379200574050 141515837361160198)) (.seq (.w4 121950075194507422 212452444973498626 119987876720222870 4160902296705278) (.w4 3313002615871026 126738156517265394 114211032921247710 81981848345185078))) (.seq (.seq (.w4 141515837491317134 34132480916786566 13722242472674242 44121213349986634) (.w4 269166233986728194 276344928364203346 199923698918691998 130821167065798218)) (.seq (.w4 135885912748654686 280988397795838283 91556072403863890 94511436324866158) (.seq (.w4 60167163979565174 90426479889680722 191476992898043782 145176820518690478) (.w4 135886037312279714 8234373856528459 45247280952412271 205094926))))))))
def a0 : List (Nat × Nat) := [(2226,57901732345208777215779700605610719639338099136229771992342220567156317478926),(1674,1605808837344344552247554325782850734479491080),(2224,10993571145168461554163395478134924),(2225,1900486055911290019892004697612460038975587254793151250496),(1563,96270755211708958241025621853392420200633434884468432177855578119),(113,12856987990113645104618253540826412862795757665272042504634464),(187,862823204610264026266974436119433490111091912291404750389296922746911),(310,18279055305961314897314735600020144142),(2222,168383807729013525249749355528227184826236204810240047),(205,344185718522443553599891169309),(717,15018958381401201276918586462106514600325624351140148164737068479696650248),(45,168383807729013525249424824591541587786806412274303023),(1881,758333253743769945136445611244351540792272864261973469137961063014425),(594,3415229358078279176352508689690644692071026512687261479255968804704352945850273759263),(596,6043779652447719800387393946592878865448788020),(530,859440869992690287247324908120504305489745770068687219067210472595477),(539,85738288892097310960589998225788928008),(1564,395877864551728216412543621774325675820772721195859976)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249457556915427441 35678222469366074 289013209123979906 70791835223306) (.w4 137291973318215790 264801275888337618 132645183712595966 120121694795009670)) (.seq (.w4 145176816131449530 126739779941105782 310687138904084446 312833789495811758) (.w4 60734507715729693 70582588549440182 271978948032273902 191760671406366138))) (.seq (.seq (.w4 143063258311629054 145176390876470602 51869200374404670 783026280007286) (.w4 20759537771288742 271982010230047386 73970094114454 290840820900236694)) (.seq (.w4 143482915248217418 299708914830615166 184445611741877818 126599055338181762) (.w4 145176391033884474 242252703220962878 308851285363591570 141373596699920886)))) (.seq (.seq (.seq (.w4 6444592097591830 21044027657623981 88878620857795150 47641475963619622) (.w4 355032831820390 122372592848277122 250025935646163370 235391620729741682)) (.seq (.w4 200205947164235074 186271703154622594 185848038887198222 299704057199530014) (.w4 112382365628532043 212590927696955054 123641600928844610 122377385914210154))) (.seq (.seq (.w4 223280658803007470 42292824322146450 215472071836254 222858553899941890) (.w4 200205182659794678 276344928439833730 186266205598060046 19071413694960762)) (.seq (.w4 200344245105659706 122372386657043031 122934361685688322 130675215641680462) (.seq (.w4 94508412531313042 299706333523941922 276344928439833762 145176347966641322) (.w4 71430826245199422 69456525417978670 238623940013135246 270429057649940790)))))) (.seq (.seq (.seq (.seq (.w4 84938615488449446 61012606808165030 95070026718185142 94789578271033994) (.w4 191477340864842350 140529957799267630 98593794158955182 258470635988522314)) (.seq (.w4 73396754186962954 255340271528386886 213573513097841786 236931727002502410) (.w4 204428483967132298 72412352000367794 70582588457813678 33848407610691482))) (.seq (.seq (.w4 48625384214433162 137156982535685450 225117934412827986 186130999972142766) (.w4 184442163157598338 73404145928704030 312902922375078214 263821297605217686)) (.seq (.w4 191480536373855594 184444911867598154 145176403801085090 122371732775736894) (.seq (.w4 235392642884636642 73400271799522874 37367557657502067 200066820328325266) (.w4 15978069733250170 48626256187163718 63269552041042290 310685188945550898))))) (.seq (.seq (.seq (.w4 272688029999895874 185847716953659646 299278408747393714 200344245104350382) (.w4 95211523539575482 85782967417507006 120405184158173466 19078422999925326)) (.seq (.w4 121812584829882170 104505245389331787 106612115721488046 121812052225105226) (.w4 225957681967861682 121950066631318082 143063245371023818 24143602466882146))) (.seq (.seq (.w4 122372420932010378 47646853205917702 42854842234634398 299569238210184550) (.w4 272687183836152230 276344928364203346 299278408760500550 186271746104562810)) (.seq (.w4 200344245105659406 288977549354672826 14988751075214946 84796989007269506) (.seq (.w4 94508086113406346 63264269413713582 186131000111597606 37374794707011335) (.w4 225117246933762050 200344245104352942 281129375920857459 211184334566135290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102248974403832870 21081282435552586 102108245601621985 109286007690692286) (.w4 197672079681457170 191481588768906882 11294380033509590 8943953921507330)) (.seq (.w4 90848782613548978 122371888278601910 43137528672100722 235387110867534798) (.w4 184582844719112830 118010314697146790 25407259168018402 271978887794462522))) (.seq (.seq (.w4 126602517094793346 312795181890868386 95042329770795698 113652864200411794) (.w4 141375095682435470 121950066631314858 14144471927036182 44124456121729034)) (.seq (.w4 189645073384804330 225113274333340250 118014068379424314 200344245105659574) (.w4 205694120722203223 105486095705249266 104780896235620566 191481588758285210)))) (.seq (.seq (.seq (.w4 39485641416349002 301248759220731906 184442584043035590 250202183944836266) (.w4 233419929813057857 143345446216073470 301287821992987122 186133830291234837)) (.seq (.w4 274797735172545151 60167129624414886 86068316463893126 119415967306287658) (.w4 255412503304018466 39477279956475885 255376674508571018 301256481600638594))) (.seq (.seq (.w4 48632436645107286 132504798690607702 137152825008129798 25685358300172258) (.w4 186129191926304110 145176347965068450 200064449474658434 235392582633988794)) (.seq (.w4 312516739283231358 312226889073074875 143908464889365850 117167547610894334) (.seq (.w4 200768149787708894 143625585717582095 89720859842121150 356162421981878) (.w4 122935542832243118 220473489810202678 225116795989073394 199641794614200370)))))) (.seq (.seq (.seq (.seq (.w4 185848283818956338 121817836620976094 221310647594320742 35677243258896390) (.w4 219763007821382322 33847939584694394 61012598400028598 269591225354622290)) (.seq (.w4 123921834636418550 119140135964056098 200626957032687666 225680862736221946) (.w4 225113974336720926 312686609524497643 115342139240684689 63265278680008455))) (.seq (.seq (.w4 204427242892108470 116748109775967950 112945315708341250 60730088161086106) (.w4 104500782804698798 49048279841939963 112379423584882682 255230967856172238)) (.seq (.w4 94508146264181358 91412776133263762 194113678810484734 60168212082003342) (.seq (.w4 142921386944824690 205409882967870886 59891409937831626 93804420147250862) (.w4 141514334188275534 235390155978113558 276341681369191746 199923694805918022))))) (.seq (.seq (.seq (.w4 296467271008585466 72063156421126 225115284263868570 123779366318445726) (.w4 17944508784346959 17983361041500550 116044323550072013 94366322096544686)) (.seq (.w4 17946895814462078 141515837593297474 65798497426801610 276343910497848766) (.w4 144046737220772166 70925218549158 225115284263868570 258290484608177310))) (.seq (.seq (.w4 94794306998438914 143767637255195246 23298838337225674 306041895552485198) (.w4 73822664713640482 144046737220769322 122935628660153906 221591177609552106)) (.seq (.w4 299710027260039154 185848283910709886 312511954605250814 9508878339769014) (.seq (.w4 89722925654675450 189645112031381326 296469646164302078 299710027260039154) (.w4 61317758 0 0 0))))))))
def a1 : List (Nat × Nat) := [(338,18818439389476707100416999910728436817928971681797),(1874,169121235646210751407704279210691102089483712531370323791697281458659986623504834442770446326590741790732),(45,14963848902636984447989093882267238157120514733494653999830936609509736542),(1836,105324445615017716849445346939303629345699102582735979807970820192),(1777,280415767991747130773763101707002611638286),(2140,1250666036745699149105832750446103709511035912061204987916),(1695,13885536827802613527536136962657820153013432549381),(1814,859444573332075986699369921834059055641369529271766451361371312562199),(2222,2509114261403881389639151462727962653073342511),(1603,1575580536152963111188439306942770655281903866481830256647),(1932,7068146592367281088292545580845178448432310692122216568018151863855980575),(1850,6654072149316094910944892528074037497125834912134493251149026545939882015),(2221,1257824460501553204928276037789),(449,46591007126949276746580253127842052905652683546750),(2174,13279822794431463017055332799058334534921046790020232710865088018929254526),(348,92072124187465435105941435637669037523040318966969356187219253623632944804081805980523712737539514500813048800102764667075674120),(127,27040077539635117555799742958066726721956765548552),(1771,41016244540112103295836033584976145801508683874430),(467,416898115110241469198723343596362949792571631946724067015950687935789794572099591)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 185848283693261113 65839497280950238 122378322290607761 306033675122181346) (.w4 143904801335083698 65795358064969042 122934198272460438 143631654258940058)) (.seq (.w4 235391749432745194 185705368773793090 225678689534809642 142924591064354622) (.w4 310687542728925510 272019926242107706 119840172699224673 220647238445995807))) (.seq (.seq (.w4 241860687490127345 66364080248395902 61996918864546442 68048785478716398) (.w4 192038139015923398 280704109635505062 143625585677770222 62847588687610574)) (.seq (.w4 119140135964056098 137296307161991218 299704843165044766 299287750418962686) (.w4 260478137905356339 141518036427677349 21329677456968230 245098057765683202)))) (.seq (.seq (.seq (.w4 269585860899572362 123921834636418550 225115464695618082 185848283804928050) (.w4 245133882010042470 269759626880811829 17663914379251701 246645315359935870)) (.seq (.w4 94930861370448982 105485661749447334 104921633723975366 112280514765589410) (.w4 238201731843692381 59886728423480406 94789578238920382 130818126181239422))) (.seq (.seq (.w4 13584597288681890 303360083781944266 35682710701937934 269586393452847242) (.w4 212729032323828854 70924962300950 221594927108129026 245098719261033782)) (.seq (.w4 191760671406361938 185712661518425774 200627390837495342 185848283842156106) (.seq (.w4 3598287303024966 271979244504551422 312516726274068286 23292065082940215) (.w4 293126791573079270 293087239004422729 185709856836092510 238239510370522666)))))) (.seq (.seq (.seq (.seq (.w4 135886436654981493 83811800771792774 34131699358699422 94934705241392066) (.w4 269872361028912838 235387231068555990 121812486045239346 269585564587958647)) (.seq (.w4 303643989541325454 88459298975058342 141512126635903482 20626827521491390) (.w4 10632271217235870 70568470708830 221594927108129026 301393714603164982))) (.seq (.seq (.w4 235391680807374214 312791320758654274 200768149787710618 299706153092192526) (.w4 3597939490363646 142923109418733242 57493580307604146 139823143510941718)) (.seq (.w4 121951685882875526 257170808205544034 197954009917101786 108585009026735247) (.seq (.w4 107456420525841114 104780896235621302 97609684025281434 271978887794593778) (.w4 235392582650108174 225115464695620222 145179865662687282 272019917726749858))))) (.seq (.seq (.seq (.w4 213153654450626645 143908464889365850 117167547610894334 200627390837493214) (.w4 55803360327734858 212866046018912946 33847638936978930 90848782614073270)) (.seq (.w4 258468445487435142 123922337071571646 73822664713640482 145178198982723822) (.w4 142924582512170146 123076051346888958 46092616413945674 48211444083136370))) (.seq (.seq (.w4 185709985796787674 122942423202205034 185848283818827758 276097619852334234) (.w4 218362813949747633 118721299279713522 185848283804932350 269586393530306526)) (.seq (.w4 235389301345553830 54261054699045134 47922521404933110 144052775890392306) (.seq (.w4 3871404280585894 220472016727638018 102248974390726026 90714865455794814) (.w4 200624912674655566 185848283860241770 299704843164783774 14432229571533054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 287605911529783554 34276083347817150 200627390837495342 93528021923438647) (.w4 249178139114020338 74522392079960714 60167129607112918 104500782804702550)) (.seq (.w4 191480536491302698 73820448589550922 200627382247691418 120827495465422878) (.w4 276093690058049774 87190866221924573 17663914279638858 269726250565307774))) (.seq (.seq (.w4 17698969685786858 212865887123735225 218357973709690918 60167138401913766) (.w4 9078107105331850 220472016727638018 199923694805917358 185848283860244038)) (.seq (.w4 299704843164783774 123641157366290686 116041591833037946 205834862478429166) (.w4 303783704769271278 141514428699707526 7814652224408170 299707961250747714)))) (.seq (.seq (.seq (.w4 145175102522855422 142924582512170146 205128283383109886 218357733170809410) (.w4 264525337216355758 116322942279552422 221277792142171222 221346347280433706)) (.seq (.w4 111818595333639257 26249386388557726 13722843808596386 98587042266160234) (.w4 44124962899296266 221315488188795882 54961775263944694 74120448116266))) (.seq (.seq (.w4 8943558782558190 139824118501671874 89582170988679094 144045057815808534) (.w4 143629713013547062 299281930675487174 191760671476488738 185564631217805566)) (.seq (.w4 200627382247691422 142924591064356426 312516739100773738 16018435118532350) (.seq (.w4 290278360465212333 57632007975797686 185563690547616906 91270887658659899) (.w4 57774480627011486 290279846535561226 119847525545347710 200768149890600298)))))) (.seq (.seq (.seq (.seq (.w4 143913322638415002 141514278421073918 42996391675469883 94195671293427970) (.w4 79589835007265406 139824264712097694 57781348477896278 39758342608193066)) (.seq (.w4 41876509076955346 89581754513166010 302800853243203510 34271049716662998) (.w4 144049211069632498 117167547610762522 185564631316499934 200627390837494942))) (.seq (.seq (.w4 142924591064356426 62989172246777194 205694120858394683 105486095681394162) (.w4 104780896235620566 280710221455362970 143625585677771454 119140135964056098)) (.seq (.w4 295656200735230002 189644639636620513 185709985976884734 200768128325850670) (.seq (.w4 121953395372265502 43954844836498026 313217067829888562 94514786309440238) (.w4 225112381022340782 145176846182326598 313390889557759138 225117826757763501))))) (.seq (.seq (.seq (.w4 26429135078233246 40884990044865665 14003816030732302 41588204867617142) (.w4 35718230267333970 14150755460645241 35685730100772874 199782527746507502)) (.seq (.w4 185848283818825258 143905505887164555 115760902866536582 124770528786711490) (.w4 255235318659619118 274796876125509694 108159875907914662 79589964061936294))) (.seq (.seq (.w4 60167129606063814 94508116178963082 276343901800439282 199642224110936390) (.w4 142924591064356422 313356065945226602 24278919724703363 53551209193735014)) (.seq (.w4 111254829337453255 140670145518705930 30751590054170246 14145068996034950) (.seq (.w4 54958000074067398 53692698394560134 189653023637835174 262127968252534242) (.w4 8943567166834218 244155330 0 0))))))))
def a2 : List (Nat × Nat) := [(1479,184317202224101057871305942398273541800967743221785851875971612736),(1567,18152731205944129192108),(797,7300733895804130841798060568423936759835890384248597327296153829560034173669381292040),(2082,130213768463224400468376825435545380278663727106244622),(1692,1066745613633445242968636862009205855189794536212811317255),(1916,830055597385414214721008663637434074734053554394730922246371559699705291658608648),(1827,45312037396681446456696467651950482641439161598064),(1932,20554664029420596546792590660598447986644775075887),(1741,1575573799817818184280716732943229263004429194602660225031),(2061,172882386186936573100292324813131516977159),(1961,7068146597303995664299822614383169315943014174927524307484721721427353629),(125,525610985982494786775378366577969979626604263352785285726833418022655669116668100512462258184),(1572,318524568457113834372028144581577611272199),(113,20554664029420596343911541825824079808348652175407),(1654,2832368885889221818904665257634136895428747293),(2062,105735419921736284991215395446351261265355122933431415892540252191),(2100,12856938938281980405356039918498355846475743670323544523915336),(2226,862803047078978675839002484077039376491996604586823068958049406672927),(187,344181789218327857680192102429),(253,36223633335726781554489665612058697735),(1570,4421909475384839681850970934075421),(1952,31832238988693060369143713480885180559808194224652790730735297164254822769111117748101151),(2225,2074206160762143689467013477102122290108383246),(1862,195132731860218403164567805026548220995640223882341228574678955831151658426926470134689629275771625275945508027037552665952925717299137622425607)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139824118501678361 89582170988679094 132653468811987478 23996521427706570) (.w4 62980513788141778 199923729232890094 185707546329683498 299281930580333730)) (.seq (.w4 312791320789721726 218608805177008454 48774578750167966 143486243935683534) (.w4 124908096585141530 186131000040691254 197812571106153646 109712721450961934))) (.seq (.seq (.w4 60167129648532462 269872361028520866 235387815184108246 86207936369362994) (.w4 72137044577945882 72412150119077670 104921633724237710 37228800395119514)) (.seq (.w4 89722303036855546 191760671298750202 145176352156880186 91269569130468926) (.w4 13440879229700099 72132006502269302 299707664897216410 200344245105661494)))) (.seq (.seq (.seq (.w4 208223138092254402 72411329754630794 60167129607112590 269585848055434150) (.w4 305195009526795670 119839889121019862 73820448510776642 69284255311662502)) (.seq (.w4 60449759938681962 93522945170802350 6829756119452070 143341533553036610) (.w4 204003033360957698 72128458977249530 633750376874198 42855911717797898))) (.seq (.seq (.w4 15278188838456742 74683151221278 222866555238285978 73822664754531666) (.w4 15979389490626690 225115722422755654 25263854667632670 17523176790722563)) (.seq (.w4 295658421271595414 249318314000587949 18234526408313478 189647517253566466) (.seq (.w4 225115464736513466 184724063336472238 185848232207783086 269557038577553438) (.w4 42863904645254550 39485857265552806 20759430220022822 4580073685320994)))))) (.seq (.seq (.seq (.seq (.w4 306069623792405954 249318314000587949 313355769764448902 62842026877328826) (.w4 73822664713640482 15979385194615930 48347109178417478 34273957247255246)) (.seq (.w4 34133129482538930 145176390870566914 258327191471625790 95915899104599126) (.w4 94789578239444646 43840382808793595 18226065235312646 18373769435841035))) (.seq (.seq (.w4 89864316131281518 62843332540567530 34133219776991130 72131684403184578) (.w4 290274851496592078 310687138920071622 276344928364467522 312516739317172274)) (.seq (.w4 145176390914872890 33110696633374270 188526784203129606 287600809326748130) (.seq (.w4 634527768969626 33286110444060678 45952548791189938 56934449400582066) (.w4 291404372294180242 34270894867423458 118012762838601698 225113424516943118))))) (.seq (.seq (.seq (.w4 4580078148854086 145176403801085090 254912694672758334 249181755606243034) (.w4 60730655127571502 104500782885963438 269873684064968490 191480536373463766)) (.seq (.w4 80433727416374602 204007765314340606 39618756184179130 58054220389482514) (.w4 186131433699608174 24107521696272414 285486705962845794 87191016653783502))) (.seq (.seq (.w4 222550704568469930 143484671884596902 140535528474873170 204040287764288674) (.w4 43981214810576141 14003816030732302 42854855317036843 39900622012324779)) (.seq (.w4 200066511140231974 254987258548917418 71105600362525 42854855398719922) (.seq (.w4 260720511734324302 140535932115949222 94508086113405290 119847525545347642) (.w4 200201330006759678 145176403800817794 62989172246779454 14711054628390238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 9081710778321318 18648157709080610 211121265509478 222578096676996722) (.w4 91272550014717926 4580073754921570 143483185830761642 274831244407018658)) (.seq (.w4 104926727695308861 95498960840624982 60167129606063814 94508116178963082) (.w4 294500656012170562 312934175541895014 274792533863239578 43142484866697826))) (.seq (.seq (.w4 200067485941698542 145176399505850498 78856564893488702 281589121983122874) (.w4 306039696471297146 260718987042425470 124767470834747526 223985467425726907)) (.seq (.w4 139682453290681066 86908047037632274 93804390079860094 229869053911568306) (.w4 31455629867419234 135745596173648334 61576359940000162 255937129150744502)))) (.seq (.seq (.seq (.w4 60449760134891470 312932689516758702 13444074431385218 254949711849528234) (.w4 303786182917955370 119988271691013762 200205947164236322 186271737514623106)) (.seq (.w4 62982480799404062 119143430094391034 92087065619926466 132513899631281838) (.w4 143200602929693090 86908055627566722 211179463959972202 276341719978935498))) (.seq (.seq (.w4 145176390929156146 62989172246779454 30469676995348843 287600856370840682) (.w4 42854941250887098 145176399519092142 37196108042933822 492591981863098)) (.seq (.w4 269583094896987542 254215475453696938 28640321571063254 70375194297098) (.seq (.w4 274798722816214118 116327323289458342 60168199094471674 238620860453954242) (.w4 143204657394418410 87048780231020162 93522855001524646 191760671406361194)))))) (.seq (.seq (.seq (.seq (.w4 184583321531390206 141376491615491202 25547996711428538 123920833822401226) (.w4 299281904735952374 73819013888018174 312517074312438458 271981310267823266)) (.seq (.w4 130677410144884391 255368621667032707 255409028754509126 130677410137311149) (.w4 255935166469184602 280985322587101494 60449665475748546 94789586828854974))) (.seq (.seq (.w4 135743895426501246 191480536532058838 80431614367831370 62847524195469054) (.w4 72137096141015090 312795181890868386 271984677678031174 289146924575793867)) (.seq (.w4 31140758343713954 53551827675971594 84802508177211946 143345175733272830) (.seq (.w4 121811068657404402 299707351531594442 185849482114179762 200344245106054314) (.w4 303756248128495154 33851744800279026 123920834109965262 80433396651466230))))) (.seq (.seq (.seq (.w4 200344245105657858 312792703628287538 312517074312044870 48774578526789959) (.w4 142782534917752010 134056802275757322 312828064211736118 123920790904051449)) (.seq (.w4 185708778915570362 204423686698342139 132370658181188962 120119899444284862) (.w4 25121794147555498 4583037384721474 200348857855049814 142360305413983970))) (.seq (.seq (.w4 6831921016512051 132363876246421886 120121690499911294 119987008938122734) (.w4 200207497725286946 296326962900435074 185847944462014014 115307488565727174)) (.seq (.w4 240315624476056526 120119899441925810 203718684796321934 3025995843051774) (.seq (.w4 134058571820371766 142781903657964706 41878719833277390 8798779628916694) (.w4 120121681965029622 141236286620638702 6218070429658 0))))))))
def a3 : List (Nat × Nat) := [(113,192330786110578954505877255661074046884746164925882373),(2062,12856938938281980405356039918457763787751872750133087404916808),(2100,27040055238889919025176601423639744186347778506760),(2174,41016244540113432564436256625555658058879831359598),(130,735370841890798453883452801029),(1994,390663101016342146313229056434036518699022),(1770,708129208448498569316703322126),(1811,23097648901259382206434068204471312398),(1500,2752553576541592232608374289420517202908342216164176035934),(2000,6043844993309241699284401479187664465973837868),(2223,3738238085174016278659552479997483331389485625824185041455336358291133095844478079075905016365072),(1952,4549646058364637664037742160082185376177389592),(602,6277800628190512667798589947187629319469092348294785283604492),(2129,306288361987778489946000901249409508442159),(2222,34896217543320683180425875430924580047356806160415),(1470,34897455278239498595834522737083671491880285478943),(1932,18640235948685178154066017469045513713430724003947664329125947452150233032385148798318041570671276032158192754719),(1447,1750724544289389919781294209135528909847716125794203358199364300524172502101864634823443320867027922532567766295409403406651782719472434896179328967327243927563)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 271978917867755165 275924249243356498 137008037288804482 134056797909491942) (.w4 272014725110502562 44128012270371429 48631852592202214 5143697953063338)) (.seq (.w4 297168377064259726 3025995772531870 200348857855050266 17139125149830882) (.w4 13440638631617189 130538059874500998 269586324767705122 235387110749833942))) (.seq (.seq (.w4 4580078219501202 200348857855050266 142080166123868106 90284535579312615) (.w4 14848176659437618 297168377064259726 296322874107035778 142080166123869758)) (.seq (.w4 217968218161483142 780711275208685 302515233369293122 73257902113890314) (.w4 217934979529117014 142364269609157094 185570798936332834 1338090805073054)))) (.seq (.seq (.seq (.w4 24277730002927774 50174673580524586 3026433962737670 200064011388002534) (.w4 142219413137985250 250728183338995654 48344098232277166 57638317484213558)) (.seq (.w4 18938694799132050 310682186937335894 239614707177166390 134056797909491942) (.w4 89018675572708514 109566310183012138 60450305410271382 59887205145577138))) (.seq (.seq (.w4 60870825680635554 60589342107311210 299708884801754754 206999198230452770) (.w4 498368720871701 142501060184973046 117449791516640878 142364420110880018)) (.seq (.w4 200064007079270946 296323866215650874 142220903612225086 116886840509435358) (.seq (.w4 46092951496888278 4579631309856894 185847944516149478 142216398111706590) (.w4 39907853919555526 240029192992268026 185708778839416734 296323866215650870)))))) (.seq (.seq (.seq (.seq (.w4 284818658315802174 204424352377935881 73255806385588070 284509764218064238) (.w4 142781749039662382 38219365749170078 263675496476902750 35536355569112218)) (.seq (.w4 185847944516149478 67204583920963530 77337425335093262 59744891404225678) (.w4 60307858509340526 275356557683791490 37508243891199735 48773698040169006))) (.seq (.seq (.w4 35536355582477514 200348857729877058 267371715132198858 242422447619906349) (.w4 130541620504632270 120119903836504210 217513827782296190 9368365203521918)) (.seq (.w4 1900130076270574 44402688314114450 48630954944038118 185570798936329554) (.w4 4580078148850846 60307858546164722 98729171350652870 2604813969589950)))) (.seq (.seq (.seq (.w4 134058571820376318 189615980473947298 185704458352132654 197812589415270331) (.w4 75648794536740847 197673162013087450 5281274389796530 119697502293135026)) (.seq (.w4 1481435278413150 19633594958938770 492643527496974 240316414902600814) (.w4 35541883191892714 60307858550753294 59744891404224626 255932980204342210))) (.seq (.seq (.w4 202734201015831286 275923029509872966 142779352447655670 37507281533738414) (.w4 297167286183985158 4579640062451942 134056797909227066 1900000365219782)) (.seq (.w4 4997527320199178 48625491590321422 1449958414816826 39899754406543418) (.seq (.w4 12455660976799886 185569776701479430 5560301201724574 2605767396099114) (.w4 4579640062451942 141195562909898298 1481783062497790 40048592211485162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44402688314114102 48630954944038118 4580078148849378 8798839777041095) (.w4 19639989945307054 492643527496974 241160839832732782 14004524720790958)) (.seq (.w4 38351045098536966 200064007079272702 296323866215650874 142220903612225086) (.w4 205831893757169606 240878175073146582 142364127836965590 60450094936295078))) (.seq (.seq (.w4 60026374971262642 278879736536569474 211275888369071 25692818699521366) (.w4 275924914835095626 42862632503315906 37512852384317998 4580078148846258)) (.seq (.w4 292635783208043506 187256869736227486 43982589240218894 185569737823159398) (.w4 4580078148850846 185849967535129586 312057556591641950 141232876343725434)))) (.seq (.seq (.seq (.w4 123219190888729046 16818870775259586 200348857760552506 142216707477409506) (.w4 90009351697567706 212588015708997666 118858519077782722 43982589240218894)) (.seq (.w4 187251234736112778 185566040080715118 4580078148850846 134058571820368882) (.w4 187290748530791586 43981854798320909 142638589100359686 123219470058332610))) (.seq (.seq (.w4 33850885782966190 142787250934320522 48344493598907566 206962987353181634) (.w4 98167694623705750 79730001294855070 59744148342376102 202739664433645234)) (.seq (.w4 200064449474658434 134060504452764830 275357231869140642 312517074252538170) (.seq (.w4 120127672503869766 185711317415038358 3448835289452570 69596390978790039) (.w4 142115350647084622 8799759008599737 119985346707262794 132647322667359907)))))) (.seq (.seq (.seq (.seq (.w4 219969009025274 196827375643722126 122658891010219830 185848279509834274) (.w4 3455982067060306 215229121008570174 311386028755845810 311531473545795322)) (.seq (.w4 3448835226275562 145039282619879230 311564798299542690 232429239973252793) (.w4 220612955925580654 112384891146539002 115758003836623822 235387226930613454))) (.seq (.seq (.w4 72554275039024286 60450305434257386 60589342107305650 60026374971268182) (.w4 185848279457142402 144049009075490802 120127672425092682 232469625552571798)) (.seq (.w4 24137817394451725 190776758609182722 185710299403851338 259312015727992134) (.seq (.w4 202734192425633578 25127313310813778 190808717583646818 174023182305791673) (.w4 176560550161617762 178953023041770418 180782550262289202 181626927949222654))))) (.seq (.seq (.seq (.w4 182471309930468054 180079915076488046 182752729067624770 143910814365979430) (.w4 166568824160851410 112384607683548782 142075587607206862 202458498526022874)) (.seq (.w4 185708662946860478 107595985316156078 60449691334675694 60168199234848434) (.w4 60731239383238314 145038028560205498 137293803024882210 185847953195470846))) (.seq (.seq (.w4 269026316921899699 179516136071431430 180501234197533650 181343988315788178) (.w4 47083632837202818 143910814367552554 124485738144011318 180921574053057602)) (.seq (.w4 172761565690272922 197531346479683026 281128422402626634 187538860257253058) (.seq (.w4 71285752080567710 60307858557176818 255229292762565570 255932954433751714) (.w4 202734201015831286 122693577113148742 0 0))))))))
def a4 : List (Nat × Nat) := [(2023,2609467607817868823802267073425512698971701279),(494,5776080861229539710353166787921792448388497419),(507,128154586280662905784434728),(1722,13659856196907230218334836223779688676996341413025395823968267),(157,280416599246032221891546549987154531180561),(1713,105324043665912371102523607162007264776697293917083302229606416415),(1956,306288361987823059415041184010584040407087),(1009,12606722903304850401942043770089179535102311497734),(1960,1388600172672747359755205012605698697843164351424981345014963100549131),(2213,7285771736863334465611455689830719901208559021394287269465630253815362164402520580110),(1355,260769701795373550544025307579923203460106772003060744748530297620629796609078005713986502663),(684,17780684103871558598487228618461156314580946948431043187120311505005077096584614253491364139466758),(871,27087212605288897408514762589581934789372309135298083771800918371056258056943186078179330596383853777944133413938425486581251721322921995)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118012320542690717 144044924581777394 24245776634806810 142083997340336134) (.w4 170930921704852894 167693865051558630 164879016497058438 162486414768674322)) (.seq (.w4 159812312292725238 157560443757334958 154745612383359342 152212251690995994) (.w4 149678908179026134 147567781427089550 18933661242953806 190774108885291062))) (.seq (.seq (.w4 121950079515955126 25121747035038358 181766656193797322 168257725515633258) (.w4 72554274936659942 283097965466945322 126737709705791290 104646369347183062)) (.seq (.w4 128992095034214070 311564798352494618 90709303498050145 132648748543446806) (.w4 268745426212815570 108722963306188794 240174556351499290 126738207983213090)))) (.seq (.seq (.seq (.w4 199501486583515378 219341786402494022 224267427604143346 226241553587313330) (.w4 94648394209629682 60450047708038954 60870825680635570 73402993892756842)) (.seq (.w4 268745426047930042 205691157207518738 80579395639907826 199501486583516442) (.w4 102957677443520070 33851761980278534 118015567432319950 73398253278764507))) (.seq (.seq (.w4 41870002057191486 14003386802184362 202175563327676066 268747277070569414) (.w4 122375637979434418 109004502708587478 240174762502461142 126743615249129690)) (.seq (.w4 299282652111643094 185570781789362722 94650060710810782 109567328052905998) (.seq (.w4 60450305439370226 59744891404224178 255229292762565570 202734183835437730) (.w4 145039519004167762 281971948740383906 124908096585142270 218186897478979306)))))) (.seq (.seq (.seq (.seq (.w4 296323205059641594 5567572548321286 73402350569324698 97750790880824662) (.w4 235387110851937354 134337869145772058 224097017219714498 9368296532411590)) (.seq (.w4 34271049458457966 143913125070705854 117593058763542526 263677347464416514) (.w4 25266478879150106 143909848109717775 115760344520794542 18792773370186958))) (.seq (.seq (.w4 44121213359555238 47922585987911678 46940052085738942 200768149800944334) (.w4 250728222003011818 308568439115192866 18792502833908214 255236040121581670)) (.seq (.w4 199782536359774882 18234552276817446 221591177614656942 24419425390101198) (.w4 47926902294511626 282008409626449482 221172680474300181 143905346765915678)))) (.seq (.seq (.seq (.w4 115760902877809786 144053424412230594 55527723172300122 296470281646572942) (.w4 95779649874105502 25263811704459290 121810089350963435 221169231394439614)) (.seq (.w4 221457076079362634 14004911278457446 43839734065463298 282958890246931686) (.w4 202452339567826190 3026626989986974 33606747125121562 206815266052571821))) (.seq (.seq (.w4 25263811562641582 33606747125121562 289292656855554197 25263811704331554) (.w4 262442024577073238 222302535869859213 143912089843205458 142078293497943250)) (.seq (.w4 204990433294093530 144049138197927626 33569612593824706 186556588439568470) (.seq (.w4 73823699873500566 137290852285750322 185711519277719866 98167591524175594) (.w4 95351488810519790 105906783256775778 95779649805682374 98735158535194286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 263677871390525118 235392595580227610 254005489310436946 57071561984380829) (.w4 120684159563008454 295761045128544266 224829415617273838 141519445217054394)) (.seq (.w4 302797490283810322 199923724912893958 128991575459827026 143906338964967146) (.w4 34273175583526158 245133096037320026 306886247372496237 123923458215969498))) (.seq (.seq (.w4 34273166993722846 267228881709106522 281236776941852973 50181000119124526) (.w4 261282881874101810 132645170860727662 296330935845592254 34271049484278582)) (.seq (.w4 117590567659704314 119982520675273986 134339600017331362 102389239412885722) (.w4 60307858554030058 255932945843554966 235385298314267382 123646440397049426)))) (.seq (.seq (.seq (.w4 36943940771841042 217752769077406 311663436524879874 296331279329984670) (.w4 132653524536205462 73678315101296870 38635423659396438 235387110851936986)) (.seq (.w4 79731886945146010 60449747085756202 145033918276503218 38671312270464162) (.w4 303362428666054405 144044821487616502 47922586017012346 185569561844581034))) (.seq (.seq (.w4 199501486574867614 222266957567825458 264516111554250126 54790140980041862) (.w4 220748307411043882 139824118517400742 89582170988679094 135890276425337366)) (.seq (.w4 185569656464933590 199780552074925214 141482449545926182 121950066686888434) (.seq (.w4 217509807593921147 189649935467349230 185709294239944646 261569059705755779) (.w4 50885220006959962 205265650449980206 197953322722859698 215264020925055682)))))) (.seq (.seq (.seq (.seq (.w4 77337219200257458 124347895371073650 60731239383241910 60168199234848442) (.w4 60870825680635562 80434715263306850 104645506170559982 73824713358245970)) (.seq (.w4 59744891404224526 202734192425634010 215298844450950738 14004786693349545) (.w4 187534230296926382 142074496830477930 185708778999716002 220749944044588438))) (.seq (.seq (.w4 132654125836730450 186548719852264638 60589342107311210 60168199234853410) (.w4 60870825680635562 72558222096665698 79729610422684310 128992095034214070)) (.seq (.w4 215297272530931738 198236090361519961 60307858520738010 74944535818602610) (.seq (.w4 128992095034738374 14005083316330331 202173720814617126 123223760758316274) (.w4 204427234321042866 2891687687561050 238485762410217722 258894836963020182))))) (.seq (.seq (.seq (.w4 207237130640492782 253968277596474830 299281930737356226 134339595805991550) (.w4 104640536735975642 60450305439370078 111537700163225266 61012933220566694)) (.seq (.w4 60168199234848450 60731239383238314 145038028560205498 128993091689583778) (.w4 4301535664906930 299282368824022570 57887800243069618 47078427446674846))) (.seq (.seq (.w4 34270894867423458 144330398277640194 185708778919497738 200205182654550042) (.w4 25271309474567742 284786729484223790 48344493598384358 200345477761269882)) (.seq (.w4 501674732781698 56934101562098982 43137528662925350 144330398418142158) (.seq (.w4 185708778919497738 200205182654550042 258749756108674622 90707744411552406) (.w4 133209877472543450 284502673159430270 241009966 0))))))))
def a5 : List (Nat × Nat) := [(2102,2372494681310881711068831192764587804138551311281704534154),(1325,377181607287106334577190709777797564736775033625100360),(238,70763626626940883737632336786795810818429151773846907219863519238),(1883,17636231371381861367966),(1879,15895179656245617230816686824827707851798831448071),(1694,335256785887859495625966136272354907555130515619438623),(1568,846022853808631491144251340340406666561849118044178186246),(2213,2509114261403881389630082932498722563295805487),(30,104502195498365960863787609785139166926188124595831887638487752735),(329,190088386258805185780613250473087335494856296953667615),(1838,216712666827340393034867018366551202528528733180355038083123606691411292142460729964361002200016542089227)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129553279940892289 185571421715366898 200345486313198750 258782222842003586) (.w4 34278445407477973 185286553574908350 46374477769940154 117167547610890362)) (.seq (.w4 4579631402256438 250450188165087355 14992560572930982 125753152877167014) (.w4 9368275020087678 14144175599067118 44122557661904914 48630954812839182))) (.seq (.seq (.w4 185708778910977470 4580078148849690 185849967535129586 19638666063486058) (.w4 200207944415380122 352992659284035 189651833695962306 4580078148850846)) (.seq (.w4 185849967535129586 287598365306298415 211125596783670 258787162031981246) (.w4 258754717844701849 185849967535129586 287570719813730434 37648500087915714)))) (.seq (.seq (.seq (.w4 44122557661904914 2894431109223990 502083837689930 37507693859635206) (.w4 9367914265247746 296323866397705410 36635606277756478 203542712449434922)) (.seq (.w4 75648712941307606 197812589378998014 218361684469288362 37085481415019950) (.w4 284228134536413198 19633586369006942 289852548827256078 269586393461890234))) (.seq (.seq (.w4 200062765833852058 296323866215650874 76070495972300350 46415370356329110) (.w4 40040225615192045 44402688314114450 48630954944038118 4580078148848978)) (.seq (.w4 8796520383940711 38353089554874374 200062001330853462 200348857731716666) (.seq (.w4 25125512684868770 196546844286488386 59744891554962110 60307858548919338) (.w4 202734209606028226 302515499771927603 8796137273918154 245098173646700618)))))) (.seq (.seq (.seq (.seq (.w4 37226373755345719 2181454727283830 37653065621773110 73396908896362542) (.w4 200064007079267670 296323866215650874 46345298973365822 104641773706873590)) (.seq (.w4 60589333481195198 202739664213837474 4298165034229062 275362403105579646) (.w4 245138653881901382 289993488434925125 260159034813907366 77618208784582758))) (.seq (.seq (.w4 25124547486747118 270428254256562714 193308912524529206 310685485409834434) (.w4 185570781779141298 200205182616540318 296323866490110082 245139027426088510)) (.seq (.w4 40049047478018029 44402688314114102 36626990573094118 244812876141102110) (.seq (.w4 37233842550408302 1905743606521742 18931316045317162 255934857176219734) (.w4 104641335762821590 60307862799976126 185708779018458754 200205182616542534))))) (.seq (.seq (.seq (.w4 200348857760546946 129092594060301474 37090309105852342 4298165034228534) (.w4 312516739282313878 127122269433307774 88031567506383334 73397445802528234)) (.seq (.w4 186837243038076246 263678867878251926 125749038305447430 60448926747003362) (.w4 145039055057389234 50595188441060514 12886256951559278 260158948828579010))) (.seq (.seq (.w4 212590215758890 60308137798207158 202732444335276086 22170039490776566) (.w4 200062765833852058 35536346810488378 121954705350795494 37198955521573838)) (.seq (.w4 123215677542827050 1909020686095630 137434566276874326 60449944840642030) (.seq (.w4 185710299406468786 200205182616542534 200348857760546946 129097163905504418) (.w4 186834996715921334 37088049802715394 311522561644105754 310687542798392978))))))) (.seq (.seq (.seq (.seq (.seq (.w4 101409096704434490 42863887556218518 287600830626729350 39618043225512134) (.w4 24699435649401442 145035644686762674 184999568215839906 3451966319957138)) (.seq (.w4 131350071876321994 21884699041404938 271413683055690318 196827375592214262) (.w4 205273269765217206 123784769361611994 133495162201773622 109566310153132698))) (.seq (.seq (.w4 60307858557176818 202734201015831286 134902554227969582 23574609724742583) (.w4 33851452843302234 25128451455648718 125475384381735010 60448720588579286)) (.seq (.w4 134478744088807090 189508682567323182 185569561841042462 200064011336490310) (.w4 311522561475286586 310687542798392978 248903659538063674 125188167000457638)))) (.seq (.seq (.seq (.w4 6974595476430066 204421603618917698 80580989072769290 636301565559922) (.w4 44122557912645642 201608760790551894 119982486434153830 145035649132337698)) (.seq (.w4 296322921505035830 3486162850223678 269586324767577281 185848279556230550) (.w4 123223004930675907 499244875318322 287604386852968114 145038209024723674))) (.seq (.seq (.w4 189644364947723830 185562518016033838 200348857900406330 8800157342864546) (.w4 43136248545739142 5287180127115686 5559558154945578 2605767396098086)) (.seq (.w4 296328891509443922 4581220596913726 125335415775206327 123641137053768630) (.seq (.w4 4579635682413586 185849967535129586 240281695261232470 69598448235775018) (.w4 126877828609546210 204427234309249974 223141527821687474 189647457101488346)))))) (.seq (.seq (.seq (.seq (.w4 186977649612496942 185708779018453090 4580078148853062 299287750384353402) (.w4 296323866245926250 311531967672555070 64530352554707162 109566310180916126)) (.seq (.w4 116463722711681174 59886711191701174 60870825680635554 185848279616132738) (.w4 197672079590981731 93805055938202478 126877579574059226 33848042525363718))) (.seq (.seq (.w4 105905065327657934 61012589669584110 239607414375122614 185848279556232834) (.w4 299708884846313594 37093461718934194 128564286440636515 48771327304211698)) (.seq (.w4 290030888905540966 496504663775709 287601011008675058 240316414811374794) (.seq (.w4 185708779069309998 212250877035506 296322921321007034 200205182654551614) (.w4 19633088222109747 37647546747126150 73396908840914474 24286066633279534))))) (.seq (.seq (.seq (.w4 95068179839517150 2606102492022714 129134898381390454 3454049388924386) (.w4 145035649132334418 4292633167730230 310687542798392978 296323866245931322)) (.seq (.w4 3492759919990334 637641600213197 189648174384094450 200064006951732586) (.w4 200348857760552506 121958097389851810 43136639463397914 37648414330523054))) (.seq (.seq (.w4 25966807518355662 288584343733993478 269586711360241746 104641232673645014) (.w4 59886234482313230 202734192424978102 263677351815879202 4580078148849690)) (.seq (.w4 310687542798385274 296323866323919162 119143790975981118 37084433483237426) (.seq (.w4 285630672444694162 3456875477669306 311522561644105754 310687542798392978) (.w4 29344634982474042 247811093938376434 0 0))))))))
def a6 : List (Nat × Nat) := [(30,12907155752165073851466726233883989935868999349457643272265759),(2064,10345730371856789449094525240015126982557447329468514715156491),(1838,50348688799015618446858466310257631246),(2059,2297213610919761359834487775111508382089232415),(267,58988670771617571620733212202079870990),(2019,10345644560337678180760659053108520840394013658627066692886542),(260,6734265100290543251833845604261899),(537,155187204382838413217374892934698392346635),(437,594271671494291804690225438767),(1804,12856987990114467388848308952551712562986734900899267489087600),(1741,1379400152916078812457573704261819422768276658468134707234),(13,483223892523067551694399404360614197444619),(263,20554664029420596546792583104738288418367839141935),(24,20554664029420596343849644219396896483689481232418),(1760,214763655567940276349774318740814359658244310413318106282042007574)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14148187061558145 6834940100281042 252279547942470058 257342030153584346) (.w4 123223760742194418 185428824352692286 111536918509327502 134867358091644398)) (.seq (.w4 39626378788570886 24285113038865390 200064002656903614 33851451658043522) (.w4 133774124623011058 108722963313135354 204427234309245978 125476501073238698))) (.seq (.seq (.w4 95352880387400150 102389866515860718 61011537388702622 60870795573528230) (.w4 239608032849888930 185144063739500162 235384581001385106 4579640010939718)) (.seq (.w4 299708884846313594 37128646091023026 22169992251117033 275353027150027574) (.w4 299287750418964806 200348857761992130 304035640151974550 215117257508324394)))) (.seq (.seq (.seq (.w4 240453823713845394 38216333497139930 185849967535129586 123219190899310691) (.w4 241163201910473334 224272667382980734 97750069326317606 98167694623705750)) (.seq (.w4 79729756493252758 60307837030172326 263678867955325594 299708884560187418) (.w4 310686696526127794 37653065646408238 185849967535129586 185562518027961406))) (.seq (.seq (.w4 185712622981423418 22173512996979742 4299973196841690 284791844941012626) (.w4 299287750418039838 124486068802067255 493734685516226 25271156053836910)) (.seq (.w4 19638985191530382 35537364890092830 38215899779375334 200204740104095070) (.seq (.w4 101405780958352542 302664900216692626 244816380848177870 37653065646413366) (.w4 38216342250390514 185709225648652418 60731239383239582 121956217238259386)))))) (.seq (.seq (.seq (.seq (.w4 48346623878037602 60307858557177282 185851165690107522 37093019276216370) (.w4 299709988619223162 284404413131334322 124482314935141637 265088338701911082)) (.seq (.w4 3451790318701998 284782438929075538 37653065646408238 38216342250390514) (.w4 200208210606227586 275360375721497758 116463396493793946 60307858549316782))) (.seq (.seq (.w4 185848279616132738 123928865452008062 90854016974685214 244816617037565398) (.w4 304067142605019198 35541883054268694 104643994283090150 101719860158597962)) (.seq (.w4 213840252440237 121950066634459754 287598365536362946 258889712943957102) (.w4 98735158482503918 79730675586370198 60589333481195198 235389636230842018)))) (.seq (.seq (.seq (.w4 4298598825925958 19642361056928070 35537364890092830 38215899779375334) (.w4 299283931906245982 37089995681109562 3491656168572978 127582255060422213)) (.seq (.w4 25271615711549470 123925464035167798 189644364947726238 48344493366772782) (.w4 200208210606227586 193168316929610910 95211279630144886 145035962674388486))) (.seq (.seq (.w4 90711651762803874 1485232013905450 287598275077799994 128564728560820110) (.w4 72974756461616370 129557110899411598 73816918051591610 37653065621773110)) (.seq (.w4 185571421715366898 200064011336488094 4292633167861306 310687542798392978) (.seq (.w4 37085494310281530 35403373773300374 200064002633440602 287569942256096826) (.w4 258745878816687206 260720284059239090 25266208247449650 94654029127680730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 202736468758169270 185286553568218730 48344493561943306 200058479287534622) (.w4 185849516422668950 299710018716901690 222163167638953618 16015003201241806)) (.seq (.w4 309699154598633701 134197058493816962 48766585543923262 27233714391846878) (.w4 305194996879399558 122938510591724018 209628929407255082 211125596783754))) (.seq (.seq (.w4 33286110414308978 201045239472652722 291406008575000578 186131013023111918) (.w4 15977890442838146 34278466853342522 43137528573400634 134196783725481950)) (.seq (.w4 117872016736718818 304946764786503662 65936293024173841 238907936168550862) (.w4 187960634622416562 55528019583372698 290693284377593230 207243762244586902)))) (.seq (.seq (.seq (.w4 74945725715651774 77337571369880522 60730659391867742 60589333481195206) (.w4 202734192424978114 304912194761596230 15977890377959662 34270894867423318)) (.seq (.w4 143486243935817698 117167547610762522 235387110850234422 134201598529446526) (.w4 200345924451110478 312517099936219266 214984155298242874 140529176079305934))) (.seq (.seq (.w4 118575322031653326 5137646433796522 1337175813193870 214660383181558) (.w4 282954565082613438 2464746495346362 296330094102774298 126594137660133402)) (.seq (.w4 200345924384788198 48630946292760706 209031083695869934 204847840522735014) (.seq (.w4 73819791472531130 142925029202136654 189934536176275426 5003578929124634) (.w4 2471541078163614 25122339836469478 143490315549344422 201326461191128426)))))) (.seq (.seq (.seq (.seq (.w4 200203172655992254 137153043945821758 109430301457817275 60171313032793082) (.w4 204708928334796294 235389829562703310 200205182601465574 186269873460023262)) (.seq (.w4 58196534357302735 222013411776595594 23433425341977886 59329044246102558) (.w4 222861547284791902 184723633734099018 200203172608414842 15982151114621058))) (.seq (.seq (.w4 299287750407036562 311531967577129674 122372381340962266 636512041115118) (.w4 60306767560771254 263677871541001730 43144915865903334 200343746841352738)) (.seq (.w4 15982151114621058 299287750407036562 311531967577129674 60309430504169547) (.seq (.w4 140499426023120366 93946416053420494 211600649928778306 91411736979510970) (.w4 206814449972744114 122935542550954678 310685189071901966 128849266097070406))))) (.seq (.seq (.seq (.w4 142919059197728310 15982838467338902 114352676651111598 217654840092462202) (.w4 204852191181346714 253539794343499450 121812069394743302 20763154153013938)) (.seq (.w4 19077383609718610 14992586343259598 21323020348621222 122377385780773018) (.w4 186274387381786814 184301369727980714 134202341569010210 4580078148849230))) (.seq (.seq (.w4 25122129428942814 311531967577132558 37225441484244147 1760376103698474) (.w4 36243637725757458 270294573418873534 263678464057212998 143483160151007462)) (.seq (.w4 128849266059845706 143064018456745534 299708884571070138 126594137706013310) (.seq (.w4 290878711259533114 200207325950320813 252660267704718910 5425770183983354) (.w4 11501570 0 0 0))))))))
def a7 : List (Nat × Nat) := [(922,280421583627909909988206869530558270324767),(1878,18818773900654685587109250033751790578779734458399),(2213,306288361987778489945078482970485377728559),(113,349847661910787701681797470278110618845231),(1966,7068176930123528738190977879810679444039505915410703746057059128731623455),(1915,191584050329631332824187942815945086551572272072671328),(2066,1379400152916078812457574028854654925009694699898295271471),(300,1806515548119331495477579099888525447824285710),(87,385383002487517175505500826902240628001530314206838790)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 42297389845780669 120121686260129070 134197058493292618 142919059197859386) (.w4 311522918211063610 310687542798392978 109989659914117434 67489662427268806)) (.seq (.w4 204852723704731490 97610306733414026 235387085032851714 93908380949745230) (.w4 132508333247236498 5559283275202986 122373090813610626 2471133112246122))) (.seq (.seq (.w4 296330828542181914 128849266059841562 142919059197859386 94470416059794122) (.w4 204705543900564654 130682985031338386 14992277098401462 300834011563622822)) (.seq (.w4 128849266059837790 142919059197728310 34516246020424394 9365655251386370) (.w4 250445879382086862 89723011616410634 14848073688192807 98735261752692406)))) (.seq (.seq (.seq (.w4 94648175034698990 60307862799976126 202732427171536366 145039025026964806) (.w4 200343746841352738 143485732829073374 263679910619878658 244251541257100783)) (.seq (.w4 89864315952335683 197953322632679402 114356216778792930 217652361896332186) (.w4 200062271864641406 114211659990799530 100841887279418538 244256321412861318))) (.seq (.seq (.w4 198089232483811946 101830000511489530 269447889427827842 122379473325463230) (.w4 184442158837859658 189222135311832182 128849266059837790 25126003214980662)) (.seq (.w4 12354093450071566 71019630500877 296323359413444142 263785431278097982) (.seq (.w4 119422654544154026 210059864691511274 40462288015529910 39478250621305442) (.w4 211129855312558 5559317626552322 241724957767172250 184723633734099302)))))) (.seq (.seq (.seq (.seq (.w4 262835452325336190 73678315101163190 141375095589244246 34270611385946094) (.w4 126602246348934538 310682191247770802 200062435204866374 142919059197859386)) (.seq (.w4 312511958742147386 270007063174554262 287605366118354614 14003386562708582) (.w4 249038973535846782 71145594370726914 33847956516048090 106612961963479018))) (.seq (.seq (.w4 265082385885633778 122518647446637998 197671809088820690 105907049712654002) (.w4 109567585799309974 72553368650713066 59885663219550850 60870795792811702)) (.seq (.w4 263677871390262946 119983135062694554 200062271864642082 80576573626979902) (.w4 238309751271133154 60167103977559474 86908253153200762 132504802785037954)))) (.seq (.seq (.seq (.w4 14144291810384310 122935542677045258 250026528413778642 134199339142813282) (.w4 4580078148849230 94619017688845838 86912041313437366 130678900624529086)) (.seq (.w4 122371703822294510 23432948793285106 128849266129967650 126602504156676226) (.w4 86909385929756070 231586425468160610 269584499452085942 126597303037400706))) (.seq (.seq (.w4 60167602063188043 203301553451243014 135750183257577146 132507113459876562) (.w4 5700484613218794 351863061414582 122935503937012974 128849266035332366)) (.seq (.w4 120823273525941814 184442102920711694 80578210256721070 142919407161380834) (.seq (.w4 312516739282313878 71890805644665470 229620193829264061 229654854163172250) (.w4 240452410539052725 23435220628999526 5841355294579130 261703711091788838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 197953326888977518 210621002428126710 204850421722451366 47643374533416634) (.w4 128849266059845190 120827495296603702 184299604457621746 196545587050779770)) (.seq (.w4 14988751037962943 140534081083612802 106616500884671018 265082385885633778) (.w4 196827341230380758 255235245720802802 68471710902065834 116462408449067970))) (.seq (.seq (.w4 104641447282936974 61011537357113986 60596518962005670 60307837030565546) (.w4 235387110979475074 80576573809036878 195454811331039202 70877720289957)) (.seq (.w4 141370972415525418 14996498941680254 218362599353814342 71431158208730574) (.w4 76212234110176154 211602548272334794 134200378591353214 200345924451110478)))) (.seq (.seq (.seq (.w4 184442102882568434 203160768711825030 240872986688165298 142919059194318350) (.w4 79032056342675931 240175367968594206 94649304651602610 60449180112586898)) (.seq (.w4 71426601136228014 195561167672645122 202879293735240154 240872986688165298) (.w4 4581151955814394 143062115894497246 15982151164562958 312516739282313878))) (.seq (.seq (.w4 277859227632738942 198232066172456342 197669554233218554 204708881083864958) (.w4 76494173036942982 60167129648531114 141378763567860358 270005917265760238)) (.seq (.w4 299709962812200402 142919059197595214 276762729734414650 312511456472535010) (.seq (.w4 63265878844220054 34278415581224443 40892939857107474 304345245917840486) (.w4 124765099879892602 123641137091386874 108723036470709102 204427479113993626)))))) (.seq (.seq (.seq (.seq (.w4 98734677681313266 116463181558254530 61011554582465678 60596518962005670) (.w4 8797933471336130 296330094159533698 128849266059841562 142925033497237046)) (.seq (.w4 132508011174365426 58344580849043494 270008678938379626 122374387992825834) (.w4 196683957940330362 255937155046119126 95774873969040470 116463181558254530))) (.seq (.seq (.w4 60167129652333710 295902414011303622 59744921436096186 134200378668418738) (.w4 80576573626977870 287570526637068258 201184662694994410 272679049089056770)) (.seq (.w4 186130952795921110 91557077619545262 119982469313667442 287564066869679674) (.seq (.w4 37367008171072006 122378313498689538 135743933958133730 225533309272130258) (.w4 77342094105581062 102248974377617194 217652361896331902 283521917512521598))))) (.seq (.seq (.seq (.w4 200205182601468450 120123812220567682 134195435095661870 184581079434204734) (.w4 283559691732587690 120684241233714289 5287179974415958 5841123333185178)) (.seq (.w4 498617970136578 48626020046151774 287603248838809278 195558491969231506) (.w4 238620619943255930 4580078148852258 73680063143021930 134195435095661870))) (.seq (.seq (.w4 184299604457494078 196548739556775038 275362402892193466 299287750418964806) (.w4 205690981101117307 240176312985656474 109567688868694690 295902414012352174)) (.seq (.w4 202734192426026666 52707011058305266 18515889635525106 352653347848434) (.seq (.w4 5699870426071054 241716801611694246 139686099821986514 121529439057545622) (.w4 5344998 0 0 0))))))))
def a8 : List (Nat × Nat) := [(300,191583319578796333154380916334059294871217364653408328),(1539,103274274023892392465232005858804686618029525926240260),(1481,115352642753849859833005035581887347671386038571493339905332511311344117465152),(1915,23386724893752163232075626415645153391243051450464),(720,170160127190739169858944198974602645618693),(1907,956380491774082048768025965912076502611430559071885950980),(1966,2509114261403881414403391492277623097609682991),(1631,105324445615017716849556861554996719088679045082232000831294406752),(1396,20554664029420596343963544375081948811848776679471),(1918,25613677042937334077844499456550940634688214924752104171601992),(2057,57902505411571947423260490791409097155948053863380599387570776166091398045700),(2071,1262884089680635366605764185744978293968178728861666738181),(2014,20554664029420596343923921226807310486249641852975),(1958,57903085215569364169847981204823278419520727284497377883526839538613849473136),(40,46141432603055431186503086176697918299413626477845059086479441495519993593861)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 184582840242998913 240414989633787010 77200970040809702 94507059603244838) (.w4 275640617979157174 34133219776989682 283519391912887234 120121694795014182)) (.seq (.w4 310685188995093970 142919059131277638 276762729734414650 275362403168358370) (.w4 61013057820071379 210615710944794106 203020078561560418 73819791453263494))) (.seq (.seq (.w4 276762729902574906 299709962812198882 312517099923119762 60449746047828422) (.w4 202740579041872602 186274387381750491 98205206931379370 50884008970228913)) (.seq (.w4 211129865536474 8805050181681326 120121686260129070 98168824367614682) (.w4 235387312621290566 4580082377494246 126632916732022210 49723170553008101)))) (.seq (.seq (.seq (.w4 44685494777486122 24846688602750998 292066837550662322 123220045522863750) (.w4 143485402265488506 217232034897530802 25262956874504362 123919498269757158)) (.seq (.w4 269586393551799646 116467455064737842 128851357545858742 265789075519742203) (.w4 198236090346702674 218363084628623362 119983087788950730 142920394750365414))) (.seq (.seq (.w4 235391676398116166 77338374537414874 95351969846724278 207237809233397842) (.w4 59887041963429326 292139773684942498 204421247043967665 186412590909162502)) (.seq (.w4 34693133104258774 24840173137887282 141371397813240498 4580078234574066) (.seq (.w4 235391676398110046 8798547668044418 72552428198629046 59744891404226062) (.w4 202734192425634010 200348857847451674 207350420122832862 65976747351934802)))))) (.seq (.seq (.seq (.seq (.w4 90854018152204905 186413883634946026 290693284377593230 122518647369833838) (.w4 25547996693862066 297030654694465646 255938774174209794 105907247149423790)) (.seq (.w4 76071522395294818 104641447252921342 61011554554677890 60591223267329702) (.w4 269584499393758914 296330094159533698 310685188988932122 4580082377494246))) (.seq (.seq (.w4 73821174226685378 311522918086544910 275362029506208070 69319486076526843) (.w4 121527733997082590 66221130808629114 66256104905050362 188940510016905697)) (.seq (.w4 37647898758157542 189650549499561190 19070395722700598 200065140799635458) (.w4 186130956949586050 200205873994732718 140529008770581059 20340288688294502)))) (.seq (.seq (.seq (.w4 255235245763921754 111537691573684982 60731114656041622 60448578814019246) (.w4 60870795573661078 202740579041871522 128854651948834118 15977568320163130)) (.seq (.w4 184304144383549766 143060217429955714 134197556872552698 93909111252001430) (.w4 89724437626685986 286471868496019918 222717846440973430 188275717668274698))) (.seq (.seq (.w4 140529120439765613 121950066631315378 233837804569171174 184723577836996450) (.w4 134197380609540814 143311714774226566 298718104407968250 143204438244133270)) (.seq (.w4 20342311717765582 48343467103290006 200203172644192974 143165831852396510) (.seq (.w4 81982965088852726 140535403780447446 33848407612657586 135741928255062990) (.w4 18367013349037174 20375846823859770 217236403134730161 210620469602097214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 80855866949703174 188943812610035042 94508343821666090 60448797871507826) (.w4 119985166508951214 4577900703455778 126595623596918110 275362029494272454)) (.seq (.w4 143066453722469550 142925029140799738 203160768711825030 312511778400310974) (.w4 352501986337430 19071340605932110 66220740148010990 142925024848577230))) (.seq (.seq (.w4 184440844614967958 137192931476182146 217510237188464257 141371080044773758) (.w4 218357973674040562 120543671158904282 4580078087507282 94654188003725278)) (.seq (.w4 70019260636662686 60870825651800178 60589342107311210 258890653760560454) (.w4 73818635911760534 60449184465487886 66256104874641074 265790149188715917)))) (.seq (.seq (.seq (.w4 269977799343408770 197953322722860722 143485801611205582 92402014560755195) (.w4 130676877795723798 13447068023590210 270010878124821934 260720511481225002)) (.seq (.w4 66221131014672366 4580078087507282 186271703154625850 269586393493610746) (.w4 104640291941190274 70020454647531670 142920394846706862 72552428198629046))) (.seq (.seq (.w4 137157815906668046 207237792053004506 98735158712798670 105913006665041598) (.w4 95353052179007174 60026374971268182 123926542119010758 59744891414319074)) (.seq (.w4 311526362796201602 89583724620784306 270043777402473066 119556945188297341) (.seq (.w4 119982997582716546 93633314102644302 265086758126291498 204427444754389054) (.w4 25547996693861874 124347895552739162 255235245653826518 68471710902066366)))))) (.seq (.seq (.seq (.seq (.w4 106189838824310866 77337386668329622 94648175072054110 61011537357113562) (.w4 60026387823265446 269584499393758914 235387110979475074 4580073787564670)) (.seq (.w4 297028721999679454 143063520364005614 312516739315990982 140493335827128634) (.w4 238623274108521002 265082707905683826 196405828891381166 200205182593209818))) (.seq (.seq (.w4 184442102882435202 71395085792253054 91272548899327330 280703783126765490) (.w4 14716355680475774 265787117133172354 4580078148849382 186271698859660406)) (.seq (.w4 32020365492457142 260724634773164010 268179426804568046 9083609054909954) (.seq (.w4 196407929090671810 261421828206694070 114351178603239190 94508343821666522) (.w4 60448797865871478 235389906960320174 200062271864644222 186130956973314014))))) (.seq (.seq (.seq (.w4 137151137252709550 311522918086544910 275362029506208070 203020031223469702) (.w4 217687847050614414 260719931933659117 60167322911841542 141373540873210070)) (.seq (.w4 23440254429238590 39899093003994162 239332875898263042 217656493713069922) (.w4 4580073956907554 186127581193373022 137151137088610554 311522918086544910))) (.seq (.seq (.w4 275362029506208070 70023151970752134 112668242948429867 211602114532674382) (.w4 94366322097325734 143486183760923270 121950079515958778 210581768827771426)) (.seq (.w4 207947823164495310 76212234110176154 211600649903212490 80433727425419810) (.seq (.w4 203160768711825030 9640918578075326 23160840950710650 302098849351009866) (.w4 134196856740054218 48343467023078970 125013982 0))))))))
def a9 : List (Nat × Nat) := [(1016,306288361987778489945078555038524776120367),(694,1569456541670575713379072646954995655468928596533767307344),(697,2297172777035730847218871100121350157321224197),(899,12856883754224838573086425612153081737059033398559101254230047),(1781,377181607287106334577353013623490506922893080940609608),(317,50346964794200215708566913338489282594),(468,21495408031678647547762217287169857965030284623039318585294888),(2110,306288361987778489945078482967736061648900),(974,306288361987778492969164000513373084581935),(1918,335256785865558750427435513130819115495505859275251743),(497,306288361987778489945816433808672412925999),(1905,15643870395588733616264),(1546,2509114261403881389630082932471693818034782255),(768,3885782479000945013246956349754918835472520002666526648500670350185450028632451178527),(915,31832238988695774301462668764240857790799472411008263422129295732670760881879987817537541),(953,10546994119919694580809402895912885145816551552142133342256582510824906781)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19493119292146533 276483110302187774 132508079885589746 94648012006956294) (.w4 64389756801060010 31175116828903434 16959616853803410 492592002696886)) (.seq (.w4 39900291347974266 197953322722854894 122940623719833582 25547996752450998) (.w4 203020078378194986 70023091842782866 184442158711638254 48347190641893626))) (.seq (.seq (.w4 200058827309125058 299708884846317534 312517074252538170 52425979502698823) (.w4 57921282829125210 494108121826414 38219099566964738 43137507176816866)) (.seq (.w4 139263990432206698 117167547610762522 185568488173800926 296322917056713886) (.w4 138700873032209570 296189871951218007 9368365239967006 14286072729640942)))) (.seq (.seq (.seq (.w4 43139796353351694 119986798523521838 185708778985690678 185852896430982130) (.w4 138557227788867134 256496002279903078 196827984251686362 119839717334391758)) (.seq (.w4 43845514113031274 217791428604002306 196857014964265114 88040075843404929) (.w4 495319288054930 139126332434751714 121950071009123478 255797856420299978))) (.seq (.seq (.w4 262267442975674230 119982400448304602 185708778985690678 72550310571743898) (.w4 71286662538136034 98735158587755662 145038028427822782 38352432427506210)) (.seq (.w4 185852896544096330 136449073161115198 267901748391517386 261843937534871702) (.seq (.w4 71572509790050 247636284481937390 244814280498679210 204985300884460814) (.w4 200205182673161662 35540641946473626 200345486454095998 55811365961827394)))))) (.seq (.seq (.seq (.seq (.w4 123216081339613582 218354666310536218 197672040957810390 255791804796177254) (.w4 4440543251336530 72554253505208550 113085915591936862 59744891404225774)) (.seq (.w4 95773718455978946 98735158535194286 125890853768857278 64536052015239014) (.w4 304768498015865866 261843937534872478 185848279582576186 138844715844833122))) (.seq (.seq (.w4 310687542798389086 265085722123542842 205269154260164106 90993067851060930) (.w4 205023143745751542 139120443944802785 6267038250107198 138141238728262590)) (.seq (.w4 25829454509443494 224828590774883802 138001364597935778 93804394403006798) (.w4 260156556735352202 310681667131088074 35543528164496954 94647827170918526)))) (.seq (.seq (.seq (.w4 102388492103911438 108018382499284970 59886711244000398 60870825658877602) (.w4 98729179940850338 2604813969589950 104642559861263866 263679675276527286)) (.seq (.w4 133634478070243558 48067523912736238 128150616524394338 235392986528292286) (.w4 41876998679594667 123641137173434226 205688120653187046 260722229650198362))) (.seq (.seq (.w4 80581242504157866 4442712135239338 72553063669631634 109566310180914986) (.w4 59744891404225534 48063709903522754 125889762826461498 60449944686109142)) (.seq (.w4 138419230609049266 235391624879611206 138702908833210598 312516739154906838) (.seq (.w4 56507744649250507 39908078065229806 43143365248090518 185708778985557330) (.w4 8797263404925938 56547400005787878 207347718573856409 75476515965048322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 257626262605597262 135181499518096882 196825069013376050 185709225695055654) (.w4 116460406938606234 105907281473373878 48063709903521874 296322861224759146)) (.seq (.w4 131802382403835454 263675526393825318 138704970368880186 59885684706973338) (.w4 185848279580870306 102952789522878306 197672221415245574 91418029079468122))) (.seq (.seq (.w4 275638058248374854 224266912253280330 61154104513334946 235387686543363578) (.w4 138704107080458878 185848279582576186 64531628146105790 113084932080077726)) (.seq (.w4 95351488810519790 61012933220566694 138557524261013186 299287806241607518) (.w4 37508243869568875 139267216104557994 35541878835846510 3027288406818942)))) (.seq (.seq (.seq (.w4 200344043242201318 258294139616694118 268320261996514750 50179697675701818) (.w4 293373081945310542 185565511697899662 66080414797332566 267897470656645358)) (.seq (.w4 35541883205522998 133636359252418790 38214138875419754 131767491162607462) (.w4 37514441239240850 284087839519606046 35542321235432602 133636359355302014))) (.seq (.seq (.w4 102389716154255578 59886711191701174 60731239383238306 145038028615255738) (.w4 128148666729829538 138560290011678038 284116581604824219 37234568337097769)) (.seq (.w4 292950869524546082 196683906563772274 57213549493556614 185709225662160318) (.seq (.w4 235391259676443634 46937118565535290 185852896553926742 133634478070239074) (.w4 123219470190675547 37507938693219590 211125604385314 293235510122452238)))))) (.seq (.seq (.seq (.seq (.w4 46936044761583266 185709225662156582 185852896430982130 138697960982255166) (.w4 207486407368576866 204423974343218690 218361684515948294 255513154813922778)) (.seq (.w4 295341392485879250 293265969758412942 293368430495728681 293232344499684686) (.w4 218357973660407254 260720219619393618 66081913824287934 200205182732536538))) (.seq (.seq (.w4 296322917056713886 94648394142389822 104640291941189646 107596169998568286) (.w4 59886711244000398 60731239383238306 123927241944925882 268317861999217662)) (.seq (.w4 267898235293730134 128145716010883738 268358389383372050 123219469954130109) (.seq (.w4 293511551798542502 293546882204371538 293368430495728681 293232344499684686) (.w4 204427204253257134 139263908971748018 131807501883344454 73819052585065750))))) (.seq (.seq (.seq (.w4 38218111750835542 98728814941900226 108019473427401366 64531331791129586) (.w4 59885654647835826 263672768917079734 239607414374074042 185711106806587622)) (.seq (.w4 200064449474663586 138564232880524858 312516739154775910 217202667242332474) (.w4 241439471385903658 205127077778360830 265082003614274914 72553368650713790))) (.seq (.seq (.w4 106751229700283994 137014316621170462 287605593816113642 245236282534855066) (.w4 58055405800194066 201043504439690854 291404372247519930 191477783339537582)) (.seq (.w4 122236416583339346 97320112970731082 200064449333502038 117449787013795294) (.seq (.w4 142782522041110478 305511806404730558 186125334829277165 19640724657473126) (.w4 224895438 0 0 0))))))))
def a10 : List (Nat × Nat) := [(729,7741258928784304482643161518643221980967181578708131508183401194456948859385116983434),(1398,545998988158062773329233582478483327836496808299195900105401586245638),(1456,285602044535206046408761428374353121867857958062617636434641750270786585742455412319117051426045697278086),(401,163145785392465804408315736841408311211384098286444561),(1446,14463148157286311075974),(1405,70457643520483019417816024579906256936),(1835,18226464140142950596782),(2018,1257824460501553204928276078749),(1551,34863530827049778311045279710043160028862583807529195116196486645553361814395989078481083928551358476),(2085,63412598452519613472776154752253682413161153960318928987941050789087762640450816053485582),(2220,4564052253779448418990947052355648),(2170,12907155752165073862606204646365337122310463854558116441350175),(1715,57448535931523780089744658846254388367655962829805686694386638184399065309190)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200345920194682813 48766856154513538 241296457569966799 229056449462345318) (.w4 60168615669469134 193447605688538930 241333299862116898 312790281247196777)) (.seq (.w4 145035662017896430 211039615667608266 299281930731723774 128708524346645026) (.w4 97323785113638454 117731257921507290 193448022213201878 76780633492660914))) (.seq (.seq (.w4 63546233856663126 120964646610600206 236940338672370046 245236282534855066) (.w4 39056347383398418 189645524401979546 248763056420093954 186131013010529006)) (.seq (.w4 310685188988932126 200062430767289730 124904660688377402 142641037320981198) (.w4 43137086138027274 276905365628854586 120128983466315722 212028260237681130)))) (.seq (.seq (.seq (.w4 71019463902762 132365224883723802 73537573214560806 273667819353476918) (.w4 229056449423941222 142358939566149010 120123786421145558 60168615721635238)) (.seq (.w4 193447605688538930 57745911710816802 287606603055957470 273809209732437166) (.w4 248759951086000846 142782530723717610 142364419929214218 134061939017982266))) (.seq (.seq (.w4 193448017995173450 237467778765759154 101120385836846522 142500312600484022) (.w4 305615130487226374 218636399189886178 137008716067969202 123923170405191058)) (.seq (.w4 118432647433098410 97465068006607550 117767996931639042 124626308143711549) (.seq (.w4 142500312806006550 123923170405191058 120829037318571358 132364598011397439) (.w4 45952407225697822 189648118622784318 99299624665418638 186129140258246094)))))) (.seq (.seq (.seq (.seq (.w4 239787399350916270 279863369733705485 101127717479585114 193588008196181278) (.w4 48347109155212690 118433789821785262 126454559670864574 51159603922141790)) (.seq (.w4 142785584312682026 124910634936505910 13408839759892194 19078101135327490) (.w4 119979479976968858 48347108973024826 213119059479171102 45959678429299178))) (.seq (.seq (.w4 209775013994889434 47221222231444742 48347108973024826 186271746104434350) (.w4 47359395347367114 200065742073300366 200344245065548750 193447661451415006)) (.seq (.w4 45957221707973955 142641050361335246 123923170466795234 243835477881622194) (.w4 78890043158237102 49899271594382694 122231954019387626 118433029595005058)))) (.seq (.seq (.seq (.w4 44825235844827838 200065742073300366 200344245065548750 137011984455503326) (.w4 634539652388218 56928591119196142 184582844808501442 236475387974456490)) (.seq (.w4 218920880562438398 256638072223107266 118434288012693462 73257902328975158) (.w4 117730574860093482 126452635493531970 34270895071238894 122234170229202286))) (.seq (.seq (.w4 4580078148849378 200344244977602014 102388956057636810 192325084899936958) (.w4 46802187880827878 193729333895307562 200344245047987938 126454559670865878)) (.seq (.w4 233701850502239610 24418570564477382 44122557661904914 4580078139155026) (.seq (.w4 186269688688217538 13267664191295518 18507441630158826 352266781786554) (.w4 50737400002969618 103373087724995982 4580082443816274 71672115394315614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 18545821321202174 50740002827868997 119557061277582274 101268532277354466) (.w4 128708524237589838 200344245105923638 193447536831302354 50596343660514666)) (.seq (.w4 42860705127798882 186271746118981174 50033931642378339 35960058436065810) (.w4 44550117457200410 103408345076928542 39765588218021269 103379856640115994))) (.seq (.seq (.w4 145176399377798710 56226298510284350 139541586971525142 280140236209330414) (.w4 195000541314228826 130541341235023274 225252375368763086 128708524237588714)) (.seq (.w4 97465063822004254 132367295145379586 201050667263956346 353379209910074) (.w4 200207248537355494 200344245137118382 294641098292626839 50032179294569606)))) (.seq (.seq (.seq (.w4 124483843943897694 103378387607030986 132365873519723762 124910626336212386) (.w4 200344245105919326 72552608524475362 108023905833651102 142499818779774402)) (.seq (.w4 117730596371500286 99439202661502202 107602943308793510 60448802185611542) (.w4 276904936305923886 310687542699429834 239890139199735203 50736644349300494))) (.seq (.seq (.w4 124908861160099090 96760216615061722 101967877383981334 63123737901207506) (.w4 99439202661502474 208785908876773030 299282197024545314 50780586079231678)) (.seq (.w4 49618930443027853 119980016827826538 57491608711171522 184582844740344298) (.seq (.w4 23295728682574007 39899092996915898 50322643609526254 200205182703698114) (.w4 186133761563230338 200344245220738330 293791261695313039 119980016652453270)))))) (.seq (.seq (.seq (.seq (.w4 200344245105925806 11331122344658327 41729762869183618 209247093833662722) (.w4 11613159935908033 39759545199034370 124483844095942638 276344163795274954)) (.seq (.w4 145176399504675962 50350238882141758 4575503918630029 145180162002322782) (.w4 70713462199870 42854954172356802 186130961371303250 51019600959013227))) (.seq (.seq (.w4 182608890617992966 181486929195899154 180219862303183870 178812521777796130) (.w4 49474795748135990 176837790329541566 176135258219942986 175572922559301050)) (.seq (.w4 16959616853804490 492587814554566 39622918159406578 141235363302278254) (.seq (.w4 8942120030248942 174734583418650882 181769748334313834 276338198158579254) (.w4 251151960166044574 258329181127509746 123925730137148414 298719500306416990))))) (.seq (.seq (.seq (.w4 120123486016177434 170790179992576314 167553118973137634 164738274713604738) (.w4 162204931201897998 159530828725817838 157278960190427558 154604870599905634)) (.seq (.w4 152071509907542294 149538166395572430 59885873807036562 148835527004592490) (.w4 147004805703078010 146301096820541186 287321425916006450 163892896289328714))) (.seq (.seq (.w4 145176399491699306 120969779101374014 147463606880636686 13027183470649069) (.w4 276341719885218158 13059516066108586 11613159935908033 39759545199034370)) (.seq (.w4 124482705929609198 50318151178849482 73257846394397274 142638992895707178) (.seq (.w4 126456982134660106 277186054689983314 110275705788108250 108019576490757066) (.w4 228917189235377830 134061939017979694 299278408760364618 98930142))))))))
def a11 : List (Nat × Nat) := [(1715,190081260568449843032662299057272546443293796067459103),(1714,164562207741759704310629750704968869656419837379225978342956474415),(1967,2865952046372929463262041056545265611279171631),(1703,130214956089412671638559780464583965911184562115043357),(284,116843579596904944801996890030924132579536160025807885681337540613),(836,111281661420763309315144975623322081017997356029331322579353114970274197266448),(131,1020129090191093645395862061195),(1560,174245343363429135118228235317527535935493),(734,89688736951784700669138295088867466396608824324225645488621477917),(527,32812699533818093127850731819444586994941856431105128548034771574141853007094224061717472820521590800),(2093,1739628283618412745314044090550540640599621637),(1486,2430993583608458741087131976882961703038590981),(90,212356968458529667812880196242134246998021),(754,261788965768417640800707245419213852623721396685819223291447371523536805654863943725517701125)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 191481803370990537 186130961371307694 193448017995436062 222580685513532082) (.w4 191196231170723078 34270894875025634 200205182606315482 48347139037795902)) (.seq (.w4 121812095121399223 72553239773121306 104464083396791718 232716757834730670) (.w4 277221325032854906 72416475135674357 67028620163878290 207379079469663918))) (.seq (.seq (.w4 76353130675242702 55100571443071054 122234165867119786 96056408966108482) (.w4 42047774983785170 66923710204545085 71005113449810130 30577486128680066)) (.seq (.w4 32018373503681474 100136988691595518 42014179764799142 205690770640277066) (.w4 191482834230122866 264097756107315746 137009244193620854 200199740799129670)))) (.seq (.seq (.seq (.w4 237498649895571170 124908088018535706 57780905959165906 16959616855638026) (.w4 50463522996821434 122942972881207310 145176399519091658 142223682376242750)) (.seq (.w4 116707862811055482 74242540631821226 140389954719517826 75934680349737214) (.w4 73537573317709490 101968663302442326 57780905966374138 70886310609226))) (.seq (.seq (.w4 39759545199165450 205834862522074222 229199171207897070 195839966794156714) (.w4 184582896245738442 191481786210915450 193734634080641338 193448017995437622)) (.seq (.w4 296290839244513970 292805059918889518 48343467023074010 78041124544807886) (.seq (.w4 60455291866777614 60313695519049574 196968302117331486 63831875037894118) (.w4 99291597380061906 119983061882314838 124910630692654818 235391143753223618)))))) (.seq (.seq (.seq (.seq (.w4 34272651578117706 193448017941824714 37929888166939982 296323535532654610) (.w4 38500638784299470 48343467023074010 197386514903172298 81278113780402718)) (.seq (.w4 225252383836020498 283095298432900082 118151069459748482 123923088787705166) (.w4 100701600885054462 142787117733710546 142219323055738278 19642170823644538))) (.seq (.seq (.w4 43137086009712574 66641152926450875 283094757167006414 200343476268507366) (.w4 134056815175470602 57740585951104970 296183257625067530 99295978302414830)) (.seq (.w4 48349437027356386 142219589267555278 118859682029999482 279997286896304170) (.w4 71109672632326 19633985786287862 200203168425383170 142779227806040194)))) (.seq (.seq (.seq (.w4 63969368818028042 304489247604672358 145039025067458810 292808203737959762) (.w4 193448017933701082 16960630680101327 39900291277455370 186273369698017494)) (.seq (.w4 117309045482132650 118153160983515094 34278514211752658 124910626336215002) (.w4 142222415550678366 118188057680481866 55383923372920009 187960647539033646))) (.seq (.seq (.w4 50181845983232006 49619007922046350 38497477691509478 134056316973417178) (.w4 4580082443947594 142216707419737566 116886837123419610 197386709263884851)) (.seq (.w4 68752743671334898 66786812381830930 193447605603600150 97464346469666242) (.seq (.w4 16262054126455047 91694654944904986 24421469682079914 300127003917749378) (.w4 200064243254500734 124767535267518010 118859682121354554 237494565412995114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71109672632326 19633985786287862 134058481526310170 119135759400506746) (.w4 115197072471660011 78077929267200962 120964650987491085 132363876306327018)) (.seq (.w4 60307858516281606 296330094102781806 200343905741901850 142222926533296258) (.w4 142641015846147518 239894472863583482 107883168523684562 193588145520184770))) (.seq (.seq (.w4 81701722020318034 99580906517235510 208926637659327278 310685188997060462) (.w4 312513496505977802 80292607626746627 237498692876568346 21745292765108294)) (.seq (.w4 287598459798093838 239894472925977234 142646844095007442 117026788632760274) (.w4 122236416642845982 124910630692654818 122938536377648478 99574266300402478)))) (.seq (.seq (.seq (.w4 258327269904550810 211042239723801594 106193618477059658 276904790348862850) (.w4 242983519642559102 237640989486547138 16959616992223910 492617724134358)) (.seq (.w4 13447553354498050 119987751894843642 57780905002767618 39758355493093858) (.w4 186134105391039598 307585820393544442 126454877475901054 142779227801198722))) (.seq (.seq (.w4 200345924451110626 142216707420651650 309139330538638678 118185781283067450) (.w4 201184241798022529 189222955626862754 123919498269756702 118190420008306014)) (.seq (.w4 232015273815907341 13440849084612802 50032608777273822 294070984066269190) (.seq (.w4 200062001429029202 8797568347739706 34522950533062886 119984397780715106) (.w4 12034105426220167 194578126793803286 165441987926233726 163190132307464782)))))) (.seq (.seq (.seq (.seq (.w4 168538075231752710 170367619632533982 172056435134239162 173745250636730778) (.w4 175293324355244410 176559923097047378 178107992520593710 179656061944271106)) (.seq (.w4 181344881741074662 182048530529325250 172478346984362146 187679670741570386) (.w4 184864431353566426 36245295770309322 232011524180089594 25548035413444378))) (.seq (.seq (.w4 148974237161816782 252557917674868862 79729859577712718 146016988912881730) (.w4 78040777742159974 145601571165765882 198519270601987714 235388996336291866)) (.seq (.w4 165862860386276734 4580082443948594 128713201401532690 200064316303805862) (.seq (.w4 142641784557605910 193447717282712890 91698262693941811 80295047318932610) (.w4 6829906394550166 11619344898267330 492591946728858 39900291313764122))))) (.seq (.seq (.seq (.w4 298724095842651958 184442111512615570 130538060018947190 142641080206428194) (.w4 117026788824649682 103656319371382234 258327269908089714 64953273701698794)) (.seq (.w4 122937269322057390 48346568037701486 299282081028967874 122236420948433442) (.w4 142221337398939362 101374627700872570 70582037721220454 250305340364492466))) (.seq (.seq (.w4 18789801299214346 120967112048055566 106471227930644438 123641141434455470) (.w4 277472722364864218 134058365614102934 186131790314673718 200346255112475822)) (.seq (.w4 109567328060379082 128711616628197046 118330946899872462 142641136071418177) (.seq (.w4 106752634161532726 277472722364864218 134058365605190038 145176399519092298) (.w4 193448022236272190 103689974680685427 135600924626065645 280173921618690058))))))))
def a12 : List (Nat × Nat) := [(391,3359514598357713948156894857564665716546093148536413454428),(1969,43118803358082760041256099135793783349288060993676),(527,1173644234454886214269400473739),(2080,23203635706241330081721108271022647804479391653905),(302,23203278831706031884233867148752473074145094262795),(2163,741159388388567052428479646206791342825599854439186093063522269188657977126789124),(577,97710950720054954725453618595651530210903651667199449504523283845083054997551),(554,46588208369812741258508259343343471317348698677279),(1726,4804127741609657408957872678446763496587934070544771266626442032947707908),(1313,155185376491520112015207448575376223223812),(1967,349847661910757991120854621151513039863855),(754,20771499893780801188819689215430508549),(840,1569450553989633368394969332905167227978224310946495987759),(732,1671622016603585622816302795275487628657429812146247004666187011465230),(736,296752146436542294037564580457577743360005),(1990,1762682594205000662153147900061523885544054923692980915838482913566725)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 311101431450378009 132369747550478318 195134011748847574 198373245879913278) (.w4 103096453189016250 200205182606316930 186271746129723522 142221346065551390)) (.seq (.w4 60450094978107610 97323901164525358 142605407393484750 309417645435590950) (.w4 200203168322229766 200346255112475822 128710804741229610 193447717293722318))) (.seq (.seq (.w4 106475570273360571 209174256475900730 312058746301908462 12737878726743358) (.w4 278597342390321346 24559844953227594 492591946727906 39900291313765802)) (.seq (.w4 280146734719900638 240732957839527894 73537573317709490 118293524813254154) (.w4 122236416496700110 4580078148849378 276344520421876026 200346255112475818)))) (.seq (.seq (.seq (.w4 208785908761038794 193447605781338658 9509093137031858 90285286088082370) (.w4 141230634418507026 352275379456882 42858424273405986 134060629090571534)) (.seq (.w4 186266205611169146 101264280222896158 38493156062103306 48343466954261210) (.w4 24286739801935818 91971955195707870 115757617130053830 53410441724104622))) (.seq (.seq (.w4 119983061881914650 200205182661627618 200344245105918082 35960363251860830) (.w4 19076240157937114 192601440301324474 119841701713218078 90287407790786314)) (.seq (.w4 228493173030062070 19070700729732430 112803878035724474 119137258254441838) (.seq (.w4 244962362396706122 200062430833741138 211747215603996218 186133761737428554) (.w4 48347109155344414 142222578583669566 38499336400901498 112804762739609098)))))) (.seq (.seq (.seq (.seq (.w4 142216707308591802 85922814919284090 121950075320207642 32448531738329754) (.w4 274512781254397566 309412641868022178 48348955808964906 43839729893441794)) (.seq (.w4 352460059509430 134058567426049254 61434225538340014 82967277100014274) (.w4 113788941672317390 121809277593259926 115764222885169710 141233013869317562))) (.seq (.seq (.w4 296891600937227606 123923088803567966 126454559829460318 44121213359562398) (.w4 186270156981081358 193448030880337950 91698287388757466 141234353924410490)) (.seq (.w4 142505990734027510 192324652144987918 122233981317223782 48348964651991170) (.w4 126454559670869434 352588910894750 44402696910472422 189645103441183238)))) (.seq (.seq (.seq (.w4 145176403752588858 193448030787933758 137013814186249379 113789950883202918) (.w4 142640530478931310 251149778260921478 118719254880393090 267757111199338526)) (.seq (.w4 275778967519169234 141203302434803658 33851723301588090 13449718137556362) (.w4 85506440276157018 98587042293941934 44127191931620090 9083810925844182))) (.seq (.seq (.w4 267759125529035970 134058369861225810 211747215603996218 142221346004210862) (.w4 59886122831514082 258331006541044074 116463881634647490 96759520867978382)) (.seq (.w4 72552990695689054 211042235429095286 310686456111763018 198414211363971386) (.seq (.w4 142779227815478865 23292550659219103 4580082443819046 85920788572179591) (.w4 22733388807864826 236794962463884234 121809286273896318 215821159596754182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 18648466721407838 279856510627020806 130535276765447306 53411150302353938) (.w4 117736025120120602 276342149455876054 200344245105923202 9078665402975582)) (.seq (.w4 97464346556042930 112382416098264834 296894740511001994 124765258934718178) (.w4 112381635484098807 217377822204333526 633320852095494 280708524787303086))) (.seq (.seq (.w4 4580078148852518 33853479970608302 142498100808194271 225257305923587854) (.w4 214276088227765130 134056188114046774 200344244936840570 101121811766906170)) (.seq (.w4 137013814186246651 17806983824869222 117729995040038254 47643275588863746) (.w4 98587708013610670 244959588081797878 200062070056488274 235387377219083234)))) (.seq (.seq (.seq (.w4 200344245105925806 117767996937146314 295205942090731481 48343467022946018) (.w4 29485004195799287 139548665045910202 122793666903605262 238620413667252626)) (.seq (.w4 291124782760135570 119983066278462414 200345924451110626 251010990708424834) (.w4 280701329891495550 291116888511415234 119987769184029662 251146187742973666))) (.seq (.seq (.w4 9078875861488814 97468370974873314 101124225481246026 193590318785173378) (.w4 57498386399205922 141237287288635714 192742397835677062 25266560510004190)) (.seq (.w4 73538423876160878 47643992848402178 42855662576803610 145179152593259922) (.seq (.w4 193447717293594174 65656444617592150 119701543917394194 225961276835303222) (.w4 44262294432323654 355599850865258 63123944236318734 205266844426504914)))))) (.seq (.seq (.seq (.seq (.w4 287183621872490182 117730574808194386 258331006541043206 113086126089113026) (.w4 96759520867978238 92256913375300446 79729838067746546 59889430021739690)) (.seq (.w4 208791049874638518 310685189155919726 200062267569542526 193448017995437626) (.w4 274335365859320498 232710482865495814 103937742742949850 200343742601827710))) (.seq (.seq (.w4 67908911459270786 18932376977999878 279475371057418038 2466584884484245) (.w4 279436518777751818 108720287550868846 123643842914886238 24418467669808858)) (.seq (.w4 253681811795804766 351850376665410 145039024859578370 238347859603824806) (.seq (.w4 235392582771611446 200062267569542526 276905348590147130 97322788642557350) (.w4 238383658056880078 108721928207404077 223283742682580982 106472091310559190))))) (.seq (.seq (.seq (.w4 97329428683361242 145176356554870734 119843874899564094 106757727025727242) (.w4 120964637994323766 120121681959527050 128708163345914058 96057680252570414)) (.seq (.w4 191480347453363926 21749854192604606 186134105152749582 142221337465655326) (.w4 273354201911989626 25124959661263834 122230962045390190 142358939445562954))) (.seq (.seq (.w4 60168223795549562 122236412281293494 32585080505862862 137011718141843998) (.w4 60168223981540730 279162255144716982 132366960137930498 39899093001377994)) (.seq (.w4 186131605636325358 96060330328528002 193732336232239134 200345920089689490) (.seq (.w4 122940172657819778 193448022194457390 36248439631812811 186129754589699690) (.w4 212315308236782 19070696345633458 200345920089689826 3353428165990))))))))
def a13 : List (Nat × Nat) := [(736,5352527338832820901532316122473996171059708016),(1990,36224627250554479141897861599011774469),(732,26310218696316309878897429379037677892621740146702),(2097,1271296302225149195681713503546953031340900357),(647,626188015508304082152928572559313140326539),(1959,34896184058173318105504851151228807718981717057567),(801,226009356612461260115914728442945535655581130743300120),(324,1257824460575380713619425026221),(1591,104023202402994315562402879303862969822245966659706904),(655,306290355870381555996153880569068963495983),(1693,2509114259410039395952709713564933566507778095),(579,2854823456830421509367075037880610581214445680),(2199,3345439851363843000426979313679869244814368780),(1586,12856938938283167897743921956591465668418008386530473765363743),(780,446547222914641506801069037361456568041897632369750863770815767627480894667890702)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105873129091173425 96481580639521706 137011202706316834 196966472229522482) (.w4 4577698769865550 100701424752332746 208926637663914702 78642027271554)) (.seq (.w4 120544710556847570 141232554296674270 194578788309862070 205830417245998522) (.w4 227503255882766038 296329771980234346 200343742546251802 97323046361301122))) (.seq (.seq (.w4 142216716070490062 126456814461321758 57492467733599610 186132705224097946) (.w4 200062520871160074 126456385073643650 57492467733599610 25410188579635354)) (.seq (.w4 135606194461807786 106757126810963994 120121677769541898 126455985606036370) (.w4 142221337398941054 142358939535084966 104500623869285754 223286401210715174)))) (.seq (.seq (.seq (.w4 310687139050232438 109890331188726334 279578046476652497 137015626494844494) (.w4 283100821681147862 204846521965157418 307730341631298442 119982061155846178)) (.seq (.w4 142358939535085282 128708773384625150 60168465345615226 276908282074175282) (.w4 193727968361521466 57492467760079538 186132705224097946 4580073690963406))) (.seq (.seq (.w4 69883461478220198 101830614520761234 120964646719000334 39899092986567098) (.w4 145035606183190510 307726699539012650 193588274274704686 200062267569540498)) (.seq (.w4 100701424704624190 104500623925775054 208926637663915002 299286719557736650) (.seq (.w4 132369519906595454 256398056566361138 8800446001914145 122234934876380778) (.w4 4580082377363170 241335511717449674 120965007437529677 193446849844940206)))))) (.seq (.seq (.seq (.seq (.w4 223007477598953227 278590066795938150 279578686440935038 11620289798281522) (.w4 21744691457885274 492591946727906 287598275114370146 184442111511303338)) (.seq (.w4 137008527106708598 128708524171139618 4580082443949622 97323046361306558) (.w4 104501925213573070 238345750689941166 92262905035955902 193447030089651586))) (.seq (.seq (.w4 109888617427313330 63972930211223893 252139033782455346 142358939663276234) (.w4 142224713342591290 100706123446554186 254915121507797566 18511337094579150)) (.seq (.w4 95212082773691214 96477384456604570 100697812618516890 137009871297514154) (.w4 493244822919238 200064020059194478 134058571679602234 122942255702280226)))) (.seq (.seq (.seq (.w4 296190459380471162 134056217997152218 141231102741616843 104499421269787150) (.w4 106894475563174794 48346400303422070 57774665353467054 218639869347692554)) (.seq (.w4 39899093001372906 200205182654816238 73257953831882782 193447429644291594) (.w4 68330277753756279 97181282349948690 193591452626519726 119843874886978962))) (.seq (.seq (.w4 67351428937190091 60167129613666314 223283197206399906 238341902304219094) (.w4 193588072463271970 96054811217563210 126454559670867118 39758351251610962)) (.seq (.w4 21745292921737014 186134105152749582 145176828943996470 238380024459236926) (.seq (.w4 34272329568817069 223284382652894366 103938133496108514 60168237749176006) (.w4 122236412283914934 43144455179569966 191196187999539162 48343466858322726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 34271960106830539 61012761474960074 103937824261342894 90145623452096714) (.w4 4580078148851066 96054811217568058 200344245106054314 292526586850478595)) (.seq (.w4 192183854328514754 66642372644114046 67064602271358738 230601318926322374) (.w4 97463642095029650 57773093422434050 122942972881076234 120969774797229878))) (.seq (.seq (.w4 275777374159013783 222998939109490942 192036751944387354 67351428782558846) (.w4 104780896235621154 142644258510539674 90146052879616990 276339533800734850)) (.seq (.w4 184582844782021290 126454559670867118 24559896456404306 39758351251603786) (.w4 21745292921737014 186134105152749582 145176828943996470 238342976071341630)))) (.seq (.seq (.seq (.w4 141197637372944698 84235108446444326 142745083975507158 104219870465827490) (.w4 68331759527988642 493330760272794 353606818137198 39476867638821994)) (.seq (.w4 287598266487604682 97146137732125866 142644258621423974 60168224860346314) (.w4 100697812618512278 184444649754395998 126455607725593726 57773093327543634))) (.seq (.seq (.w4 218639869347692554 39899093001372906 122940301547741166 134058571679602234) (.w4 6829412645146290 121107119214594763 30196117692812662 239183595651402138)) (.seq (.w4 7711285395131810 292526337846083881 104222189861277654 61012220307112154) (.seq (.w4 97041094621465498 122237546030368430 57773093398449738 30329180033187850) (.w4 122942972880814082 135604854381809330 61013262884246906 74242463322410206)))))) (.seq (.seq (.seq (.seq (.w4 312091215397850586 12737015438315438 106894475563178178 6828733883943322) (.w4 73539321507286338 238342976030444886 11612606077013814 16959530942137578)) (.seq (.w4 39476880516382722 97462637016056938 206116333277880302 184582896245739018) (.w4 267761131315598458 191481786210912938 134058369970280994 4580082443949622))) (.seq (.seq (.w4 122940172783264058 142357444878601006 264138618425905098 1062581367677289) (.w4 5137071024964898 5419044035829250 142778184115879970 134056217997156422)) (.seq (.w4 25263854485313086 126452708581639238 221873043383032643 189784552709103686) (.seq (.w4 293648935038550018 2470398713466198 128708524175066182 123919498269890106) (.w4 18929963262870878 32588118178308251 8800403299831174 63830410359546150))))) (.seq (.seq (.seq (.w4 296326962887069074 60450241034393150 128708859253556914 2752572828259706) (.w4 228490978167688882 122239470196824906 252134992201064126 104500078452218402)) (.seq (.w4 296327126219162318 193447768833201726 299281930582302574 264100272833759030) (.w4 312513505001415294 34271960106836123 54685733423974571 301813208113155538))) (.seq (.seq (.w4 633342536524014 189222964024246278 24277970531194810 2465287627415042) (.w4 122374220507585346 296330093931602074 200205182601334498 122943329330599486)) (.seq (.w4 258327209799124318 264100272833760250 310681787443513918 312513496453153486) (.seq (.w4 352502198144974 46232846929822286 184723633783513070 137008716134028410) (.w4 312513496458008118 127634854 0 0))))))))
def a14 : List (Nat × Nat) := [(2186,116745665499780848016439378438273859399287474097365004),(1011,306288361744389574701258509951157760688175),(1586,157156985374448789030049470828553092611366764894605067258050240543),(485,304622784994758872964896465158664078360283047697301724903395791548984189762781571682756074580803965796357),(54,58690790270601244890087334722270776759436205155239928700692561087722510945685294979121160),(1876,306288361744389574702180856162042493009967),(554,5687024903023395216351104591712731907861372959),(973,20554808986989636734790619370600838434933849980975)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137047473773021757 308429832840351409 187817122603142534 106893590803977442) (.w4 58621517022957522 264658631421658070 290697639442325634 123218778647369186)) (.seq (.w4 122934335778655114 296324257168821038 142216406781466174 45955142110909818) (.w4 218780783134442886 4856600842805642 5419761295360018 221873365504295614))) (.seq (.seq (.w4 189222152275430862 69885592690695030 200203168238864554 38493178501857410) (.w4 69915013227548170 4999442974968501 292806129087221718 196970986341203970)) (.seq (.w4 120121578877291342 4577698730943038 296324257147194790 126453808085669438) (.w4 71679979619684298 141234109065136094 134061887506547110 126456973396743742)))) (.seq (.seq (.seq (.w4 124483711022439807 142786104111599574 634708154851722 23433532716023814) (.w4 78047044062086150 200348857772474498 60448965527408354 128708859253556914)) (.seq (.w4 265681533824992326 121812335602112745 113651842066486490 11330422359921842) (.w4 79304670119550 101829588197511130 123923110155062702 134058571820369246))) (.seq (.seq (.w4 284895938695464006 115901674725901594 37937972392041682 24699435649402126) (.w4 19633985601471154 78047044155679310 308432147999432034 4577698668414022)) (.seq (.w4 48346400557048122 107883168345164698 193727968266749614 137017426186800578) (.seq (.w4 239609665067884774 114351032558096330 202734192425634494 193447605737951258) (.w4 58626455275283122 101827612374536154 103797069571099394 100701424830061554)))))) (.seq (.seq (.seq (.seq (.w4 142222415550681038 119987348246956306 208926637622501690 72556087355581054) (.w4 145036168706721462 119140187445206354 312511774103243474 309270641411393811)) (.seq (.w4 309311924810228050 142638421635698605 11336216396500190 188101384953732306) (.w4 221878291871891458 78048375659895546 48347078908253754 130537948420313114))) (.seq (.seq (.w4 200348857850724602 307556035817705418 101827930101324538 132367591668387246) (.w4 81701777813080106 134056188124794170 299278408760628794 142216707418824382)) (.seq (.w4 107883168345167226 92261483317626542 142359751481169282 19360927952380542) (.w4 13724608802918318 24418467736784094 351850296312210 119987868114559526)))) (.seq (.seq (.seq (.w4 200205182601334498 122938536147097150 78042976717966974 45389594747773527) (.w4 45955099989836686 115901674692480466 187818535696277202 36247318684697802)) (.seq (.w4 78048375659889198 48347078908253754 130537948420313114 200348857850724602) (.w4 307555640680714186 101827930101324538 132367591656328622 81701777813080106))) (.seq (.seq (.w4 122239921081355786 4580082443947746 48347079161880890 258327209846837194) (.w4 264100272833760250 123928895652170302 277855078704943054 308467495422723142)) (.seq (.w4 223286994059726805 233838508999382494 128708163558772050 48346400485611062) (.seq (.w4 60168465345613770 97466622997894962 233876424824784666 191193963253007945) (.w4 43142545101491550 48343466969465806 39899093003999890 287598270782703210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142817118148826282 68330432268010133 99574953657437258 493330789370778) (.w4 6830052526326894 287598262192512750 130539644823737514 48343466969467726)) (.seq (.w4 278590066616507026 186134105152356354 130539644823737910 223286564496248795) (.w4 82542771093181918 60870808458955454 202740141090997938 25550818552256878))) (.seq (.seq (.w4 6830052548087150 73539321507286338 97462662966480214 8234068921486858) (.w4 39476876221154922 186131013006984298 137012036041905278 99574962125085870)) (.seq (.w4 208926637641239202 123920834064096254 92257175364636622 200064449292345022) (.w4 235392582654692938 193731060628791934 287706951999622546 6685848999236834)))) (.seq (.seq (.seq (.w4 29632446106632974 139823680423526846 130823211620569078 135882498140081850) (.w4 84093280161274423 140669789015050862 121950075247463642 238057867538927542)) (.seq (.w4 274226998220757938 123223760742193718 103937106983716766 108721571711487806) (.w4 106755335776572826 205694120713063166 230463626772158178 122236416475863858))) (.seq (.seq (.w4 199780487615945698 103657551912965674 128990291201691674 199326734074321442) (.w4 21463525883059162 218495120323051846 200768149617705886 141519664307935175)) (.seq (.w4 34132523930552706 214416469168292802 197669579917558422 233278647054964434) (.seq (.w4 106751844044709410 34839063288547086 274231044067099310 193732417770162214) (.w4 199920572412530066 94648394204911174 109567259331594254 104641485969624302)))))) (.seq (.seq (.seq (.seq (.w4 64672743651085594 235389820914566970 211321769210220570 119988190143385170) (.w4 120260666131456314 27514671010092314 29773857912455174 73398592472940722)) (.seq (.w4 143770819857418286 275219200336138118 137293566740728794 238061153100825298) (.w4 276341028480683538 79734236181894702 104641485969624106 145039463084918454))) (.seq (.seq (.w4 235387385745575194 205836506524783994 73818739196499670 60448578859244142) (.w4 208791049849342670 235387385745577846 238098553832809086 109707069230620193)) (.seq (.w4 104780896235620362 257342029235063706 108721838201702986 116743887885376738) (.seq (.w4 77479335349783702 72411291094025902 193168089088067606 205834853994403182) (.w4 211041844744230622 13125913084499322 33847647499001834 70165010340056646))))) (.seq (.seq (.seq (.w4 24277373618035110 1337175797334414 48774174867521542 200062001344218470) (.w4 127719410455483962 18933008264531542 235389889696435766 225393227569796474)) (.seq (.w4 108727799400828378 59885693330459478 205690057649227454 211041844744230618) (.w4 282919429153559930 128563702336128006 241585306971341490 103938395395524322))) (.seq (.seq (.w4 127582422381305002 200202738658902442 127725165704708226 193729578867431794) (.w4 2466846769351962 193447584034786786 235387879729598498 268460651353183806)) (.seq (.w4 308324550483841054 5004815920332957 70198932095698278 231724993984922065) (.seq (.w4 211275899404978 200207325933667274 2463483784664638 312374944165363842) (.w4 77478712591457506 72189606 0 0))))))))
def a15 : List (Nat × Nat) := [(2191,282284484432240559429131550725),(1010,37388716033250680505524711655318487087),(1677,59685041751572530034722616064556641919344043641406157205753533037917626249110211751108612),(1521,29779701684425586138335811451786092019872625205255),(1691,168384903877584468790009309761537530478094871158972420),(1834,5363677709438021060921449939338074734822850588),(440,51352509945496401946613827124598001639490960166001716678245478360269617762190573790167064),(9,433576473318994570504393992995232328478376333945081616532144567835766355378036740),(2190,149672018942908389106494661423277229836924947869564932),(498,13154786029552940522379325793309495329993642852364),(2010,1066741125544604696265526682438473937871895294488931868683),(550,228752756031778811648960556104061969639783151470915291830572761226)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72270553605671065 89727521205585942 270253527647589746 128564728833311750) (.w4 258186094286538906 1346414376848190 119982615097967130 193168089024630162)) (.seq (.w4 195983947024371246 97323574708211738 145177159658442326 1378094163236414) (.w4 193168106439511593 19357793486143967 217756799451073894 1448708762572382))) (.seq (.seq (.w4 127824874266107946 128291006072160282 242705515993172578 11336439486290454) (.w4 1618483268616378 101125840475980446 127723700945489322 145311725363203406)) (.seq (.w4 193447493836674622 217228328331673787 19351815005864342 265087015863911362) (.w4 14848004834266542 104779573530001658 59885654662122326 109286007702358674)))) (.seq (.seq (.seq (.w4 271420585028291642 1340263947114802 145320589979094354 193729578867431794) (.w4 125049199126842650 238063575574189934 193450861366546378 11329695305147058)) (.seq (.w4 1622395978843034 195136476849053326 193447575541844794 122095690696985934) (.w4 93522373924817166 10769585601972646 16824711904035238 95070512086715298))) (.seq (.seq (.w4 60736564971768494 109708129961708178 127868295412124730 25122417150201398) (.w4 4579876100312430 97323574663127354 205834854006328918 145035962705581790)) (.seq (.w4 145177159658444162 310682345830553150 1381727666510370 914795826846137) (.seq (.w4 10767137385283630 200346396830143914 193972163986656738 57498386236411278) (.w4 201465867073290394 4580078150030946 58196749138826851 271554794133194190)))))) (.seq (.seq (.seq (.seq (.w4 70383777287630 289004868290418782 6835056149073366 129555779610678438) (.w4 91271051034431042 87893256685817226 120682987017670214 200205182700686674)) (.seq (.w4 193308921177899138 80576101286219310 102108988721401398 104782107461617318) (.w4 8802245665031870 145315272924141554 92819067799836222 75508048429518406))) (.seq (.seq (.w4 201047404286517634 5425464969986074 201613373410312194 203577496426711734) (.w4 95210807171811414 88878659596520586 271420585028291642 128004003466910002)) (.seq (.w4 4577698730943034 118012281848796530 205694129331178190 145035962705581790) (.w4 73679964358776194 127578801746024434 145317360160671782 235392930549798766)))) (.seq (.seq (.seq (.w4 312511933179172414 11336537473917242 265367657617752066 246505471130009778) (.w4 86627104772394558 75512961886259790 99856445601289882 114069630611425666)) (.seq (.w4 95210764405247042 110130432664471214 128004647889865766 120964637916732486) (.w4 127585115239686714 120121694795009574 200204985029427238 118012818818400386))) (.seq (.seq (.w4 205694129331178190 195983947080865498 238063575574189934 145035885472059338) (.w4 1381727666772514 128567412991920589 103943747201473902 216108368460979426)) (.seq (.w4 286198321905474722 67626358262139810 60730436057893342 109706708360169126) (.seq (.w4 259875111687752738 205828617632811058 229194601207371478 193306838074199638) (.w4 145177159721883074 145037246873927810 310685189155917138 312511323252528506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 50595974467784650 51024595901022826 139827082020193098 132649075232545810) (.w4 184723586329805226 5560833764530791 237785167294044958 137293111490449174)) (.seq (.w4 106755335776570386 205694120735870394 193591890837970638 143904208635499634) (.w4 128990291201690498 227333485667097122 9077583299150066 184303117827768486))) (.seq (.seq (.w4 11582873061889150 282249352897431006 251006218897526186 275220626140761990) (.w4 135883984284227998 120964637916729150 132645084959152702 73678315264216710)) (.seq (.w4 103657551999208790 79730001306389546 118011353959696054 126740557354571566) (.w4 193450861197332466 184723586487750034 130393856593140327 232713437823306698)))) (.seq (.seq (.seq (.w4 282289837413700986 70587489039617913 18789801225682954 106194752344886630) (.w4 186271685974365562 70584176525809210 27693783785866986 45250824211336409)) (.seq (.w4 21321731675592894 27663233685325158 193452291586851114 184723582192522350) (.w4 282288024943662254 31595568308749049 62278492650807322 184582836114099558))) (.seq (.seq (.w4 84477998561301634 136730646877899154 26810987713201026 184296576593494782) (.w4 135043304638190718 48626182010146602 43841113025352974 51017659528970242)) (.seq (.w4 306600816839820106 130116010735770642 186130948494794582 97323574714242222) (.seq (.w4 237354467853508439 119697665513160918 62276349335240706 201326323605898462) (.w4 272545776386116966 131663981370477514 80997033988005718 42857883123256202)))))) (.seq (.seq (.seq (.seq (.w4 123643834379212186 206116328982776570 230463626772160482 118011354052369202) (.w4 184723569316402554 251152488459998774 102389716144949262 59885873725377578)) (.seq (.w4 60448737731221866 119985892352923438 4579592802737734 184442158757386854) (.w4 272969397671862103 144471436317623658 184158815405542670 200205182654944426))) (.seq (.seq (.w4 244390659286539855 89725936426878182 144332803430220694 122233453101258082) (.w4 101266732636116082 22770192297690890 71568519733643885 107175400660867074)) (.seq (.w4 103942724742483386 235391165412608902 139967626385364350 132788910551278090) (.seq (.w4 48632431183631738 4580078134037222 244956856473518923 104644784480395094) (.w4 122378429652207286 287148275469058890 137438487696179846 193590318884523346))))) (.seq (.seq (.seq (.w4 223527010777633962 117171043738912354 232187355974929886 26254785094162821) (.w4 91553887392170446 265081913410521318 232149654677292966 106894526942348162)) (.seq (.w4 141655226261245370 18509163821077858 144186250541736242 63411595325804426) (.w4 282253085320219454 29628975960233562 193447339217846698 184723577897553298))) (.seq (.seq (.w4 238064718086739118 94652401501147082 102389716193183758 208785908763790014) (.w4 235390435094367294 125298566200500914 353997880099742 18789801225686534)) (.seq (.w4 106194752344886630 106755344365850102 127164788524518842 118011354052369202) (.seq (.w4 184020173932269078 200064024259662962 62564254074607162 235389820914568094) (.w4 183597652220091971 183738376845202518 124343145122436170 48070850))))))))
def a16 : List (Nat × Nat) := [(550,1434582714576672929047614849850235776661004203093900025994),(119,1020130602012541029474575646748),(11,85405697983980355556271838820414095371),(867,16898271533691347493002),(1691,2509130595289800593622558733082703455922282500),(1679,3769032851002262989191365246171381041046077445),(1689,11752113857776431561868923562303245952750271051671831616675845),(1939,192332156480215585930856444822528600105178208061874181),(210,34230541840719019956074837735725211653),(2005,29967276852159074393383352446436511257967886818354034622215481092400983105093517202038789),(161,10495524520212981448965709112498004604503066935201106314526620646184226252077940977184168470760765130712579292351219800178693),(1649,476191354697919977728387567587918786795359384013093662130944843318283863635230725),(1633,92570579877650896973316437242165115209585709477140533207707688977),(1936,52926815590697579407274648367488456930652349910263954758333586645807670624261),(366,147489136567679633564567015160165683398032170011894916113965079)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119565659718621277 200205182653371510 34137613409486267 51588903310655746) (.w4 181064317298873406 177968006653350914 175153170984145838 172338335315202910)) (.seq (.w4 168819795023958786 165582729709687462 163471611579273810 160516025505092110) (.w4 158264152674603458 155730800572699010 152634489926783286 150382612801327334))) (.seq (.seq (.w4 148271481754161310 154463866815189090 225398764971298874 147005389756374382) (.w4 108725231031618442 106755335776572826 277469191901746906 181766067769121174)) (.seq (.w4 153761343352935018 193730545232843506 145882071317026358 102389716257935402) (.w4 99433305470733354 272683391469815462 186131012910781554 201331116862018682)))) (.seq (.seq (.seq (.w4 211045357956432714 71955741213066 775875142287514 5840620807061678) (.w4 64677193317554902 211745922870871866 237776126274509346 310687542651722350)) (.seq (.w4 34277422154096954 117872055415934978 40569169191701774 210895759819871518) (.w4 19076730874822886 184159197569682378 184723586487751798 40743642651759790))) (.seq (.seq (.w4 57352113591881122 8133493508737854 119701556762313085 63402485743157774) (.w4 193447339327687486 115721647847440514 144330703224245370 234964958430299074)) (.seq (.w4 52002749179429122 42432612640169134 494331419099746 5559309031243782) (.seq (.w4 299569238214639770 229898421889865306 193451995202519882 184582844704298098) (.w4 251152488447022250 104641812320684674 108019305905326942 228911352421223662)))))) (.seq (.seq (.seq (.seq (.w4 208785908724205358 237776126381987714 310687542651722350 108692843939040594) (.w4 244960631682963162 193590318775208654 43137528658434439 299141343417274374)) (.seq (.w4 192462237002176282 90713151928207782 14848262559174282 120964010999349382) (.w4 193444453112678158 48767096856936583 117872055415801034 93526411251614594))) (.seq (.seq (.w4 123644242288250886 33849773352362294 256918469115450718 132788910576697870) (.w4 122236420839380346 11296600492545594 48772942128545794 144471436317623498)) (.seq (.w4 184158815405542670 232185328765310518 119843591560176217 265363190960790087) (.w4 90849310975003234 287182067110972218 4717121995217714 25122416972205850)))) (.seq (.seq (.seq (.w4 120970887188645590 67908108124364354 72553665005554730 60448578831452802) (.w4 211745991728503146 193731060628789794 238064718086608042 299287750418960330)) (.seq (.w4 244390654991441475 18795084090901170 77477879392443090 191762011328679478) (.w4 193447566957548870 64113513081505507 118014231683334622 193447571226562134))) (.seq (.seq (.w4 222859567309822875 128564153058138838 248616679524599522 127581623663528842) (.w4 200204761746181458 193168054840262786 235389297054783858 129129615645808002)) (.seq (.w4 193447493850437210 112382832658192998 60174053290613318 286048947308921954) (.seq (.w4 34129006403063366 241720357871354818 201326869039226974 186130957076071242) (.w4 191762084235646518 229194816045127026 235389297052423618 57492600859497858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48631869772071066 200204761746183770 121950813961098843 209354970442829410) (.w4 223004689963093574 70534110976438 184164446259452822 200205182653371514)) (.seq (.w4 125045711634370102 93522713377144967 129411206561336198 99856445778755718) (.w4 60728679442614926 248616718163184274 271556323221244974 25406434629586482))) (.seq (.seq (.w4 205971206253773514 97326263368881882 129130461857910042 235391766660977990) (.w4 4579880574326138 312511933179173478 225786434250678910 194436693548404042)) (.seq (.w4 205273287081266602 270998501472406058 53413907780275162 300267492304030530) (.w4 193447730166827906 200063972718351474 42861748734204898 140951444540525379)))) (.seq (.seq (.seq (.w4 73963453659814982 115723293026229218 144330703224245370 98869947517568738) (.w4 196264717682677466 119419515052169622 33848407491674426 9084790100001742)) (.seq (.w4 40462287842123870 493004301467974 5840607914426390 122371411486376110) (.w4 272679788004181186 119984853052629642 184301361146303866 186271746104431738))) (.seq (.seq (.w4 73678332271198338 235389911286482982 126318787191021891 225961276949335370) (.w4 123080867084304714 39766000535011338 280146747604403310 97323136559555162)) (.seq (.w4 193452819700452842 200064019962860926 211741791124917590 75367322958797346) (.seq (.w4 162064142170786390 199078200395371026 167412321351832150 169945415756747434) (.w4 171352756281872834 173041571783971234 174448912309227906 175996981733036378)))))) (.seq (.seq (.seq (.seq (.w4 177404313667965234 179093116285161742 180641198593872106 181626322358833350) (.w4 206255339872129190 194434400136532606 29767535875526774 147569520984134582)) (.seq (.w4 252557449572718166 147008774367940290 230747511091043270 270710498128633102) (.w4 131663934093986690 181766518633337054 176700609062048362 73961216071767426))) (.seq (.seq (.w4 211748319474681902 109567328067065710 59887166596515510 240560945595750762) (.w4 121812468817267086 237219889249586994 74124703893614 39759545432473610)) (.seq (.w4 135046169477193698 184582840365944434 139369935521125546 225815698931517498) (.w4 224550315654054810 352198263380566 193452227144647786 200064019963253882)))) (.seq (.seq (.seq (.w4 124490199452190478 40750626119945610 9077905164402690 225817626412813786) (.w4 11611180165172554 258613911655612426 251009066611706042 106757655135459018)) (.seq (.w4 250167021099749598 200061309763526158 79735451591317050 25122417077586562) (.w4 299563435600582234 109567431177342190 146866009460509598 61719601450127430))) (.seq (.seq (.w4 145597383608833402 67912068120515690 73678315192649382 65093062039377022) (.w4 235389911247029942 237776126416588114 186271973739139826 142222497091753082)) (.seq (.w4 151970436588970674 306741112000415929 287181105095056350 184160911528632090) (.seq (.w4 96449807641154730 101123147689563494 122236412357316614 250170073848579854) (.w4 151927998015933846 201325743767622558 170649889191826546 164598954))))))))
def a17 : List (Nat × Nat) := [(369,34896217563741779195628837844144291535043095289887),(1633,3040830353828213748400823687783738102989783513095077757024),(1649,192332156480215585930856444822528600100666361157754885),(1681,4421874813063629019729537007853573),(1766,37388716065442864330623331535975677980),(1430,2920949266805403899307462706184197),(1936,20554797836614046463069901297098581561471958253615),(2128,285602044668733757889814514102358504573758037031998482569586152012759136161340569550896469565103772262405),(558,53219566510811289753636669908625349430792970984561312151269064074806310188216062916665349),(1255,3436128331598965140859734497343044162834001475546812589578026893278241674282195372722093590770181492287347026056384535088143123508636400397782921756519436435461)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73961216071766941 149256614059116762 73400507968067242 146160355002225790) (.w4 228911352376006298 145880031120132142 299563435659956266 4580430210467630)) (.seq (.w4 108019473427402066 60448660459031594 272545329729443630 312511933179173478) (.w4 125718205969539710 119701088609704210 11617648385923310 251005321333773718))) (.seq (.seq (.w4 280146747604403306 97323136693243422 120968314503237098 113086126039179586) (.w4 104640309116603390 211042235429095154 193450861188945794 184582844704167294)) (.seq (.w4 200205182654944426 312514858051633282 73961216164045438 299599268654680102) (.w4 60450700573088037 286050149899901502 5422114922627074 184442098679488606)))) (.seq (.seq (.seq (.w4 201328917815430694 205687978997911010 6833049364174554 75508495299969994) (.w4 62137939798333082 254668387259320978 205833019975992018 127585527740307158)) (.seq (.w4 191618031144734246 73678315258451394 4582285687588918 235392582743692854) (.w4 312513505095656062 237818436057239498 272575583358097797 119140878993923205))) (.seq (.seq (.w4 232683395603827410 193590318896321874 245661436072003330 145593625453462214) (.w4 98729201638641474 132788910733596106 211741804031710590 193448060817316386)) (.seq (.w4 274510225572004487 144329534891562254 122236412183776058 200204761746445426) (.seq (.w4 274510225572006479 106187708452246798 200204761746445426 23019351829023691) (.w4 14144347581514190 43839738360692738 48630589736289518 184301361137257810)))))) (.seq (.seq (.seq (.seq (.w4 200205182654944386 112382416209674370 112810380602183610 633750364553430) (.w4 42855911717797898 245236208425733594 70388106331230 251252742493766254)) (.seq (.w4 20763102532144250 35959010277662450 136030025979204878 184723582192523810) (.w4 14707207306024110 137433398066218178 193447408057254162 23013047039853199))) (.seq (.seq (.w4 92824089575890286 272967267381354466 193591598677299010 97464346549228930) (.w4 143628712265320498 193444126690443538 35959701941296719 48774883692321486)) (.seq (.w4 144471432022656202 122234320529198358 200064024259662962 9644175250757178) (.w4 216108278426046470 80433727396187450 110268516017834202 72553128137394058)))) (.seq (.seq (.seq (.w4 108023905813333878 59887291051478254 251152488332335466 109572452167522926) (.w4 211745922870872990 235387789560193662 93775696682882426 7537592547609994)) (.seq (.w4 633750364553546 92852904456028170 37789212000191521 53417043022118926) (.w4 237356606818812926 226385013940225186 61295580794397182 80437339434721590))) (.seq (.seq (.w4 9644514673629182 184158733872333218 97464346549359786 79729713680025650) (.w4 200061636325084398 193448060762789434 211742895116452486 228911352381770814)) (.seq (.w4 104641447271009266 94648011833412786 235389889772193462 312511933179173478) (.seq (.w4 287429467035214462 13440844889785290 14144471921524982 44122557661904914) (.w4 8690817102581074 121812619160784029 20765190030691770 184723582149001758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 192324315957399558 35959568694450174 122793722907133286 101127721647807854) (.w4 287176153026990086 119987039128197410 186130948428469630 73819787018179758)) (.seq (.w4 143622746639504950 109572451909965178 59885873719613314 102389475668728170) (.w4 67204364851809182 211042235429096066 142222497141692962 273004676574552754))) (.seq (.seq (.w4 291396971823569721 34270894867421934 184158815405543434 113685089237407286) (.w4 144475340653793209 193445165971604094 93767042145389970 280286845072772490)) (.seq (.w4 352588908528190 184160619359306982 280315166001140910 37789212000191521) (.w4 35965594466058254 42855254807479790 144329762705317858 24981408969728310)))) (.seq (.seq (.seq (.w4 9644514476494618 122236416583336354 73819787018179754 143622746639504950) (.w4 93485382485087610 37368459814702470 252414169309977230 24981168450245902)) (.seq (.w4 96479742417505722 144329380520987526 280568946957032006 192177545224067362) (.w4 120965896380552538 200199216793067086 110276139464332854 109567418250365706))) (.seq (.seq (.w4 114352402692246206 79730675581388814 228911451159070374 299284730962450222) (.w4 193590318954650146 184442098568205698 238063146115601538 73826349708021050)) (.seq (.w4 128531795949197926 237357495782810234 69035640103176806 14707361857078990) (.seq (.w4 93699923580616834 184161383694931213 112387174820451502 37374309460806182) (.w4 191762049905135198 48624941993235826 190348587980525138 39055806236662586)))))) (.seq (.seq (.seq (.seq (.w4 39899080096678494 19071070253816726 184439336798455142 200061975560262786) (.w4 299282205329397306 93699730350738358 93522373929408173 239187156144557150)) (.seq (.w4 93661560976251178 103797069610163566 216104442923388470 112106143554673826) (.w4 76634678501247906 74523401397536578 95210738437523466 110130419782321838))) (.seq (.seq (.w4 205834862641482790 118010860226549462 195982800253032818 97462963496621386) (.w4 238063098919062842 310685189155917138 122236420839380346 288835776620602034)) (.seq (.w4 9922394713162262 199780526193181366 227222154837138023 237775997346455890) (.seq (.w4 200624538927302266 97323596137833062 34275481970609898 2470325621529191) (.w4 288301223802242538 236090854140481462 213297020430913302 58343460734175486))))) (.seq (.seq (.seq (.w4 195277656798987958 273947357238332858 237782362644093250 14992534917418998) (.w4 205691591067897234 145036976219297498 134339844876867006 196968134464700534)) (.seq (.w4 118011555914125310 97323046370347046 274199069289418558 4155417637881442) (.w4 58343108498726515 143763823261320682 252838615254765494 213297020430913302))) (.seq (.seq (.w4 72552247644330454 109425241940499526 59746837117472762 227510510136264370) (.w4 237784355514685058 196121420382539582 229197281367887270 193732336236302362)) (.seq (.w4 144045865339916010 73398201604180814 193446647808069306 271309951162292839) (.seq (.w4 214702973550528649 96055270751143726 77200888302603566 104780896235620362) (.w4 73395367050415002 126738156398510198 237817083151060306 0))))))))
def a18 : List (Nat × Nat) := [(1936,371195111551295623584084922825163342515003821787054176),(2128,68463355303899610370614437463578468380),(1034,411596499244593545666463874780240409497634318450737180),(754,1393951758789050844886076634335798733341671429),(61,184309367107535442820538474691896469666533235620309090554156793861),(1691,306290355870336986526191251597009699209263),(1948,85574975558471208332265611901093494577390672963124254734253547537),(1927,42540184505255736529007047279973253254),(1689,29967276852159527065126120676735460354873506308201057475086285790351808787082921839394820)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 271274582036650597 260547532848697370 213288314422234502 292386197244812510) (.w4 122940099556214122 260016840379960110 214731268714204874 213288666526715593)) (.seq (.w4 296613441609859518 301812198791649746 211129854924950 24840903457833990) (.w4 260582239547490994 122942994321179162 72556727224047158 145176906195076790))) (.seq (.seq (.w4 100703658090239550 21463103945807226 213288404597800966 185005082889886190) (.w4 72556727224048878 145176906195076790 100703658090239550 58339886422791546)) (.seq (.w4 288307846663969810 133493525775191886 257763817515326702 100701424752468282) (.w4 195843209515567822 142218833565784610 60168465465286250 312513505204836146)))) (.seq (.seq (.seq (.w4 67907678581229582 145176906194552486 260616629233980990 189228599041136829) (.w4 34129337021958090 132082208001040234 131527109231058946 216387846281039518)) (.seq (.w4 73678315066427986 122234170338905430 123362694420043206 235389425901443442) (.w4 4577569836703262 60167872643408186 310684119565539122 80998116363933058))) (.seq (.seq (.w4 58339564121329610 127304159985474578 73402466504742374 125471295655583746) (.w4 72552247681550234 109425241940499526 59746837117471642 227510510136264370)) (.seq (.w4 200344245127157378 196123598029396582 142218833406922150 229197281367886542) (.seq (.w4 195842118768332826 312513505134713454 34839063390755431 143905076340654082) (.w4 97323703632207466 14847931848134682 193447545365398218 74240861299317075)))))) (.seq (.seq (.seq (.seq (.w4 254391482133580458 33851761980279630 137296379998700494 100701424754824570) (.w4 24108256084167962 20768054534145634 185005082939952890 185038269982777898)) (.seq (.w4 8796099477700989 137861168350036942 101829218683916106 122940181227048366) (.w4 200344244936839194 189229899461525926 307582826670522618 133493714894003502))) (.seq (.seq (.w4 103936883824727178 122937926271308946 4577625788845490 97326916127497834) (.w4 120967060348409286 208926637663919174 118014661267230750 193448103921653466)) (.seq (.w4 185322000033584574 288301739189018913 185284732500250142 200339954395455082) (.w4 123364687314360658 145036976296105694 193453159103930682 195845752135161218)))) (.seq (.seq (.seq (.w4 142218833534850502 71560633817703 228105904485505986 5982543734702225) (.w4 20759361712850003 309840575083646386 193732336232237738 21890316698326462)) (.seq (.w4 137290186578526226 184301369736105490 189615542368799438 269301894802773630) (.w4 101827968756029378 208926637659327370 634072505719122 193729342485103698))) (.seq (.seq (.w4 184157973576617362 4157440467473526 253369624660086290 107878147516861638) (.w4 108862283429383066 80574980444461466 132647322812746714 193453159103930682)) (.seq (.w4 238060534784789906 312510562995342618 114075608273230438 309835416836705966) (.seq (.w4 193449521136867658 226488755704761626 17528721595108790 93945445423713102) (.w4 94508412544289830 208931744334157502 34129341402126666 121812069413880782))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20765091189165406 19077383847090002 193731056443007290 97323574621574598) (.w4 184442102920844394 58343056125170818 252838005367312206 217194910356540298)) (.seq (.w4 104499364496376362 106470119829735086 96055270973840606 97323574621574522) (.w4 112803568796213863 137855619018726434 103936415509188426 60168465385589798))) (.seq (.seq (.w4 136876023134492466 278312401285748766 241722776017895850 193731056442999626) (.w4 97324313372068654 200204697321546418 239325583138160770 21744511049859238)) (.seq (.w4 14145335203398330 7249193978888474 200067116499664902 186132593401600338) (.w4 68897306653071974 232718793772042346 74522838791423998 95210764214142986)))) (.seq (.seq (.seq (.w4 109426758110348974 206116328982780998 191475287856060786 195842127249216890) (.w4 97323574621574598 205835479875291174 137719477241585286 137860102964579282)) (.seq (.w4 109426569144372046 208926637659327482 131664041445886022 18651408754868946) (.w4 193453159103930682 142218833406924162 48630439662389966 39758351251610258))) (.seq (.seq (.w4 122941156259209198 18690158099765870 204845267678074353 258049136515943606) (.w4 20762634383986106 193732336256228126 97323574621574598 125328973377901690)) (.seq (.w4 227824712824848926 305193124031176721 190348498924280350 101824708962491426) (.seq (.w4 107878624258231726 74526876019133338 227787316450758130 125330571162093606) (.w4 193453159103922706 118011457148884354 184023803090112458 299278408746079354)))))) (.seq (.seq (.seq (.seq (.w4 24559355513341286 39899093017625650 352314029048210 228071205443667050) (.w4 237781666892287398 231725049941099027 73402148699052446 101826744770299950)) (.seq (.w4 107878499859760806 241859210021243802 106751844040907162 39899092986561042) (.w4 235390409455116270 193731060628791934 100701424754822546 97324313372072558))) (.seq (.seq (.w4 186130957076210354 89441363785521766 139826197303200402 121809277811887230) (.w4 34135251298881438 247065243003325834 287603162877988790 216885147796066)) (.seq (.w4 5568307099140098 310263169974730906 122940181229147514 186130957076075626) (.seq (.w4 310432168062684494 51728742885690993 52995509317865286 51728901921342911) (.w4 304345224451133234 103937742687634382 60167129656527778 205977086053256238))))) (.seq (.seq (.seq (.w4 193447339395585754 200061309776890670 257061224080971322 137860102964579282) (.w4 103941797103210310 104641666324826226 105626699849991846 235385027888223730)) (.seq (.w4 118011457217435010 51762114903083726 62137939908167777 205836348565555858) (.w4 193450672290600662 257061224090670466 96479755287200718 247352357139453406))) (.seq (.seq (.w4 234681731165130566 105344335815050918 208930833801087930 86062870535673534) (.w4 130120309878624046 231589676792612910 5841037464765898 492591946727430)) (.seq (.w4 39900291313763430 200065643476492270 25122417040887550 4152209314614638) (.seq (.w4 193731060628789794 100701424754560402 184442102839971098 225928326918116522) (.w4 190348589031031150 244250544740966522 11637882 0))))))))
def a19 : List (Nat × Nat) := [(1525,37636499655395838096654133346151749151460646182940),(1689,22016377526553144238414958356554180524794026778628),(276,48414561210108060836009787144487657663759586000904),(1543,747749033136278058884667793422),(529,6681702728359930388295167536807453420634256971709923053898674277387108380),(1620,22016377526553144238414958356554180524794026778652),(441,12856987990114467266191487935138710688407185020521631041060904),(2205,54510159047202797500736131186623896103566969399046993573526595462479093047301),(88,22831949542719834436010268703482629548427255197040877358956704838208314475090015645696379967636619269)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4577625708233057 21751245560546662 39899093016314554 287598270782701898) (.w4 58863835856311862 56934681359091138 190353283450608158 123218778498600482)) (.seq (.w4 126735592179437046 205694120858125763 60731445405488626 193728341831911086) (.w4 225960843202562999 278590066795938150 103938300973616614 12458959292140470))) (.seq (.seq (.w4 11612605928774458 21744691457885274 492591946727906 287598275114370146) (.w4 4581272008720926 126737946003576378 310685189155922550 100701424686011770)) (.seq (.w4 97324313372072558 184301361137263282 186130965666403450 310438675045882470) (.w4 236372930522714105 71144022549106 193453008682684182 119843651543305618)))) (.seq (.seq (.seq (.w4 91557661752524918 135319303618993319 5847982396739182 39900282687520770) (.w4 4161224348213230 186130952724092282 34129049454289523 125189846516564098)) (.seq (.w4 110838647191309842 73683374665829458 114352381219114326 105631755026500430) (.w4 197668398795525114 203301501905340078 273389608677870518 310399788375416350))) (.seq (.seq (.w4 299285525506496850 193590318954650146 100703658069005698 97324313372072558) (.w4 68752287286403762 72411501756750294 132646918962087822 259877886235970618)) (.seq (.w4 205694120756184834 235387875451543518 119140196095563130 205836506515474690) (.seq (.w4 111958722001868502 229197032286260154 66329687319713146 67633084302559138) (.w4 60168181880653834 234124742638111802 81138797906954006 288864667783302183)))))) (.seq (.seq (.seq (.seq (.w4 123641132882010594 21744373604352438 63120778560080142 287605817077073002) (.w4 200058479550727118 109427445327007390 184019894751270058 123219306925070674)) (.seq (.w4 235385925421173642 228103254290533658 119985346703851897 279683914330871342) (.w4 45537736699872610 14144124022490126 106472301646774670 145172645718198542))) (.seq (.seq (.w4 229199759487339822 122236420878307354 134336185436146970 208609622836581754) (.w4 57359428023813602 235243362473542878 123641132796937118 63128857469195886)) (.seq (.w4 235390443895852466 97323574641628546 193447867610105906 208928286891876451) (.seq (.w4 234298645940345346 184723633734099041 144045865201374330 136129816481828670) (.w4 24983758319323550 20762496856949650 34276752106953246 37230904701292366))))) (.seq (.seq (.seq (.w4 26107957325142842 39899093001372346 184442115807584238 200347985984292198) (.w4 122237468676265526 105485919470423354 81560623759821058 67632233793129102)) (.seq (.w4 229198930546330258 287036033862276482 235389352816741070 197249600954899998) (.w4 105485919548148558 97327229613705474 310685189155917082 122940181297696714))) (.seq (.seq (.w4 118053105554623278 239889151352178785 256918469167221646 76212388731095054) (.w4 205689679680833206 229197186881623778 193590318800375838 100703658137556354)) (.seq (.w4 68928141364103206 52003715324773993 200064020014243822 117168367885157578) (.seq (.w4 78891297379485127 60449184415156374 68897187631662770 64107513071341598) (.w4 25404995823012370 144192924949086922 117589768690536454 196124873472281858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200343918608846246 132788060206862322 195281297980495226 141660036835250182) (.w4 36239909975033102 48771851421287090 103937742693794766 60449940329401522)) (.seq (.w4 2463483775485614 145179702351435570 100703658135588890 4580082437656302) (.w4 95211811285731366 140810487873866350 121950075311430970 121812700775649210))) (.seq (.seq (.w4 20765408836256170 24566068519967518 39899092986561130 239332875759190558) (.w4 254107163952223402 200062091408379714 193447549936140418 197251429555734566)) (.seq (.w4 104499429889083406 208930988419909298 196123602180706334 256887512001350446) (.w4 193727362676361178 93805240483617567 62280021604115110 77794620414695698)))) (.seq (.seq (.seq (.w4 96477921427789297 105766071540845250 256917330884888254 101829592405184522) (.w4 92115570296425354 24566145689782070 48626019850453474 184019946341736430)) (.seq (.w4 254104303391676242 122236420878306642 134477743287113158 4580082443949622) (.w4 193447730114400242 142222497030150862 254145853134938802 306600889756227609))) (.seq (.seq (.w4 5137375860955558 1196434027118734 141652563351502850 60307858516286686) (.w4 294358643797852698 137431061604667422 200343918697711318 132789692310028418)) (.seq (.w4 111432701112647715 261007028818745998 78885765332014882 71571032429632302) (.seq (.w4 67908108260941022 59886234461735062 205689679680439990 145178031709034114) (.w4 193731060628787226 73400714157036998 104500623877672298 310016956446477414)))))) (.seq (.seq (.seq (.seq (.w4 5844602247780789 93524212098468262 287600749002163310 94514683269422810) (.w4 1199036984919726 254105269880952226 235387501644290766 100701424704627326)) (.seq (.w4 143622746639374958 193447279192645946 311109608106599090 4578072270147394) (.w4 311139274308390222 189222152275434385 34270894830199330 232150895961252014))) (.seq (.seq (.w4 4580078148848898 134482690988772686 36247480863790654 248370139915944494) (.w4 124482899038110565 115901726263152570 101831495150799398 14004331710058506)) (.seq (.w4 294080140936413194 205830412926524306 239612568473764090 235387875373293742) (.seq (.w4 134478421960103358 4580082443949622 8941152544591858 64673280598809110) (.w4 62424113450257374 104500782763017918 134482691088780626 193447549791180350))))) (.seq (.seq (.seq (.w4 239150083068990786 99574627098233254 87087228827535998 87892822863190757) (.w4 82404511905810886 89582067831474390 304345091430746246 101829592405315594)) (.seq (.w4 235385354189084402 4577041603306110 193447549671247858 141619003661820218) (.w4 144469765826871550 103940942404716970 62423452020575130 143625680096141950))) (.seq (.seq (.w4 299284172538315174 76215562684892911 252982976775030494 8941153478576674) (.w4 230601636832287254 205694125199394478 193732336267368162 262830332735065490)) (.seq (.w4 126879228953038574 193447828961429902 110869338745772567 34278617288873769) (.seq (.w4 144333580854955098 199217095435291470 82689598863903822 75512820172131390) (.w4 111677041754180242 85078850497481678 3023 0))))))))
def a20 : List (Nat × Nat) := [(749,9756472917805472059902993852809328),(1833,1084512552511660933582054277270),(1846,149916247450674274703515793),(1663,329432215763829251470270998479112225562764),(777,10551960982613777424391),(1664,579422134638139662426619125895),(838,328069590427773359989236017303820610043951),(369,23478046445338816641950249612530933163039777873925),(1492,191583319578814028502176215074937816663765135162130436),(1735,90059943355414518811191516710342729756),(791,152334099125940578825339064),(2202,862817858227141067016193833950368716537151701672546421289385858400260),(1715,2509114256419032971955563765167541226542850076),(2210,179607591883748095536097181695358822716661804849930252),(1649,12907192532057506446979493106543759183914890743622477260496913),(1764,1538897072679323258211820373219503331545808907),(1702,57902671083823261727070696563980273228204636346939294213946901409857399783428),(618,90392696547560755804487685597014786112),(443,291331458451399082153352298072134179664980234012908438076391347877950651896705950257093255188),(2162,740492982088777394920380271128597100544040),(1669,289288951585540081104063773898354418643404863555632024858247117501964067722009044786998386708),(755,2621269881715349178623375043699150383892154701879415780911053196148571123598230726496072670964940271516615659943602701110519495413690014588798354300128144447681764367681261336716685744821996024397832)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105345246362799053 208930833801087930 202878932956550846 119420056064432662) (.w4 73680071880540354 193593896592279278 134477743355270530 14852188222068278)) (.seq (.w4 184582840516414998 30329180169639082 25406851302362906 231590913882393966) (.w4 5841037421774442 39476880516382722 201333753895126122 311107302781162666))) (.seq (.seq (.w4 126882213782560046 142218962342584958 200062443760061862 118012767004333630) (.w4 126919163663422842 60167309999415149 42579466341256558 144471436420915374)) (.seq (.w4 124908096585139654 122940181295730002 193448060945108718 234123063272738106) (.w4 241477529160846034 251715017384206265 103940942377453418 64953539945504622)))) (.seq (.seq (.seq (.w4 252137397344994994 196123602225796914 63827425344949038 120966527805332467) (.w4 20477938284694918 37229474631189454 103940942424640334 48624941906987930)) (.seq (.w4 193447871797727218 96479321496130851 72412386353945806 122236420836361902) (.w4 87052343913319214 66360579957786538 61856172772101018 80434242928969390))) (.seq (.seq (.w4 37789212000192418 39899093001372346 184442115807584238 96055494272946206) (.w4 204850782552006318 119982761184008702 122239989996134714 200065604748776894)) (.seq (.w4 193447279208240702 73826349708021050 298402713193221654 63965457020945310) (.seq (.w4 241439565897736366 122937926366987718 143622746639634158 352721016427898) (.w4 16256071133496102 225254041763780342 195277665374111158 263256419155382178)))))) (.seq (.seq (.seq (.seq (.w4 121108605281835010 14709754169593738 121809290486417858 34271066752621210) (.w4 298575159221494050 197110791816679434 77341844868371942 283096629742996658)) (.seq (.w4 64953235043845814 202732620467340978 145179702357203966 193732336165654554) (.w4 134477743355268498 193448060762789438 52004754748411194 238061063001280190))) (.seq (.seq (.w4 299287750418960330 34276044778414255 101824708978480438 255089749352582574) (.w4 141656553440742526 285348528287581074 63123707842593350 107456553624865450)) (.seq (.w4 19071765860649762 100703585068717346 4580082443947758 52006159180696274) (.w4 299287750260362942 239325583031473274 37788765115449826 39758351251604714)))) (.seq (.seq (.seq (.w4 39899093017631546 122943179175829486 118012767186393710 119143820981507450) (.w4 34276752211676694 101824708978480446 143624090782076334 240033625616979235)) (.seq (.w4 48624941845120202 235073166902493882 115338694705349162 116748122604248306) (.w4 103937837105351306 234123093460587810 137433844683310874 26107957325142842))) (.seq (.seq (.w4 48626019850453690 186131012962033646 73820864992452782 4577840395520722) (.w4 118012767125313078 238063438114523950 193453159103930682 238096986280627602)) (.seq (.w4 119697687185267277 18512917800881850 89588162407503890 19494588180271030) (.seq (.w4 45251249425026406 50038703534317326 71483330592922 52994388400209926) (.w4 189363753061254094 307163964368556022 117167547610767890 235387110850234422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193447777410813330 306916900559716470 219762024053146297 50631344392968298) (.w4 193447725816815005 130824852142727707 13722839283991418 119985419718169846)) (.seq (.w4 188840621838634682 90993424205154293 53554151358795182 283939263723015634) (.w4 188808499845596498 43981854546402090 633329469031282 24277970530795526))) (.seq (.seq (.w4 4155855470270566 141512577604453082 139793273268147758 289430637004268042) (.w4 218501429675753898 5841355242013334 492703667651686 14003816291958790)) (.seq (.w4 123218933287555066 134337662911056566 101264490513629302 199918635271915558) (.w4 219943413487703622 80153992076008697 301532476203794858 126740020400428446)))) (.seq (.seq (.seq (.w4 132649272599971594 185993156114093434 219906086066526246 192605126196005770) (.w4 188803530608545098 145176816130790982 118712855384362386 74383316771347426)) (.seq (.w4 108023905938376358 123358343520521666 132647322828478870 4153742389092882) (.w4 126736541421210962 33853273874172830 60448965590323126 128992357190276910))) (.seq (.seq (.w4 352502100497786 189645258101038978 222725817955982274 126734892220616510) (.w4 352588056859822 200909179193596710 201888327747212394 256919938058098290)) (.seq (.w4 188805025279318978 123365782441362370 132647322828478870 104639106548831614) (.seq (.w4 211741537713201682 72552084471873654 235389820914567386 193447545482581878) (.w4 143907511482488055 213153461020463102 71105363516274 218504156939095990)))))) (.seq (.seq (.seq (.seq (.w4 25684718440218714 199782768270967206 53698517167740466 163612301744741906) (.w4 165582691084472898 168960476674593398 161782942073688790 160375627318366978)) (.seq (.w4 159249770360017718 158123913401799518 156857314660258694 155590715918455718) (.w4 154042667969745882 152494598546199570 180078257231957422 194574201353079690))) (.seq (.seq (.w4 62280953709532566 121673148796834894 183454999223276634 24564294702667878) (.w4 206533378724136074 249883806474108942 14290462314009574 49189214661443982)) (.seq (.w4 13725639634257274 181766127951354426 134339067423034770 199780521995600602) (.w4 149397424612120138 147145560371826822 145456641790120010 287315709316503050)))) (.seq (.seq (.seq (.w4 170644481784088334 126734561525437646 155169358193300234 211747026835805922) (.w4 145176820458788222 155204168836519798 130815918534105505 123219379839638450)) (.seq (.w4 80153519431552790 238484070048139470 155166802532828106 276338842331057490) (.w4 137295521009697190 251152496998687102 193450861197334402 231165470485348610))) (.seq (.seq (.w4 143907765056375014 39618352713373798 211121274557722 18227199177333694) (.w4 49189214629593494 223702656500172154 119986253213801018 25684718451494290)) (.seq (.w4 199780732352274094 145176846196217394 223743325667264270 212165221356721) (.seq (.w4 143911694711718286 115338170710429102 33851761980280026 73682902118106062) (.w4 119984427580330298 155198718513450386 0 0))))))))
def a21 : List (Nat × Nat) := [(1788,862817858126652264919615258576657298124108846903068000629118707957839),(1691,37388715988681210542895739596054200367),(2180,96806325002681626738103808930794054739924837997780065589875466605849978593297),(359,232760232624979723816144199687),(2182,68459805835177249835508836743118389276),(1776,1262925999336903469828332014319308105699800902944497451013),(1493,1271296300895495209877021890977905366098100229),(1341,96273316722904527354830238158933174517737535717407790901718409244),(2143,209814688070961566071635781482095255412740678014376063811155369991),(1102,67270355601636216816400596523607520867072333856871890087876778029954145988867712476503614933686872904026891598426448858252810136282218946564)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 301674996174753297 211747215796539422 155204168935607890 135889254155491753) (.w4 62278784693112138 194997723880687806 118716007984467282 137292153708807950)) (.seq (.w4 212874609262564730 14144132612424378 120301495129407894 8940002524991413) (.w4 120263523149483438 301530071062741510 4155855564512114 193447545376277210))) (.seq (.seq (.w4 103767916517332526 239185764675425702 85782129900461306 79308020743604846) (.w4 34136118880047006 299287471068611522 142221144185840254 193447867544181358)) (.seq (.w4 10069560770011826 70787508537454 4155417596333402 199777318096798426) (.w4 216778461809940018 93381949976157434 85500118173949142 99015113094400658)))) (.seq (.seq (.seq (.w4 205273269875182330 140670639408351730 33848407613181878 130823039649907662) (.w4 137294155372890158 193731060583833982 94653625413210386 116462447112424626)) (.seq (.w4 228911352411129922 306881875178101934 4158217745401646 79730001267199314) (.w4 211324522292774582 188805244179254866 310687542651722350 122378905231925562))) (.seq (.seq (.w4 123081928168244614 189368469080972154 9083699075026354 193731056372880594) (.w4 183877185816300946 260962826183447674 81981990074648806 89586302695445914)) (.seq (.w4 140671309410928774 121950075321260102 291822834982786626 50876939469004782) (.seq (.w4 774406245778758 34833733147099142 5559317639660206 186134659391488002) (.w4 306883855071251634 104640309083834158 79730001267198434 4152539794310822)))))) (.seq (.seq (.seq (.seq (.w4 211323800738273642 119982645285555730 193453159103930682 142224769071781250) (.w4 267481046906935918 117871600135507546 123923170389462286 267510597093756462)) (.seq (.w4 189221555273405617 187393273849651270 200344249272565890 54678173444179014) (.w4 37937805036686802 783266794117586 36241314148450322 24700187467126018))) (.seq (.seq (.w4 18935972041392818 200205182600675398 127723700986249346 38492487083298850) (.w4 129552541256417351 24278361631294106 37547624336261250 129552618360085549)) (.seq (.w4 634476472632354 19633985772257982 4575112980537510 73400503728801118) (.w4 30611204759127083 124626844956820322 253821990944573994 302094154894216622)))) (.seq (.seq (.seq (.w4 33434127853880326 24699435649401714 19351686175720114 116744935638896198) (.w4 60168203375283350 72833860041115334 120823647086118930 127720746007986246)) (.seq (.w4 73395774874783778 229197285662985770 200344245129123266 193732336188986746) (.w4 241577743517909063 128572425217182070 2466627666904010 229193239861207606))) (.seq (.seq (.w4 127723705352654378 145034412205479362 122236420839250466 38492606331196990) (.w4 18510833405756122 53840776145604086 117590056604077598 73395504439430402)) (.seq (.w4 89722302819377667 24145303285041655 280710234175504386 33848841274988090) (.seq (.w4 216779741532193986 289148861437515554 193731060737974786 256922158476891310) (.w4 286474995185027058 126312928783570490 73400220146272758 125329823668441034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193452811214062410 194713490260861618 120970131347409090 192460699554226146) (.w4 286474995339823634 74382500755080130 94648175072053130 63404083248302298)) (.seq (.w4 208791049833744422 29629057493964654 235391612031145130 312513500800688766) (.w4 4580078148849610 238066826774257978 5420148068097459 38492156384975762))) (.seq (.seq (.w4 308144999191610074 211039761606970850 122236412288372766 224098670742672958) (.w4 285909481299711294 127300938752263654 4577780264144142 285943669031244914)) (.seq (.w4 265085852049280537 125615735372451362 14710888011603946 14144347372978550) (.w4 44122557661904914 127162108291647994 298722116027097286 200345924451110226)))) (.seq (.seq (.seq (.w4 42860249764921474 48344231606944002 209910678161560954 44121213359555134) (.w4 209950832814789902 24558912921865349 41166963032391686 53413710102862354)) (.seq (.w4 286756513101584966 63543253057735482 193447494019386870 308711122088330238) (.w4 8514976688573938 78883377330192594 122377188326578854 124771873094703918))) (.seq (.seq (.w4 186271685807246674 125757671080002754 86205531145344378 16262402010055074) (.w4 93945703125552670 127299847906466658 285908347201985326 244853948915845618)) (.seq (.w4 124485738200370717 265082866890902746 214840744676234 41173186462162106) (.seq (.w4 76775033840010238 119986613827340046 211041543887328826 94648394215136226) (.w4 258327214056999838 125051630043991038 285909515526806050 193447532609996126)))))) (.seq (.seq (.seq (.seq (.w4 312515755765334858 299285534210597502 89582042093100227 106186883905293798) (.w4 115760013822073414 34270620062649858 251149778390420874 258327214049793922)) (.seq (.w4 125051630043991038 285908484734655010 193447532609996126 312515755765334858) (.w4 299285534210597502 17523425992154307 29490896981531414 23293061604770258))) (.seq (.seq (.w4 243836608661887046 26671096236409530 21322564887971246 492832475382278) (.w4 14284857221906438 13447553563427214 184723577897553234 233448586008269994)) (.seq (.w4 34273463317105881 127159063283043722 120121694947053030 200205182599109826) (.seq (.w4 211747215603996222 60450047876599022 123926541946132270 308145635110880450) (.w4 238058937123414654 312513496458011154 121809122120278330 194577976546889214))))) (.seq (.seq (.seq (.w4 125610108954806694 287460002926363418 27374156618867142 633320867823830) (.w4 44122557702406154 33854970375640630 193447498176987266 30610715320288011)) (.seq (.w4 24277223212647562 35960084212417066 6970171453674766 229476312548704638) (.w4 121668591900630826 200203417516186818 184160619294295390 211041548350067838))) (.seq (.seq (.w4 71285447053084890 208785908724205358 308145634961069954 310685189057354350) (.w4 42858226668085938 267480729875718674 57357319114098491 74219376152090)) (.seq (.w4 274516414660025362 120119895165570534 74105509645454846 286759249039529374) (.seq (.w4 76775033923111106 79733471714282898 208785908761037442 125750885031675074) (.w4 74139375540180846 127157942327385981 248221218 0))))))))
def a22 : List (Nat × Nat) := [(854,5821482393839407276208293543165959),(1756,8738657476969669068539769419262909925659165409559059326181383),(2180,2509130595289800593631625750516792768642678831),(210,4178532939542113475840105716523013),(637,8356897508659344381338909634813980),(2054,8738706498119664330340502727774656022227902004914861868548112),(1900,2509130595289800593631625750516789469570785308),(2189,175119503422405264285724814674093437859762049170776068),(1491,1940320019310515291272035622493795830342991877),(462,20554797836614046463030278148233624907515980808239),(526,2019413606080957482985413982207971749912380361278824919577500202863194404612530921215973476401157),(1893,104502195363480905783043017004111344616152284391469771940396507152)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124908096585145749 90848636569558423 14714348693851526 86909249614184642) (.w4 312058140843248014 6829451135484602 14292137463709710 236650496955452958)) (.seq (.w4 260296838830819374 74102142600416766 200062679875390802 48343467023078970) (.w4 186130957076206706 60449639688377518 120964148306712366 125750885047012850))) (.seq (.seq (.w4 125051698767790798 306886256231121738 310683909255666286 94050089258523170) (.w4 126174733954255246 33848407597583878 125610469770986446 120964642211827190)) (.seq (.w4 60449639746570042 308145634961069870 299285534210596274 310685189168239994) (.w4 127021723135805243 117869160592117278 123923170389462286 6833694664857175)))) (.seq (.seq (.seq (.w4 125195159291365982 306741021693642946 190491865020832562 4580073689383574) (.w4 205553366143796574 104046462320315894 286758574896908342 89585684250560706)) (.seq (.w4 205271886797539462 197669038741588354 125750885203646134 43143883982083450) (.w4 117871531413933594 292491566860274958 244957264457963714 125752800586960414))) (.seq (.seq (.w4 119839446769669498 209071171973223542 57773093351654074 40321541706416138) (.w4 44268612356210690 287598275077800554 184161113290249386 127300633885049955)) (.seq (.w4 205266831618147278 116468155087134690 60449184445041662 211745991728503778) (.seq (.w4 308150410875833826 299287634350120370 193590318954650146 238061243404198578) (.w4 103938210844811795 25263923315279046 101269764841344830 97466614242157082)))))) (.seq (.seq (.seq (.seq (.w4 191339454329882674 291257505630724598 143905552909665766 124908096585142270) (.w4 200627390837493482 299956108250912330 109424670667114034 124485738096431098)) (.seq (.w4 144047609020751554 122231971117865974 193447614315826922 277077207399471650) (.w4 50882290760752853 633342352229470 24277970531188742 89587641601589910))) (.seq (.seq (.w4 25263158824210198 193452132419833198 199923694805912978 63234772535023174) (.w4 237921114768645250 55662215776373270 137289426333141230 109424941250052490)) (.seq (.w4 251854131484495278 122231240973157722 211747215724841010 128992357228419618) (.seq (.w4 199923694805915002 215793441113052742 41730304096536162 121812288477659554) (.w4 192185271711113526 66641225941192470 34695482427507414 244962053257370614))))) (.seq (.seq (.seq (.w4 97464346489725430 118719254957721650 199642223996903086 211321769211139634) (.w4 119843690263678546 214842537611591938 187392960231047170 260687600251112782)) (.seq (.w4 25268964661233902 112383276298604350 186410336051989970 33851761980280066) (.w4 9086903223911374 134336185459350962 118719254957726690 193447614278733854))) (.seq (.seq (.w4 244673586149105075 43989624164913142 353035620916242 24417956512727046) (.w4 219768775751172786 196259198475635446 141519453851419586 132654456635334978)) (.seq (.w4 119138014252177954 134337869041437394 200803338468660602 135882824789467465) (.seq (.w4 239895812839511258 89588158306129590 104644784495596926 199643113052113674) (.w4 63123218162980422 67206340707554646 119141467420034742 128992357061822514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187822666358691194 32017781040028994 141511817321324234 143764815644531238) (.w4 117872042643492858 119982520715513102 97464346491293074 199923694715211498)) (.seq (.w4 59885873752118858 67204364842768746 235389911247029942 235565274687412086) (.w4 263573314709164029 263532731726766409 123217365658832890 120266924852707330))) (.seq (.seq (.w4 128992370089856746 220928764976108922 260718931006005665 73824288121096914) (.w4 43707134750985118 141511993373688718 299146866732503034 137293566860527310)) (.seq (.w4 25544586490480478 60172017335730894 98592346696651942 235531662336008162) (.w4 97464346556173650 199642223996897330 200765684490376754 123922655124856242)))) (.seq (.seq (.seq (.w4 79730675624119534 228911352381771806 60448802163067806 211324522295531310) (.w4 306887574679260754 299287806094940782 278169400434792999 25263373619631270)) (.seq (.w4 112383074459783162 115764540827307474 33851761980280066 200769214880220110) (.w4 299282699433221554 306880346182980990 251152496988590026 67205039129433986))) (.seq (.seq (.w4 116463722717710350 258330645696284554 128992279717940222 123926542120719738) (.w4 212134743272004206 215402357541374834 200909789323531526 24559767620751166)) (.seq (.w4 281405722529170570 211121265508786 57633768914616322 42996924095732274) (.seq (.w4 117590567553926490 123923088792292610 134336185436278074 43036210219128186) (.w4 235987487311335097 216808955060096645 41735470921351586 143911282467602690)))))) (.seq (.seq (.seq (.seq (.w4 80440560777371958 21463809355091774 200903831926800710 193591598826851762) (.w4 73819787018179970 63126667085024850 184582844703901762 34273973414499538)) (.seq (.w4 193449400897438918 16261683733959786 61295469125108438 286755319249439266) (.w4 193591598697351666 80435411001346770 30998745176674110 19493076539344434))) (.seq (.seq (.w4 8937807665242190 192042167678733698 297737357190171958 282680271363311854) (.w4 265086917093950810 124908096585142270 119138065725328722 63124863142398674)) (.seq (.w4 89018675502978934 60450202350193566 228911352411133742 183880712049200722) (.seq (.w4 222268705606145194 50884068885726286 775394337162334 21885351601700882) (.w4 143764300212798046 25271735981510534 101264941589139498 122234556929350194))))) (.seq (.seq (.seq (.w4 128988160878775610 306633729227165418 124486704434449625 213852076226453262) (.w4 71479035502606 186270165633270366 112382416237331150 256783637191395878)) (.seq (.w4 251149778397892602 211320961789663106 42123844344680018 30610728037191082) (.w4 30900689830479038 21322397353312274 8937403918262002 119979480018259894))) (.seq (.seq (.w4 184442382047317394 31775145334215806 216808955060099981 193731056237093366) (.w4 80434363034830898 130817366011060727 294642498197848790 305897249538244982)) (.seq (.w4 118999411460870138 137291874741716830 60174632969765766 98592780501452478) (.seq (.w4 196267191507159798 119987734924828454 73819787018179966 104640249082220266) (.w4 211776808032865118 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1849,1226140869339002867818870459151002091956311013219851419653),(1429,19185078929108637046343413144068885609344033971157879629414416),(903,34896217543320683200787516220253614072861043187728),(2180,306290355870336986527298065248631527047215),(246,10446163989146567073391657569173439978795550050455704276418564),(1324,25613677210554399335819224641178394046337377505352710895050878),(1852,1109271655860864837712698671249),(1872,3126669560905436288798712679910010852590796519365428232264),(1900,2509130595289800593622558142705828303923961860),(1676,4594498000073097934140763694093226440607203356),(1332,67145437049481401330226773808373671942487792243232713738492094851372019729644993271554053),(1897,519503860008791609030175117092976096654425143801605062245192234471471215020174661927909433349),(2173,1015388079123858055249937273139236426006818406437813141572693258448666098001248300),(1504,759802889408911670827178609223398950475729828466581038041790350459831302009272769482258903121117136946149465172716791479880495915013)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 258325929823901569 186271746047937534 67204364994417874 208785908737837698) (.w4 211324522311517862 306887574679260754 299287806094940782 137293184678139779)) (.seq (.w4 117173333064752934 34270611488313270 258331822636210050 104641447281495278) (.w4 79730675581388814 228911451159070374 119982645357254446 193453159103930682))) (.seq (.seq (.w4 97467975738660222 142224597228004018 14426067434507859 224126221918732306) (.w4 129409166416741970 124908096585141858 18226395964020599 289145172093113626)) (.seq (.w4 128564432240975014 127863626745056858 99151925038489546 225252388305706350) (.w4 103937802890053478 85501140271964014 59885637456430910 101262570695886534)))) (.seq (.seq (.seq (.w4 72693135448410122 97464372412223018 205975604306580846 193729578867431794) (.w4 145311742375827318 200344245129118914 238058937093530238 119136536723259522)) (.seq (.w4 312513496458011154 21328241789477178 2752676954046466 4580077986054682) (.w4 18964662357790750 123076554971355361 265086895581892190 73819787087384162))) (.seq (.seq (.w4 102529238155070358 129376122023380670 219339966438383162 94367670903311942) (.w4 60167103854610578 122236412129642290 187399149274466354 224091244799527150)) (.seq (.w4 129411876541105790 129556947841125258 104394284788684154 19360533855407709) (.seq (.w4 104364804162132058 77197409413434274 61011528767178966 67485667986048686) (.w4 64818252915607410 18933098531456794 97464440976901910 211323057633431578)))))) (.seq (.seq (.seq (.seq (.w4 42858999766647810 310684119565539182 4581233353759266 306881729117359698) (.w4 299287806142648266 260716774970528975 60448961097441222 286051541469300398)) (.seq (.w4 33848407599681094 211323057628054478 122231816462861314 142224597227998522) (.w4 238058937153028226 195983947024371246 128992022098810734 235387875418251902))) (.seq (.seq (.w4 216067515977635202 119136339095396206 294072384490741615 222576786925723559) (.w4 14005138892986406 8804792478662862 283095311172837318 43137339432046134)) (.seq (.w4 117871600135507546 119982520715513102 200345920038570706 193447575472242818) (.seq (.w4 305189524938591835 104500757051934874 127580743049086638 193452811104100294) (.w4 211038116589931834 245903859142173310 15552598425927930 633372658565530))))) (.seq (.seq (.seq (.w4 222154866273746950 48343466949018318 9362988083252782 145177902767869986) (.w4 306882029831394878 310687542651722350 28219598567743802 14005139163519014)) (.seq (.w4 87899449912921446 129415978239860646 91269577845050946 260719059894607214) (.w4 235387110853646142 4580078148847666 127725169999938910 209388101852399854))) (.seq (.seq (.w4 58477403566316841 129556947841125982 121673462234680722 294072616181996843) (.w4 69701189335319410 127863897320786342 24277627131986338 193027351643750798)) (.seq (.w4 237671410593994095 90854361749588585 193021471943102046 262690329677335982) (.seq (.w4 286189951200985638 104782515488361714 72693633685588834 80440113978345426) (.w4 119982653957279286 142224597227997906 238058937153028226 205975595733028398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145177159724505458 193453159004837438 312513505134710810 121810990198522122) (.w4 260157153505780002 77197224898404294 85359122842585098 34132764645198194)) (.seq (.w4 229191285515551682 195982851791327266 145034412205479282 193453159103925586) (.w4 312510567271699842 200344155024066610 145074299490336898 133212364297144821))) (.seq (.seq (.w4 15279331299237266 286477958915883010 123925261952950470 184156478838478394) (.w4 117167770879202478 266383971397047551 61295207207997081 88031855387937314)) (.seq (.w4 72394000113622 80440560681814150 133212050794027758 119140191800466834) (.w4 184161108877707986 132193547553150282 193449538354749762 137713284048917843)))) (.seq (.seq (.seq (.w4 54122683578945358 18234646703967942 238063365161686354 145033918156442938) (.w4 72552226379859714 59886835787041250 265082656468703594 257488368305769310)) (.seq (.w4 113086912067079438 312513444980393654 287428994529305214 44409315448651990) (.w4 222582125590282658 295204198437031950 123920129721702578 4580082443949622))) (.seq (.seq (.w4 239787180346115422 53129675499182305 184159210561675354 53134537423626835) (.w4 103345394799943770 131239578476544726 41729114392825874 184156478838479430)) (.seq (.w4 136132754067752130 239890822087514718 193590318932363458 123646530586512082) (.seq (.w4 283659352033264170 266631498983347434 11330894896892402 144893657566609410) (.w4 66363595011330066 239755745383883022 117875736308285698 119982520715513102)))))) (.seq (.seq (.seq (.seq (.w4 97464346489722234 4580073800009778 145035601936581982 67204584074446594) (.w4 60449704133987230 228911352411133742 310687542738490698 257518355934414018)) (.seq (.w4 101264688343617221 193451767554444170 102389716155435730 129698307983579807) (.w4 246651873724796570 131945430540028366 235246429110212526 184723582201169202))) (.seq (.seq (.w4 89692492481891690 193447738768034622 89864315928217883 90993294252935718) (.w4 246644950243151534 14153431327775390 44121668623204362 206819526606654822)) (.seq (.w4 18375251191077054 193447339227551930 4580078031277370 63126448088089950) (.seq (.w4 89054362391218818 66363590822268589 53130856705237294 101264688182136478) (.w4 193451767554444170 63126606921141562 74381646034306934 98588446904616614))))) (.seq (.seq (.seq (.w4 104640575530669514 235389301361673910 266349713672476030 63123016417877234) (.w4 136876349386557147 101265064991102330 193731056276283306 67911690202712786)) (.seq (.w4 189645168081931935 353185940578490 13159382523641862 115759378171494594) (.w4 200202738761145490 124765091289563266 299141591325966606 131521053447094542))) (.seq (.seq (.w4 66645065636716866 289148861374203742 89019470066812390 186130948425583954) (.w4 191481017411638446 72552226182203610 108023905833651342 299279577026858434)) (.seq (.w4 97462637240192594 60735212045407610 257486710519433974 104642662942443570) (.seq (.w4 191764309218887350 89061182912010786 131101125859154949 115724409678927226) (.w4 121002863187135610 130397416942541829 98594447007616366 98622205148073094))))))))
def a24 : List (Nat × Nat) := [(916,306290355870336986526191179529520056631343),(2011,6132988078756978848051706192965758429225369734),(2025,705103946755236744217533340410152793423883),(220,705085835760036183508560709265891342434330),(1371,213936082137961954661320406401748541160502313202468988392176828430),(1688,705085835760036183508560704752945329315866),(1030,306290355870336986526191179526220984737796),(1892,68459805832697742757996716131108347932),(2196,7013023616349572316978040580578706993069217269776042294413418663759691781),(2070,12756407216576564489129932632575605853280342125612897595932677),(1829,192330786244386143635376682926887225629510994724634671),(582,4594296552911860426440253926282116888969822236),(625,1094416073084198394461575921722),(438,40926640147267696451526737029267880061645518897180),(377,4594498000073077622018482446344623734240149532),(632,168384903877542268625042626542311596890251179464187932),(859,1262776220732522240217787670715),(700,50244885284918203817399823329931857021513369954417506759426941356154973028735678065289299664027454314261541909665645565848556824080567975950)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 633750348827377 189645112072405002 298724422424797382 193447339316544206) (.w4 48343467022947714 191481017450042482 102389716299876006 60450047876599022)) (.seq (.w4 123926542008260398 137854154690830623 111401020544356170 261004958624057434) (.w4 192185791547116042 309132348023572318 265088304473508746 191481017387521410))) (.seq (.seq (.w4 74382887247087834 244957002346728202 205694210871593886 193587389556399910) (.w4 191761813704217978 40570947418261554 70379519549626 32446848236847434)) (.seq (.w4 115766009593925418 186130957076072998 41732472897475758 84830498290175311) (.w4 14711038342008626 186130957076077126 308883879633163438 19492569538434885)))) (.seq (.seq (.seq (.w4 13444203300193798 192318226751488246 193447339435036274 4580078148849042) (.w4 9078875875251522 24418184293686155 44122557661904914 48349437049640206)) (.seq (.w4 135040087801239775 223952650620704122 137575015912251178 122801028581235730) (.w4 101123577004363570 122236412356792138 4580078031276754 186271685848015162))) (.seq (.seq (.w4 234820522981630539 23293151736693442 135460612093712206 236650535615006414) (.w4 4580078094585746 238589555427575134 184299741777035458 87189899944038031)) (.seq (.w4 25552420657369102 131100619034791710 91554063433666470 192186169541856474) (.seq (.w4 80440560841197406 298296471792198218 98729201442554114 244962160682538710) (.w4 193590318777048214 73819787018177938 4580078148849610 186130957076071774)))))) (.seq (.seq (.seq (.seq (.w4 306880019786699950 94648394196261858 113085524780975990 228911352422403310) (.w4 208785908764187822 123926542120719690 299279577094494830 101263359943478866)) (.seq (.w4 96798111172988866 32302120548109989 266352875873308038 81987440358269170) (.w4 184442098499392890 82018458684429442 145595708480227949 101123577030840210))) (.seq (.seq (.w4 191475605708543354 61682240576361802 60732261586766106 186410336170478326) (.w4 73822720460000514 240563195998180682 131240162548582802 236659202751270734)) (.seq (.w4 117590503126798358 144858366839688450 104644226271616130 242846948297247582) (.seq (.w4 85782134241824654 184336562689608078 184298607973304673 258011303250562982) (.w4 193450281479375254 90571958080738686 216386519101278562 101123577004363666))))) (.seq (.seq (.seq (.w4 18370664007012262 97466614142148906 94653625459611194 59886835798051982) (.w4 61012310471547242 99011728667249402 104640575530669514 193591598760003254)) (.seq (.w4 89581754509858251 141937964023613678 73819787087388014 60449875934775042) (.w4 102428890661984046 236653743847837297 42862418794712906 90848910295269634))) (.seq (.seq (.w4 42858256856058094 206116041123630298 34136483951877926 111538181142676418) (.w4 193590318944030034 142217484784176530 306880019786698322 72553063791008738)) (.seq (.w4 67909392322202526 108023905938376358 312513444980393654 310685270596983330) (.seq (.w4 132927874398456831 144576647002263242 191193495276558518 200345924304963154) (.w4 286586235872280706 80433727485577714 286752905502695379 297738903495577538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133076819458328814 97464346556045858 191478972917155890 101264378879350090) (.w4 137861116677098303 218638778420888514 24560042496034410 492591962456682)) (.seq (.w4 256779359396891926 259175560234075242 287183621945235146 67205344098458258) (.w4 191479204994811574 193453159103930682 73824077870601598 200205182613922322))) (.seq (.seq (.w4 145035662015925842 192883092418106699 88737667721041266 208650621604660902) (.w4 287460221969828090 217510237195930758 192884621187285374 129408552193952250)) (.seq (.w4 44412029867720722 189647689123824870 295205624429745910 120823904907106482) (.seq (.w4 200060592498216274 48343467023078970 193308835272135794 195983947080603362) (.w4 129550174618981702 200380902697670510 129409905140506713 286197772149922946))))) (.seq (.seq (.seq (.w4 60730444671421346 119984822828081006 48343466905242322 211039817346389318) (.w4 56899244807494178 256779496781193442 60731355206589806 57779411320774510)) (.seq (.w4 492591966913770 200348591476638826 193447339324671178 200205182550215378) (.w4 186271746104034654 43178408082347334 72841182960617961 73822716341456426))) (.seq (.seq (.w4 271662431539500402 120967300881124526 91412892352843358 286477469121449318) (.w4 200204980641536186 193308835270165854 114915020944149762 272436168897792534)) (.seq (.w4 19493351222482285 129410708483416046 128572008636547326 116609743161201842) (.seq (.w4 94789896115915958 283095311170734098 117169858312603886 122234170136399322) (.w4 142224597227997906 48352460502275638 184442098676076114 205833002856944810)))))) (.seq (.seq (.seq (.seq (.w4 193449658699814622 310683857633875270 48388048777452066 88035205517217373) (.w4 88884363489647842 60167129617729682 128572425212856698 34270611385945698)) (.seq (.w4 191621084795047306 191761268367496642 73820749114971250 299281930733030098) (.w4 193731056443005474 306920542800519858 59887561632320281 307168358053380470))) (.seq (.seq (.w4 118715144591314258 71008155472431786 274060449219940278 45250901690876326) (.w4 120261594714152838 9788125520135514 212220975711502 199636911262073522)) (.seq (.w4 122937819018499634 60731182491864466 256925654531508918 122234556646754266) (.seq (.w4 96061769081359150 137291359203563058 105064032491771258 141514488966875846) (.w4 14856233935506838 63545748493377198 143907670543765310 187814300622331214))))) (.seq (.seq (.seq (.w4 24707523072426002 299847723845223090 100701424686007642 229194764414949630) (.w4 193732336236303682 200627390837495342 193447545386373150 302237241717331503)) (.seq (.w4 101829557966937150 47922749062155395 18789882801757138 116181001072903438) (.w4 143911596130241310 212220975711538 141512118124085938 73396535125937282))) (.seq (.seq (.w4 225113235543756178 123362694419778218 235389425899608434 193448073738261890) (.w4 218494952824144407 132645535896903782 225113364390019606 193447545386374698)) (.seq (.w4 5418507316003351 143912545076445294 115905243841760722 141514733662833546) (.seq (.w4 73402054197970606 100701424686010042 205975595687152942 235389425899608434) (.w4 2087 0 0 0))))))))
def a25 : List (Nat × Nat) := [(687,4594299275170795793947961633278977442627141660),(1309,402936197173218187095701470713231771566085),(1537,2893679368754427170703766777207060621693138251387879178374),(945,34896184128961356542295445252462627639539771105308),(2036,181107275898186145825317863628992594644685229327958060),(1935,5664999108802574972090938986874311250894127168),(2180,37388959456828245425560446719509397551),(2182,14363737612627586697631079742932992719382228952587282067718151),(1419,6460792919197701750569883706234199093592572983539078801451439203534757892),(800,2843679890210801613034715967282600959135498366),(332,5776211531486369300698958773078773918240972834),(133,52926815594067572740668487321470558974710191727652660427006076979475141353479),(521,9620800234376429294280353335486817108201901917705653489048101997802446749528854126250085849862301142296800845828)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 25689022064035877 144047926849637906 63584063924930318 352593390936401) (.seq (.w4 43278107002077198 101824146262395942 25688261860462590 123363278458129938) (.w4 195842118657317234 145176841894828578 56368703709419055 38780254264954322))) (.seq (.w4 39337680825156870 36521676769395982 24840173137756182 46232846915404478) (.seq (.w4 25266049488590762 118715823197064594 191480347376556286 193732336236303738) (.w4 119138714337744426 213183581698591442 34700941482335565 299877874525607466)))) (.seq (.seq (.w4 141514330053216705 297872579030653474 23152873809707562 291260619686085506) (.seq (.w4 123221686252543002 139829981297183330 245664512276766406 58485576863256342) (.w4 192180813611997202 216104438669711306 89300455462733714 99575181142330050))) (.seq (.w4 61011545952946814 72833864335558334 256919053326551058 122236416487655386) (.seq (.w4 225112685787944390 123362694419647146 235389425899608434 200627390837495170) (.w4 73819787018178590 137291874509326082 199782768287094698 310687542740984338))))) (.seq (.seq (.seq (.w4 212134420992565562 300122704677896766 300164000951899690 99715712661653965) (.seq (.w4 82404511775132014 60730053790205638 94367374396163758 86063849697905286) (.w4 218777995589913122 57070234906336102 39196762796002342 70383789475422))) (.seq (.w4 52994955124475450 58485576863256342 206113124928132478 97464346567710422) (.seq (.w4 256922381773637682 141513887529371618 299282609250570046 189229647134528734) (.w4 238061857496965458 122937926368041214 310683849060847026 235392814632867194)))) (.seq (.seq (.w4 145176842005452162 97041704488572163 189225944936816950 100701403229128838) (.seq (.w4 137291874523220650 199782768287094698 310687542740984338 310082215329734970) (.w4 287606147927446746 32019404491268806 199642997166245502 48207020207314482))) (.seq (.w4 78851892037357566 67063855091488086 230601336106190534 121670331184127102) (.seq (.w4 80439315129368830 193448073841938238 96056408966106514 63123016328482106) (.w4 142222497206048302 213191647739847294 14145442617429029 187822955012882442)))))) (.seq (.seq (.seq (.seq (.w4 235946401405017826 143907880841715402 259593834292121526 67346450943248446) (.seq (.w4 72412386347256814 104921633723975366 101826744755751842 63127268371533058) (.w4 200627386447366194 142218962440884254 100701424793882050 229197285662984874))) (.seq (.w4 195842118768334146 312513505134715410 120689193243023071 64675767232302910) (.seq (.w4 72692766072309566 191477401162549002 126734892305157422 57500168594888058) (.w4 4158625818419698 212753626472947 120688707741753506 60730199821190890)))) (.seq (.seq (.w4 310820579198961462 65236144675167006 14851853087213530 4152540022771030) (.seq (.w4 122937926369218066 96060205713263406 193449521260858802 186131240591627710) (.w4 227892840597623982 58626172727790902 282674516032167310 123923045749823666))) (.seq (.w4 202034825874314694 123360160370859378 235389425899608434 119138679836710058) (.seq (.w4 288873007511997882 633784710660506 57633773155581958 143905866600618858) (.w4 137296015012465974 96901048753130470 72411291093239674 100701991756302354))))) (.seq (.seq (.seq (.w4 201890858570550574 122236193272829550 191480347376553382 186131240591627710) (.seq (.w4 73819787018175834 205973710218790658 299287750260365934 312513496449091546) (.w4 114215426557977106 58625081806096394 282672978491805690 196121471949021134))) (.seq (.w4 186274159892305514 144046290531323302 209602048081595706 57632007957977022) (.seq (.w4 53277723033010730 214276599283779198 60736002353863674 90707147411228530) (.w4 137291874691916418 132647241127763918 96060205713263406 122236193272829034)))) (.seq (.seq (.w4 191480347376553382 186131240591627710 73819787018175834 193448073755166466) (.seq (.w4 142222497206048478 299322990613308030 17244609403486969 49758151991957350) (.w4 51299662867792974 60166476762645762 227924381719527438 118994214292357738))) (.seq (.seq (.w4 46236652255904334 58620962976637126 56651230915005918 222723863781377614) (.w4 196121471854379726 184723586487752958 186274159892305514 191480347376553382)) (.seq (.w4 48208270075172286 73854249835761662 22307293492740473 38779704290903302) (.w4 50033291696734618 70375187219542 45952407056877170 6501705128810)))))))
def a26 : List (Nat × Nat) := [(1721,22198492335677275006254919975502189141504139231682693199102010),(2132,155187038351077966890761129679368824635399),(1463,20554663988584718004847925509626784362933535498244),(2172,1066720919005453935383118618988999851690209857303751041029),(852,52926815594067572740668487321470558974710357881152138981877784194316222324741),(2035,1165223297603880044305340038289150232520693010586016163686128730808165804882166567922191338484704133570117637),(2126,190085919595597847424557653050596800924577648884441116),(524,142239787301808190915594903555127920582394497195353631379481578207119969943233202500228115766947331940357),(1513,9545578066767819338015943061332616188454760201049263649260305890347324527515635674620229851864782553327570386954)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec2088410c7f78f2e1abc2a305438a8214fa29e453b8a6414c6297052c8a301458257448e891912282348447087410a61c9037886ba0cd416c82d505660a8014e8288850a0a06130022601f3032204cc0480089 else (if page < 2 then 0x287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a009400 else 0x28fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440)) else (if page < 5 then (if page < 4 then 0x297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a409480 else 0x29fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0) else (if page < 6 then 0x2a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a809500 else 0x2afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa09540))) else (if page < 10 then (if page < 8 then 0x2b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac09580 else (if page < 9 then 0x2bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c0 else 0x2c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b009600)) else (if page < 12 then (if page < 11 then 0x2cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b209640 else 0x2d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b409680) else (if page < 13 then 0x2dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c0 else 0x2e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b809700)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba09740 else (if page < 16 then 0x2f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc09780 else 0x2ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c0)) else (if page < 19 then (if page < 18 then 0x307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c009800 else 0x30fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840) else (if page < 20 then 0x317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c409880 else 0x31fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0))) else (if page < 24 then (if page < 22 then 0x327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c809900 else (if page < 23 then 0x32fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940 else 0x337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc09980)) else (if page < 26 then (if page < 25 then 0x33fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0 else 0x347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a00) else (if page < 27 then 0x34fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40 else 0x357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a80))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x35fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0 else (if page < 30 then 0x367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b00 else 0x36fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40)) else (if page < 33 then (if page < 32 then 0x377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b80 else 0x37fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0) else (if page < 34 then 0x387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c00 else 0x38fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40))) else (if page < 38 then (if page < 36 then 0x397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c80 else (if page < 37 then 0x3a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0 else 0x3a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d02)) else (if page < 40 then (if page < 39 then 0x3b0a7610ec19d823b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d43 else 0x3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5276a0ed39da43b467688ed09da03b3e7678ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec39d86) else (if page < 41 then 0x3c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be077bcef71ded3bd877a8ef49de83bce7798ef29de43bc47784ef01dde3bba7770eed9dda3bb2775ceeb1dd53ba8774cee89dd03b9e7738ee69dcc else 0x3ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1e9e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e13)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e55 else (if page < 44 then 0x3dbe7b68f6c9ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7aacf541ea73d4c7a94f521ea33d447a84f501e9f3d3a7a70f4d9e9a3d327a60f4b9e96 else 0x3e4c7c94f921f233e427c80f8f9f1e3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f103e1e7c38f859f0a3e127c20f839f063e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee0)) else (if page < 47 then (if page < 46 then 0x3ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f343e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f27 else 0x3f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f69) else (if page < 48 then 0x3fd47fa4ff39fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa9 else 0x405880ad01520294050809d01320254048808d01120214040807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89fef3fdc7fb4ff61feb))) else (if page < 52 then (if page < 50 then 0x40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a4092811d02320454088810d0212041408080fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d else (if page < 51 then 0x415e82b9056a0ac415682a9054a0a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f else 0x41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241da83b1075a0ea41d0839d07320e541c8838d07120e141be837906ea0dc41b6836906ca0d841ae835906aa0d141a0833d066a0cc41968329064a0c8418e8319062a0c34184830506020bf417c82f505e20bb417482e505c20b7416682c9058a0b0)) else (if page < 54 then (if page < 53 then 0x46b6a91d41ca88b518c871d1daa3ee48ce899d16827b55494a09109a2131426084bd097212d425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110421e8439086a10c42168429084a108420e8419082a1044206840908020fe else 0x52308db916ba88f48a691414a029b14ff2a43548aa7634f3a8b194782534434ea2991a7a3b3453ca5f5152a9a55190a6a93dd28f151ea8a21363a9d04b16a12d11ba3954710a60549d296a4eeca2b544229644438a8614d42a4b4f788a5d12aa8104f7c885d4a1a9a7517aa0d94de24b74f729d85442a219) else (if page < 55 then 0x4edca069251a81951a0a30d243a35347569e85157278f5242a4d92d229ea52548f21398288050569fed414a4fd434a8845462278b4b18a8a51e22a2447ba8b7925da421539691d94b0247a4d76a1614dd23a952968c850fa2768538e9ec910ea2b6548ca6fd3d4a97c518a9c5d3a0232b4e949c41239a90b else 0x2783474ca7a14c6a4ee542c9d454f7285345cc92e950f2929531c952d3cda6b7489293d5189a40b5360a3f941922765306a5d541328ea51ac9b1914825214e5ea34d3b6a9a0482e89b143b24f053f29dbd4452301506aa259506240450fca8d1258a861))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8602 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-8602)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 53, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3573) : wantedMask i=outRhs i := by
  by_cases he0_28 : i<1792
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1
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
