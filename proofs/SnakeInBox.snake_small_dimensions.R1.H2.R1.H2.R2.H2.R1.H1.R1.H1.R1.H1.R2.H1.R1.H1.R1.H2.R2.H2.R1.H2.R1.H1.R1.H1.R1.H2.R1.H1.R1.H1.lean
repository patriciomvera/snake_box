import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 46).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3500d203440cf03380c803140be02e40b502bc0ae02b40ab029c0a5028409f026809502500930248091024008f022c08a0224088021808001b40640184060017805d017005a016405701500480114043010803e00f403c00ec02e00b002b00a8025009001b006801900600160050013 else 0x614184060c182060416e05b016b059015c055c151053c14704f013604cc13204c413004bc12e04b412c04ac127049812504901230488121047c11e046c119046010d043010b042810904201070410103040810104000fb03e40f603a00e6038c0dd03700db03680d903600d703580d5) else (if page < 3 then 0x8702190860215084420b082020207fc1fc07ec1f907d81f507cc1ef07b81ed07ac1ea07a01e507881e107801ce072c1ca07241c8071c1c607101c207001bf06f81bd06ac1a606941a4068c1a0067c19e067419b0668198065c1960654194064c1920644190063c18e063418c062c189 else 0xc9c3260c903170c583140c4c3060b5c2d60b502d30b442d00b3c2b60ad42b40acc2ac0aac2aa0aa42a80a9c2a20a842a00a7c29e0a7429b0a602960a542940a4c28009e827509ac26709982650984260097425a0960257094c24f093824008f823a08e423808d023208c423008bc221)) else (if page < 6 then (if page < 5 then 0x10c843110c042f10b442c10ac41e106c416103440c102c40a10244080fec3da0f603d70f583d40f3c3ce0f343cc0f103c20f043c00ef43ba0ed43af0eb03ab0ea83a90e7839d0e6438a0e243880e1c3860de43780dd83750dcc3720da83640d883600d783410cf833d0cd83350cd0328 else 0x130c4c213044c012fc4be12f44bc12ec4ba12e44b812d84b512d04b312c84b012b84ac12ac4a612684981258494124c490123848d120c47e11f047b11e847911e047611d447411c846e11ac46911a0465118c458115c452113844c112c44911204451110442110443e10f443910d8434) else (if page < 7 then 0x15f457915e057715b05691598560157c55e1574550153c54d152c546150053f14f853d14f053b14e853914e05371468514144450f143850d143050b142850914205071418505141050313f44fc13e44f113b84ed13b04eb13a84e913a04e713984e4138c4e2135c4d6134c4d013384c9 else (if page < 8 then 0x1a286891a186851a1068319f067119a8669198065519506531948651193064b1928649183860d183060b181860118005ff17f85f717d85f417c85ee17b05ea17a45e8177c5de17645d517445c9170c5c216d85b516d05b316c85b116a85a81664591164058f16285851610582160457f else 0x1d907611d7c75e1d687591d607481d107431d0873f1ce07241c8471e1c6c7181c587151c507131c487111c3870c1c2c7091c207071c146f51bcc6f21bc46f01bbc6ee1bb46e91b9c6e61b906d41b306cb1afc6be1af46bb1ae46b81adc6b31ac46ac1aac6aa1a746981a586951a50691)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2088821208081f206c819206081720548122044810203880d202c7f21fc47f01fb87ed1fac7ea1f947d71f547d31f307ca1f247c81f187c51f107c31f007be1ef47bc1eec7ba1ee47b31eb07961e547941e4078f1e3878a1e247881e107831e087811e0077f1df87791de07771dbc765 else 0x2448904240890124008fb23e88f923e08ed23b08eb23a88e923a08d823488ce23348cb22f88bd22f08bb22dc8b622b48ac22ac8aa22a48a822388872214884220c882220487521d087321c887121c086f2180854214c8512140848211c846211482b20a882920a082720988252090823) else (if page < 12 then 0x27b49ec27a49e427889e0277c9de27749dc276c9d727589d427389cd27249c326f49b626c89b026b49ab26a89a5267897d25f097b25cc97225c49702598965258495d25649572544950253c94e253493d24bc92e24b492c24ac92a247891d247091b2468919246091724589152450913 else 0x29fca7e29f4a7c29eca7929e0a7729d8a7329c8a7129c0a6f29b8a6d29b0a6b29a8a6929a0a672998a64298ca612980a5f2970a5b2968a592960a472910a4128f8a3428cca3228c4a3028bca2e28aca2a28a4a282884a1d2848a112840a0f2838a0d2830a0a2820a0728089f927d49ee)) else (if page < 15 then (if page < 14 then 0x3580d5e3548d4d351cd4234f4d383498d1333d8cf533cccf133bcce43384cd432f4cab328cc673194c63317cc5b30d4c223034bf72f74bc32eb4b932dc4b4f2c88b212c80b1f2c74b1b2c38b092c0cafd2bd8af12b7cacc2b0cabb2a9ca8f2a38a8d2a30a8b2a28a862a14a842a0ca82 else 0x3fbcfd03f3cfcd3f2cfc93ef8fa43e8cfa13e7cf9d3e40f703dbcf6e3db4f6b3d6cf353cd0f333cc8f303cb8f233c78f193c50ef93be0ef63bd0ef23b9ced53a6ce993a5ce953a4ce8f39a4e5538fce283838df23734dcc372cdca3720dc636ecdb636c4da63684d8f3594d64358cd62) else (if page < 16 then 0x44991244465117443510b44190fe43f50f343c90f143b90e743990e4438d0e243710d9435d0cf43350c643150c343050bd42e90b842d10b342c10ae42b50ab42a90a942a10a742990a542890a14281058415d0564155053414504f413904d4131044410d04240fcff63fd4ff43fccff1 else (if page < 17 then 0x487d2144845210483d208480520047f91fc47d91f047b91ec47851df47751d347451cf471d1c5470d1b946dd1b546a91a946a11a5468119b4665197463918d462d189461517f45f917d45ed17545c116e45b1163458916045791584551152454514f4525145450d13b44d913444cd12d else 0x4ced3394ce13354cc132c4cad3294c953224c8131f4c753184c593124c2d3084c152ff4be92f44ba92e94b8d2dd4b612d64b492c84b152c14ae52b64ac92a74a912a24a692994a5528d4a252874a1527849d927449a1266499125849552534945246490d242490523a48e5238488d221))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x50914235089421508141f507141a506540e5031409502140750193fe4ff53fb4fd93f54fd13f34fc13ef4fb93ed4fa93e94fa13e74ee93b64ec53af4ead3a84e9139c4e513934e3538a4e213824dfd37d4ded3734dc93714dbd36a4d9d3654d8d3624d713564d513524d213464d1533f else 0x52b94ad52b14aa52a54a852954a4528549b5261495523948d523148b5209481520147f51f947c51dd47651d547451cd47251c547051bd46e5199465518945d517145b5169459515d45551514535149451513544b512944450ed43a50e543850dd43550c543050b942d50a14275099425) else (if page < 21 then 0x54c953054b952b54a552854915225485520547d51e547551c546d51a5465518545d516545550c542d50a5425508541d50653fd4fc53ed4f353c94f153c14ef53b94ed53b14eb53a94e953a14e653954e353854dd53614d753594d553514d353494cd53314cb53294bb52d14b352c94af else 0x58f563c58ed63458c562b5895623588561a583560c581960458055fc57d95f357c55f057915dc57415cf571d5c657155c4570d5bf56e15ae56b55ac56ad5aa56955a0567d59e565958e563558c562d58555f957c55ed57a55e157755d157355c556d55ad568558d561557953954dd536)) else (if page < 24 then (if page < 23 then 0x5df977d5df177b5ddd7765db97605d797565d317485d117415d0173d5ce97375ccd7315c3d7065c0d6ff5bf96fb5be96ef5b916e25b596d35b196c35b096bb5ad16a55a8d6a25a8569f5a6d6965a5168f5a0d67659cd6685991662598566059756585951650593964d5931641590163f else 0x6155854614984d612584560e983960d583460b182b60a98206071819605580f602d808601d806600d7fe5fe97f55fd17f05fad7ea5fa17e45f8d7e25f797dd5f717db5f497d15f417cf5f357ca5ef57a35e897a05e7d79d5e6d7985e5578f5e3978c5e297895e217875e157825e0577f) else (if page < 25 then 0x65359476515944650d942650593d64e993964e193564d193364c993064ad92a649d926649191e64699186459914644590c6425907640d90164018ff63dd8f663d58f463c98f163b98ed63b18ea63a58de63718db63558d463498cf63358cb63298b462b5893624988261b5862617d856 else (if page < 26 then 0x6abdaa86a99a9d6a51a936a2da8a6a21a876a19a7969d1a62697da5e6975a5568e5a3868a59f067b59e867999e167799d667319cb67099c166f19b266c19ae66b59ac66899926645990663198b6621987660997d65e197765d997565d197365c597065b996c65ad968658595b6555953 else 0x6f2dbca6f1dbaf6eadba96ea1b996e49b916e3db8b6e0db706dbdb6e6db1b686d75b556d4db426cd1b2f6cb9b2c6cadb2a6ca1b256c8db1f6c79b1b6c5db156c41b0f6c39b0c6c2db026c01aff6bf1afa6be1af66bd5af46bc9aef6bb5aeb6ba1ae56b7dad06b3dacc6b21ac66b09abd)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x7439d08741dd037401cfe73f1cfb73e9cf973c9cf173bdcee73a1ce77399ce27375cdc7365cd87359ccc72f1cba72d1cb372c1cae72b5cac72adcaa72a5ca87241c8f7239c8a71c9c7171adc697159c557151c4d712dc48710dc4270f1c3370c1c2f7039c006fcdbf26f9dbdf6f79bd6 else 0x7939e497915e44790de4178fde3978dde3678c9e3078ade297885e1b7865e167851e137831e0b7821e05780de0077e9df677c5dd77759dd57741dcf771ddc076f9dba76e5db776d1daf76b9da77699da57691d8e75f1d7675bdd6e7595d5d756dd597561d4a74c1d28749dd247445d10) else (if page < 30 then 0x7e0df817dfdf7d7df1f797da9f5c7d4df4f7d31f4b7d29f487d19f427d05f3c7ce1f307cb5f267c59f0a7bf9efc7bd1ee47b85ede7b39ec97b09ebe7af5ebb7ae9eb97ad5ea27a81e9a7a61e967a49e8c7a21e877a19e847a05e8079fde7979d9e6e79ade67798de617981e5e7959e51 else 0x818a0608166053813a04c812a049811e0468112043810a03d80f203b80ea03880da03580c202e80b602b80aa028809e0268096020807e01e806a011804200e803200b7ff5ffc7fbdfe97f91fdd7f49fc27efdfbe7ee1fb17e91fa17e75f9c7e6df987e59f957e51f917e35f8b7e29f89)) else (if page < 33 then (if page < 32 then 0x862a189860e18285da17185be16d85a61678592156854e14f853214b851214284de12f84a6122846a117845a110843e10e841a10283e60f7839e0e683960e3837e0de83760dc836a0d9834e0d2833e0ce832a0c683020be82e60b482ce0b282be0aa82a6099824608f821608481fa07a else 0x88a222688962228886220887e21e887621c8862217885a214884a210883a20c882a209880620087fe1fe87f61fb87da1f587d21f387ca1f187ba1ed87b21eb87aa1e9879a1e587921e3878a1e187821de87761dc873a1c687121be86f61b586d21b286c21ae86b61aa868e1a1866a195) else (if page < 34 then 0x8c2e3058c063008bfe2fe8bf62fc8bee2fa8be62f88bce2f28bc62f08bba2ed8bae2e98ba22e68b962e48b8a2e18b7e2de8b762dc8b6e2da8b622d78ade29d8a0227689d626189822568952250893a24c892e248890e242890624088fe23b88ea23888da23488c222e88b622b88aa229 else (if page < 35 then 0x8dbe36e8db636b8daa3698da23678d963648d8e3628d8635f8d7a35d8d7235b8d663578d5a3558d523538d4a3518d4234f8d3634b8d2a3488d1e3468d063408cfa33d8cf233a8cde3318cb632c8ca23278c9a3258c923238c8a3208c7e31d8c723198c563148c4e3118c3e30e8c3630c else 0x8fd23c08e3e38e8e3638c8e2e38a8e263888e1e3868e163848e0e3808dfe37e8df637b8dea3798dd63748dce3728dc6370))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2268 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 28, refAt (2240+i.val)<9205 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2268) : refAt i<9205 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4151, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2268) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4151, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 181626833400570733 33853298670277326 75648694874637578 102670628478194586) (.w4 211467583233263802 319126010921029298 217941202849043318 207808644856220918)) (.seq (.w4 278593356461711590 493279297077854 167270089221145802 246054054087037994) (.w4 208084042399290734 113645803369991386 46655742534164110 167693907952079590))) (.seq (.seq (.w4 207808644744417954 21325227748172006 43136055234597518 181626833400566566) (.w4 78607897276945102 135745347004729774 60167657895568246 184446050022793838)) (.seq (.w4 319272731344442178 175434628892661522 278593356653207930 21322105451121910) (.w4 172475108387390090 169383110046715146 82409201924612975 118997096251465742)))) (.seq (.seq (.seq (.w4 316317012045141202 217937354566473638 319444263693258102 78743773907455457) (.w4 184446050035502390 29063822798689410 57917009141501206 52707991384164014)) (.seq (.w4 126602834779505818 58477970749590902 43276792702240118 178529088289572042) (.w4 217941202849043318 116746941613149370 169382671973421794 194149218530141039))) (.seq (.seq (.w4 121392365154928818 278171268547807426 122380860490457530 59048505493230810) (.w4 123081408267617754 177264160293588342 175298280764805998 311390895061668734)) (.seq (.w4 116750248585271346 319167173916959566 112945869550984497 87759112095343462) (.seq (.w4 313917869146310614 116324922217924278 59744904374717802 184161504240542358) (.w4 169382684845216402 117450882241990154 211459895242986866 310116891754825642)))))) (.seq (.seq (.seq (.seq (.w4 175435930155027878 124489865573212619 4718698046888506 87756745436235966) (.w4 37656858178947030 184442111631363434 5849893805167746 67486007265918990)) (.seq (.w4 117447253007209254 137717527395246702 175298280699399690 217941503614194554) (.w4 170084817612246202 167272052029727566 169382693435282074 69598584898036586))) (.seq (.seq (.w4 207385989948968098 318844802137398326 311528145103164314 126035538383804326) (.w4 211459895242986450 175438743251388362 12315838048831918 117450697555116046)) (.seq (.w4 217937350214227314 69635041526092434 78605909514846841 207801025601408190) (.seq (.w4 43136055233151626 172476173608094126 299141115705495298 136873102556988542) (.w4 319125998027083566 167271622520279758 175434628913762958 114637335312277882))))) (.seq (.seq (.seq (.w4 181631433309888238 74383041881875307 319162784467586454 307304010298892309) (.w4 60167885529883502 186128122311542438 87894124319542538 174871738955796302)) (.seq (.w4 181766681834491302 121810544847790103 84345490217044418 77901805485492606) (.w4 114350427122762858 116750837170241542 301987755582620798 2752732641043169))) (.seq (.seq (.w4 198793478308005819 85500599118796838 114356117816149670 78891911387088826) (.w4 111961862563366878 40465736769538498 121245636162293158 315607522049983646)) (.seq (.w4 175012403441636574 304383737583832918 78604135955503393 5955783005899202) (.seq (.w4 11335417285641598 315326059985830622 118718125219185086 307305578010190282) (.w4 170084817555757606 175152011282945066 9503532155604350 121386210520932374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174872061090407178 304385550019400558 169524375714464741 41597215835882978) (.w4 187819914432941434 40462318081611662 121249089395298134 175012476444020134)) (.seq (.w4 116748397475996474 111962219106079458 319267005176449474 492957040189670) (.w4 313775546802178102 317579779790148390 317296251743707686 175575370563261810))) (.seq (.seq (.w4 111962214750689330 304385172089407938 85498400261481325 91551052638388238) (.w4 178529088302289702 173464364067000978 212324058306071 302804460809290758)) (.seq (.w4 315330891834786754 113786738338106670 41588209407172922 187819914432944646) (.w4 174871674553571214 304350159525319490 116043417283921022 111962214750689330)))) (.seq (.seq (.seq (.w4 169382684844952002 125045956584579531 73959953165389286 313781151668178098) (.w4 184723582181641718 117448593267434306 304348518862627642 217937358853313398)) (.seq (.w4 111962214750686394 169382684844952002 313917950750663115 111399612693417030) (.w4 60170913588257490 310124738691146562 304348570340103538 217937358853313398))) (.seq (.seq (.w4 111960286310370490 218860005722562 135179665413832978 40465612338828070) (.w4 122656567372223858 167271622521594314 175294084698939414 301533610165343098)) (.seq (.w4 116750248681480850 25829346278482766 116324922399466342 207099107568454414) (.seq (.w4 35401042607412734 35678170961215658 56224633040995346 170227234445133358) (.w4 40465972988022006 267089918034904538 78603160999628329 292946853808248994)))))) (.seq (.seq (.seq (.seq (.w4 265643080873869318 116045341485372114 40465972988024882 193728737037585914) (.w4 59040984939040154 317191321464540962 220080857484841 267051082939570030)) (.seq (.w4 116745485540204646 59040984947557502 267089918034906914 35117535955458121) (.w4 267056666429170486 187116205397052762 116042266267820830 117450882318930658))) (.seq (.seq (.w4 59605373668234626 60167417377396602 116748397461709422 136306059260007290) (.w4 249993114628591390 317187395715794082 131662598565468777 99575237066956934)) (.seq (.w4 317155823462326954 187256951412688550 213015841620432070 40467218478208114) (.seq (.w4 75652312179740154 70164091189005078 217935739776075438 59040984993697014) (.w4 131630808157589282 129270885673409542 211473728184091 115759245108252414))))) (.seq (.seq (.seq (.w4 184723582281914670 167834624035722774 59047526221025950 170225490543576538) (.w4 193728736998133242 122521447629785258 175432842113258358 117032204728966567)) (.seq (.w4 167693886471476206 53275030182367886 184440685441122578 307169251465041026) (.w4 118434013179349886 60167657935019430 136169432295083274 318985256252935674))) (.seq (.seq (.w4 175298246333895394 301533610165343098 278593356653208210 296048095069512527) (.w4 49189176199815130 181489166704902794 222439638985708586 493279438507794)) (.seq (.w4 319022244553760190 131522848625991021 58202258496787502 9077686113215138) (.seq (.w4 119278962131668550 179549392133100314 119527384262974885 9365775559884870) (.w4 53023027198367254 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2268,90674048666047115214168069),(2267,8965456465265845327093977789825082),(2145,17226527045759833478068990248765012753802801489220586324166946797080651951037140964482265648042434564),(494,846022853351555414832077742135610588405055019551473885188),(2240,12857067688114500487719915638406468176607710778663420044722310),(2053,7040630610788114560579333657595530444376682701450265898663147905915355140),(2162,12806832464077829314383997106083753102678461508792640128745477),(2253,345747988821687570456805550148941162618892),(1990,154165771615294489528680333661156497279816299001913349),(2259,2810220603476102638402251072166446177481982016),(2266,470624287080790332356622735285905550093647630856000044766349060227451938108841995),(1897,1667504823221624380938760777130691041271610552751176810507),(1275,7012868591307341881577665676562534967054348126616843621972355714021302276),(1413,1667504823221624380938760777212395386354218027476087734283),(376,533767584807799398460410468334647597679082619206137986974194586988226740111544372198398582788)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 220840787379681 267901881722798094 116324922391860206 316317012094683094) (.w4 117452321255136198 116043412988957650 181484416580786226 109566451988763690)) (.seq (.w4 137857989864654510 70863732982192399 289713957880958070 255483461460891622) (.w4 132367256416355374 267192207118992867 87190398163555710 52987748138256279))) (.seq (.seq (.w4 302659844081423158 3588954235404734 181766114820692858 119135432801026875) (.w4 168427943680868606 105766810291345853 245097366154056650 107314969940921462)) (.seq (.w4 113788413418181579 170785829032498122 114351548137413158 179520401047488406) (.w4 87190196302844822 86345724302793022 116043417284055926 118298361053389178)))) (.seq (.seq (.seq (.w4 78041705568603254 64108981917124994 59605519682569902 265646216362657434) (.w4 210195468850795566 296041781619658170 131523059198395694 267893824171216562)) (.seq (.w4 123885062278419494 290271286754875222 46654750376657294 168431731803885286) (.w4 9365831202183581 112942721318458034 245244649196554678 117028657079327482))) (.seq (.seq (.w4 94507386172414766 78042362637521782 60167559140281386 178812719359133354) (.w4 184156852552928066 22870217681343358 181489166704903806 264516115838997546)) (.seq (.w4 123645346148811579 4855930869454486 119558113456495482 53028395798302386) (.seq (.w4 222443397902176017 135461638844619871 46654964983995174 135744973522013814) (.w4 52995462098262142 116324917974075582 97327388551223586 112950675661068302)))))) (.seq (.seq (.seq (.seq (.w4 112241688327168546 100137104608662570 60026374951733022 101408011283404146) (.w4 137857989865178814 53028395935535998 3590083714154893 175296983631203878)) (.seq (.w4 231451177052183647 119135433027027046 246363263862805550 99434263355397754) (.w4 175434628700113670 134869849097311102 296041747105644742 255515642479050870))) (.seq (.seq (.w4 267052856701159890 86772223093183430 87756109900483434 52991197048670646) (.w4 46100553549153082 12314708493534354 265642024317027702 114634225629207998)) (.seq (.w4 181627267187412258 75929698237092910 100138066669537810 60026374951733022) (.seq (.w4 59463407837972458 187679181125522346 217940502816166874 184156852552928066) (.w4 256679196518977358 22588484992836257 2887272458030610 119280461064111150))))) (.seq (.seq (.seq (.w4 318985440919491478 227364073337457686 175291176808948194 217941202849174394) (.w4 90708736591601390 100138066676615338 104640154451773214 168679499813947038)) (.seq (.w4 210195206909301438 14009601365970534 774084117464714 31458765015024538) (.w4 313775237539499146 34417731283655482 178107159362470146 70868723696078078))) (.seq (.seq (.w4 109566516348521086 60026374951734046 101406817291146610 168960712798701246) (.w4 175292482500104894 129691401822044987 231443287194147622 774084108944770)) (.seq (.w4 78743331278622274 226377038378631250 216668333519212102 307444490293282774) (.seq (.w4 119278962170860218 30891889461071287 247777193844736422 242991809901428846) (.w4 77619402931899922 119276170399911130 46663997305062202 256639966281404014))))))) (.seq (.seq (.seq (.seq (.seq (.w4 90708736588190582 64108981917124778 193164034627274830 217940502816166874) (.w4 184156852552928066 256679196518977358 247486982802839121 181766114903917614)) (.seq (.w4 240733279984719443 117030164417158490 96337398616493370 116045208227741950) (.w4 175995817733459154 2747991023360318 175295192787654226 4151865539073619))) (.seq (.seq (.w4 89444783669450322 114352681835497434 176416527026031806 87192352368305002) (.w4 175291176808945982 217941202849174394 317999780285456110 85641143308067474)) (.seq (.w4 64108874534161450 59605519682569902 60730741002929818 59744891376961210) (.seq (.w4 201084426876425330 2744984474163713 116043408653230814 34973735238865686) (.w4 117587806025883026 2747209382170138 9359659521608838 181484532597985986))))) (.seq (.seq (.seq (.w4 36526637575771178 89581956230451907 15555020810030530 314057081820357354) (.w4 265645550634471066 314093297135457058 305477133064015529 311981246921641402)) (.seq (.w4 311946019507348201 172341161260679610 33005064097469486 20205349492294914) (.w4 112946990805877002 177970115541541590 70868723696079814 112241688327162494))) (.seq (.seq (.w4 100138066669537810 60026374951733846 101406817291146610 137857989865178814) (.w4 172341161285194622 8943978567275566 175296983623474042 49469688084663522)) (.seq (.w4 116328379649825018 2465734394842426 314055991098412166 314096436695339894) (.seq (.w4 314055831969795385 178108735633427618 102811383321664430 313776599069170426) (.w4 301535418452877858 177121554441772782 118152438555317474 314759420731661714)))))) (.seq (.seq (.seq (.seq (.w4 45106448788160690 118294001581102614 46518999258043430 2748028709209102) (.w4 9368123612561478 2466447432032523 83391030443610998 123922886843632126)) (.seq (.w4 45106968475673330 172337197109546326 83393139211468870 249319207375276990) (.w4 255793913431917482 9359659558305798 114771497100971726 116324917972375842))) (.seq (.seq (.w4 99293332715412218 70582528524094158 36527513746350814 171916101256813950) (.w4 211885745639857278 95774955559916914 93100131419097066 78042281018328862)) (.seq (.w4 59604179667585554 60026353463658158 175434628825551986 217941202793730942) (.seq (.w4 311391397569306350 272932062475260974 242426789940500186 97885987877754026) (.w4 85500410115722130 59885646039156414 90567346242259482 114636033720652782))))) (.seq (.seq (.seq (.w4 104256712765543278 250163679529733153 175575366302635178 289996133009165602) (.w4 264657639493795854 248894293258739134 297448688241545926 8937309438418222)) (.seq (.w4 181627267190951290 198370913781747070 181766681724650542 77337498380050695) (.w4 172371737220940510 114633083073267861 16537485071452590 271134291155944374))) (.seq (.seq (.w4 59188924062468606 60167340234313122 201047219567135250 170647638569975842) (.w4 270708711337693942 121532157852194306 37653331972654382 181766681831866470)) (.seq (.w4 257481573736551107 85500783757822322 78181502345479862 175010492078819490) (.seq (.w4 86345973289784170 314093043668945326 5840655184892609 492591946859894) (.w4 181489166951587166 4803 0 0))))))))
def a1 : List (Nat × Nat) := [(1275,1109270748059695482318378639424),(2266,2746553809789822193096749561033060993498439244854483566726),(485,330782948829228620665912147385817136109973700573479046),(1266,13805110474699864416037435999417912874500586711271822684243125188560683072),(1897,889390003544226015106899660783578324717356761288750704584366054265585436501737536),(17,60452637309250745527279627),(2114,1739645979131955905242204903092582737093165067),(1603,856077048255603959777494520563444322067663996346633489018736699744260),(740,23204159863604158910477268777419305808862387421248),(1823,2854839791381056123302444331437988687302115462),(2113,98740619359696867176959578543169239617432748028784896464660865028),(1224,4794984199731946724337458523542885834575716369),(1428,129968307128049266192654502),(2231,8742345004842946993945055482503232),(1200,1972552169821327344966991320234285788751971188158449181858802651948522017061738965581771391029427376272678916)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168994248016073409 49618092923623413 211134189739310 181627267088056498) (.w4 60730293426423086 271133316169402234 4996668420197746 33428879616579074)) (.seq (.w4 36522754783650546 172339189965329090 187823255689306846 3596637992195298) (.w4 104219733116781614 278596509036644782 137861872563719458 121532157856781158))) (.seq (.seq (.w4 138143046951439786 63129565146485806 242428653886966206 100140072412580034) (.w4 121773716381436646 198378567529994254 116040827273809198 123078642436345122)) (.seq (.w4 181766681730028406 95492947895820551 121112574016949666 7529874656264394) (.w4 492591960622718 181627267332382070 34411739797722158 7568396061050022)))) (.seq (.seq (.seq (.w4 44409543136188833 15410765712916506 171912265821520302 95492947895813359) (.w4 13730750606413170 305472524623348974 7530570189833714 121386210440053926)) (.seq (.w4 9362798967983486 70301560224514263 78885288784631102 87753292282398686) (.w4 109290135329218567 216668127190256634 118718125463899526 192604980160176134))) (.seq (.seq (.w4 94930680967926954 9368120445045294 121531036862582166 175295428891710390) (.w4 278596509237054690 181771969122208886 219117630492494 113793322414185874)) (.seq (.w4 114351612488912354 2606965801292694 227363497941730014 125187144799161322) (.seq (.w4 305192875073278938 86345110005423046 278596509119746938 311391397569301794) (.w4 85641143308062174 60167232722766890 59463407846229674 184156852552928066)))))) (.seq (.seq (.seq (.seq (.w4 266390083215232374 113788413537095129 175575473732521226 121249553307867186) (.w4 269415038345481694 16365890217247182 44404041479159830 267899055436800122)) (.seq (.w4 117591327629575370 300266873979079242 177970115431825962 94507386172412870) (.w4 181484416578686094 301535418299388970 300299893540061302 296050152274593005))) (.seq (.seq (.w4 118154557004123298 102811383321664430 307444533199440030 41878566368256726) (.w4 124772427052548374 126597182663630574 109566516328466542 74804816241429278)) (.seq (.w4 95774036282640046 125754565865571998 193167934576727198 301535418295981010) (.w4 230044351012247602 42855916217769254 25825923966376866 125189442638389850)))) (.seq (.seq (.seq (.w4 244819473382575414 300266899657918910 266349534519038930 90707692874042178) (.w4 60026387823003326 126598990987724078 137859256937024990 278596509237056374)) (.seq (.w4 181631231633853558 313918843121013806 227365000903855430 60168766039723050) (.w4 101126021036312718 212026483135288442 118293357416485750 87189509155000990))) (.seq (.seq (.w4 175575825722312870 119566076400672147 109571073313800822 114780997439392946) (.w4 184164738326136490 266351437109466706 167692142721962870 63967849270153894)) (.seq (.w4 190349280593512614 266386239259219314 257488540064096733 211888417050396630) (.seq (.w4 59886565203448814 175575366284940578 112244798001056994 278592519012027602) (.w4 114349884920406674 121811742924808918 314060964639604878 187815327406296442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104223942110549218 87195002426823490 278596509237056374 167557482798320758) (.w4 224128034512507550 39054672367386794 181487878371876094 202452915021192595)) (.seq (.w4 108723032010199974 118295212802640370 26389126460705934 16118331628127050) (.w4 86630240115953182 245237742993083606 109566417690499834 184160438849963694))) (.seq (.seq (.w4 313643145964624694 113085456030042306 167832880359607522 175295832479568550) (.w4 95915362198164394 193168011766729498 16158828919724082 221037337492131557)) (.seq (.w4 267052053582383066 247775956855886790 242986411199891642 75931218669406186) (.w4 100847986092213918 178812616271792954 114637335185528714 167834568126832366)))) (.seq (.seq (.seq (.w4 12318140259179874 39336383582109710 169244799095078918 95915362198164394) (.w4 175575825722313498 275919940351533434 113788417762205990 247775956949999014)) (.seq (.w4 77619394245888418 175298117662481146 264661968756739190 492957129051362) (.w4 212306683692114 177123294036558922 99996912581019814 301535426950268582))) (.seq (.seq (.w4 244813351951111394 22272200582701434 120123094916727342 116326442687463566) (.w4 97326585392339706 16123283672598974 74804150718762122 60167095261269034)) (.seq (.w4 185990210882176666 99997157507145266 59885753430379022 175575366284940578) (.seq (.w4 311385118482044978 264661973051839130 317999965139700962 38632447204723978) (.w4 39054672367386794 38913930577772894 16295902795078910 104500636780011389)))))) (.seq (.seq (.seq (.seq (.w4 121812043626257050 33011799502163342 295901043968639906 118293400202191318) (.w4 177541761156320374 122377991477071274 104359232671683446 63126688612943822)) (.seq (.w4 78892392504953278 175010565183965822 244961158974247786 90566401365707810) (.w4 249712146399303694 283660125098410542 295904192364350842 173464372613158798))) (.seq (.seq (.w4 175296669987312558 278596509246231422 301533610248311462 224128034652228898) (.w4 634020960731142 494365779625046 38773188826301522 181487878371876094)) (.seq (.w4 113789762147229075 295940858485481178 302659471359154597 295904376821324950) (.seq (.w4 87192352377734190 278599060330320758 21858526465821814 125189524249707054) (.w4 60168620134701374 245099956101383850 70863733008177898 238905311979047550))))) (.seq (.seq (.seq (.w4 99996912581022634 121251241238005414 301535426975961974 83671169589546250) (.w4 25969887091427746 270852768927777502 118998651250745050 45106964186438807)) (.seq (.w4 124770395645739742 125751872976526486 190349280593518810 23018707684627826) (.w4 39055831987716102 169243669725908234 175295428882797222 278596509237056382))) (.seq (.seq (.w4 181490494145498230 104224058143971599 137855795243714526 250162721752128915) (.w4 118295212819292782 25828818793308379 21186238531829814 35114014239948862)) (.seq (.w4 262828391227655202 9505834255450214 118713495247979530 295904278085963606) (.seq (.w4 116043408638287250 278593356653207930 116747293831007350 172757389991842530) (.w4 235525193950625910 119278687247080830 181768008974275446 270745167257307815))))))))
def a2 : List (Nat × Nat) := [(140,50059263617626782621061743197433057834608036462596),(315,214780272473661559713244097574873111189424846747746318),(2049,314458295751000203704169702785834188587012),(1200,713258427573546791759737915234999072849934),(1615,1712150805401414333350634414919167519211392629732053173625666537660480),(115,856077048255603959779686839935288896428452578024989280532919954415621),(2015,23204159866327913612742962742494155378825765429407),(1829,22498702084395605684992147790828615005507467887582675948765189),(1603,1557195079395758438799920478327387715802400833835062853696),(2102,348491185471295568145987194189656670486666),(1892,856082396898698122334413745224650280598939936019764383882582606192644),(681,10295587151437040173829432349379193742945781189604619638145028),(1923,1471349881531066199499637478024586888551215682783165923332)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129130788329168397 37084356133821967 46663322908819894 181766389786811774) (.w4 215685373153871006 5699879036978154 25826336285720714 95912716677874730)) (.seq (.w4 170084796041199878 36380750542178983 127015877693348730 95916234122661394) (.w4 75649949945895778 316317012094683094 178529088371492510 175434628796585850))) (.seq (.seq (.w4 116747293645543474 193310337515622222 59604153918229274 106010662424217706) (.w4 121108356177664858 289850611776423570 259027358069229178 62419367520701618)) (.seq (.w4 175573510774917538 34411739797720182 121386210521976234 19494264994763638) (.w4 172757558434661290 121532363958196774 175292246159723926 273631154342924118)))) (.seq (.seq (.seq (.w4 35114009816670694 20197184799055918 4151904152785686 187682243370353618) (.w4 106332852771165538 60167460348168842 137855911118045746 138137600882840494)) (.seq (.w4 75123983905395758 20234718374993965 90851728883911217 20204486287365074) (.w4 2181892990635398 37226205984129042 198370638743929886 36380930720075054))) (.seq (.seq (.w4 122372669945218550 270713968477409110 301535418311450002 181770968301642386) (.w4 316280450164264182 313918856047862482 313918842919685462 229057789259222342)) (.seq (.w4 270577328379204506 175435732478789734 172475108387389790 169383110046715146) (.seq (.w4 193167651185819918 217935426063376602 188947638403175286 188980891215792314) (.w4 113786734156909873 120686044870154606 120965295307687570 59605373761037018)))))) (.seq (.seq (.seq (.seq (.w4 492957182269306 193165787078526154 169383110046715126 95495851416658415) (.w4 114352243797992150 215547084941623750 305615091771704030 75089087353918714)) (.seq (.w4 118295208598634766 295905695466721946 104641369966972022 78045390536903710) (.w4 175438743251389158 43136055234592934 181626833400566566 193167651185824462))) (.seq (.seq (.w4 270534929632791798 75085604045395382 60167383018706798 193171667003708370) (.w4 116745172030133114 98170297491163223 44411522272168734 273812176349135826)) (.seq (.w4 92573624252435026 98026712393784041 122096460606507747 58477970676581978) (.seq (.w4 492600650957710 251710314371286674 181627267193049894 123076357506142866) (.w4 44263716077733279 45106964206912110 121809303388488710 107878619952651058))))) (.seq (.seq (.seq (.w4 241018826562537126 305613292147509898 112244797938533330 177263992783178998) (.w4 9641782863663938 175292297809430006 91837050333207047 194149510578636974)) (.seq (.w4 234401755123615490 114636033720650642 174871622993777518 122796007766789011) (.w4 172481014186967990 167553084624933930 22560337008464550 44121879097968246))) (.seq (.seq (.w4 90005229646578946 121670167960029546 78746114451506846 191338523211794370) (.w4 262971443873387918 187820313731468678 256644394401731810 114637335129819542)) (.seq (.w4 167693830689721462 177264207533118118 46659822639452994 121388761684313134) (.seq (.w4 91836890464883574 283659180347819702 307411119364577294 78182477420893538) (.w4 59885646053182086 112947759377745870 172336771809353010 313918672267584222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46657657923634222 177264160293588394 167693886438445934 175296670127952538) (.w4 278596509246235002 225677753154478926 25832856078294419 70587446224293338)) (.seq (.w4 311522741862993058 137860476837370406 170086801796828386 117449297399057886) (.w4 75649825502989814 37652632008722078 193167651185823030 175295192616340726))) (.seq (.seq (.w4 87755792098558243 10211325664626646 90425943015102318 178527322953424398) (.w4 193168656244875482 225676125501197686 217941202849043318 311391397569306350)) (.seq (.w4 227364941047830799 242427803543477122 78883965960657706 112246648939153374) (.w4 217939291594498706 100138066669537810 95773692685387722 137857989864130206)))) (.seq (.seq (.seq (.w4 19818003616697758 211795757439637 226661214916512958 177124599527050914) (.w4 135181018573119970 289717274510557630 114637335130345006 64109269657651370)) (.seq (.w4 137857989864654510 3592652326768030 129413667740388702 9368209788998518) (.w4 193167586740080386 239754259373034246 247496028061374478 100137624233643358))) (.seq (.seq (.w4 60167121044835370 265647629291292338 217935542082146126 317999780285456110) (.w4 129411863776010898 175295428854091262 51018178139627898 82687258007375574)) (.seq (.w4 134481780687964466 229198449586012358 90144519620070858 15698807800930234) (.seq (.w4 129413659007585466 167975314256761498 87189509106111178 301535418350243166) (.w4 215260327333234091 90566130801254874 8374733144785662 59883983847358994)))))) (.seq (.seq (.seq (.seq (.w4 190347472328130582 295901761156482138 117448958133602734 169243669497847038) (.w4 217935542082273842 311391397569306350 225676408835216422 314161863178654582)) (.seq (.w4 263250479156625414 127726797644697250 113788413422277530 260441910119432294) (.w4 181625270051478910 112247177258011914 175435732478789734 178533765460466554))) (.seq (.seq (.w4 129414771413816690 289823181048845174 16294261974564974 70582528504438281) (.w4 43136055227253198 211045370856674086 69033879088467294 117447270256942606)) (.seq (.w4 193171667003708370 136867810977190626 225676305762291198 217941202849043318) (.seq (.w4 311391397569306350 70727710238282794 176422685941371850 175291176939883542) (.w4 112241757046903674 105490011404209054 99293332593380378 9474104180280610))))) (.seq (.seq (.seq (.w4 70586428263438474 196965617789242530 104645883900533498 110692648181106766) (.w4 99997380704143006 5981719137290766 494408812006194 97182493608574994)) (.seq (.w4 117446625922192674 224132527135071470 118436134921506018 307727683143275162) (.w4 317302239004923042 175434637311150530 301536719817610102 119566076400664847))) (.seq (.seq (.w4 195555438022692326 211035878928878054 114773820599503890 109144028966356170) (.w4 60170539826088074 102530419511068318 310124085869087702 9503343319259002)) (.seq (.w4 167272047675772090 307727687438504606 317302239003481218 175434637311150530) (.seq (.w4 301536719817610102 296605813760360719 26953365850628890 18647972783653982) (.w4 775883700109802 26050566 0 0))))))))
def a3 : List (Nat × Nat) := [(681,470633333890012925081367778564833958290617847046900507556507919181953457117700100),(34,583966749757203343017724711509132777234526),(1923,181106910467018144455923336081048669040889122817720399),(1342,691525220781043724212961205976372805476487),(2171,745941156411570051626291024646654445887582),(315,96269951638483118643156266926232249808065829216297078485296562190),(657,737774213066602273524209819212693019697290),(696,740496638540835036210877030927746154504286),(115,3189333267696028039975429155479665063638548497),(1603,23204014888342595678566701387277062463389858070592),(140,14909484263164028567291841106132642276083833713290242158304593902496907328),(2213,380176407141908371075358241776506326324456294494503008),(67,12806838594061271603022465518673389132000692668882602890428480),(198,304081647831661720779281534877894829417591451158989948328748295579567270271101633834789214640741082603525)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 190350418676089625 117446625921926234 116044899127598318 185853244476822566) (.w4 317302238943841790 175434637311150530 175298044564676334 46097752209858938)) (.seq (.w4 496603553792650 43139542799944722 59607589872667678 106611776409248578) (.w4 116747641630297354 184723582029865682 317297772221895374 175575370563265066))) (.seq (.seq (.w4 114637335303097570 181631433305689378 311390195084102082 59887196722864683) (.w4 256637419383493854 105767242943668158 100138049638697462 60168473976834578)) (.seq (.w4 186128122311542438 175293990011865954 90538961897458978 70870158073334822) (.w4 2744976153157667 313642324603666698 78604569541543902 14426531008517799)))) (.seq (.seq (.seq (.w4 11338217599865926 295763265606189386 41165764951611966 14988613388271782) (.w4 267901907245662218 198370638755209482 297733874099883310 217935542031810678)) (.seq (.w4 181768009035222306 121532239457620910 301535418295976202 315606620327411779) (.w4 312228263437338294 173464295295617754 2330274419807082 9503515051234350))) (.seq (.seq (.w4 175012476442710898 198516878186580418 301535418346577646 33011773732978755) (.w4 296613394361158958 167693882231298274 181484601262276674 198513931742942134)) (.seq (.w4 9503515050972030 175012476442710898 217935426214103490 91655361512936310) (.seq (.w4 73963230501866450 318955407343684478 319019469908543262 121671284633569305) (.w4 5559498225295422 273242046486872070 15692507138559346 315640039356435758)))))) (.seq (.seq (.seq (.seq (.w4 113371110143498813 642950163398826 260154284710494638 60167146798647582) (.w4 212167504094241642 198370638755209474 86767060500286766 265642136249503110)) (.seq (.w4 177545888679529698 9503515051232630 175012476442710898 41594578670389698) (.w4 175578518795914618 2327359306666870 74809390605574403 90430434695547050))) (.seq (.seq (.w4 122092144198354590 31317580844571450 32025533323740022 43137347998908422) (.w4 78885524853164482 32160025811655483 53832688472884454 172480812146820102)) (.seq (.w4 82128263734041402 212162771149194926 78889588070354310 181625270011103198) (.seq (.w4 121386360845046710 9503515101566474 175012476442710898 217935426214103490) (.w4 118684372390712182 167693886596915930 198513931736654082 225681953636683166))))) (.seq (.seq (.seq (.w4 311390895117112182 28611782858186478 136022797574406978 181348614155076010) (.w4 92683742933881886 129270924359958606 255758515517984490 633325161486514)) (.seq (.w4 19500558155580294 255795545732187027 14707078270747726 265647565066011046) (.w4 134334738042651538 86626593486868178 227365430663646422 116742796718709634))) (.seq (.seq (.w4 135041191508120514 270432532215565866 244818339450653438 70863733010668330) (.w4 278596509064301182 90709471041227894 93100904518321978 106189357745243822)) (.seq (.w4 91557091362014878 122517603633661606 178001945598694262 167407347842613397) (.seq (.w4 170371350944514078 291122025378545670 233280493868356642 1059630741259090) (.w4 89442460049939266 176414529866237914 247913103801256982 78604290361068522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 15698069245988030 175575370518831146 278593356653202658 90709256277003554) (.w4 100138066676615338 60026374951733022 82403614111239070 241014965352072894)) (.seq (.w4 184156826782337578 116747151919091098 137858840387458002 226483820977525622) (.w4 274229742767900914 134341854791403834 175292280718562170 83393139329043698))) (.seq (.seq (.w4 86631532701092762 109566902954431350 59605249099630254 9360023376987802) (.w4 53559978451633066 133490489352461442 33010863118289138 25825417390919422)) (.seq (.w4 99294316084925334 70582820581870346 118298360958486358 109566902911437942) (.w4 95773692685388574 79729601832487882 241014797848480038 184156826782337578)))) (.seq (.seq (.seq (.w4 116747151919091098 212026753721373650 66120637285601102 11048341714181697) (.w4 180923597106649354 1867807203466106 171911965162017498 211559574601738)) (.seq (.w4 167407347841958298 274512449437008318 200207184127132386 88457297451485962) (.w4 178108735633426394 102811383321664430 114356624558195134 205973435354254890))) (.seq (.seq (.w4 77619385641667006 187677016343645402 116748217125246178 278593356558308266) (.w4 59887643263831158 78041705470166690 74803931511721002 95774036282640046)) (.seq (.w4 137857989864130206 301535418295061914 310823976463402839 211211739922850) (.seq (.w4 33009196835216766 34410592952320082 70587377459203742 116324922325798050) (.w4 117449555274832282 66082145901024190 100137624380968282 60307849915074670)))))) (.seq (.seq (.seq (.seq (.w4 175433486326892202 112246649054104802 136308099440774554 254071783194170230) (.w4 282530514353856726 115623262125100170 227362462565997442 242423345327313862)) (.seq (.w4 100137005829133294 90707297740065834 59467037052176030 116043679408260778) (.w4 112241756990150706 301532953035083162 177126631056410590 115625146656460022))) (.seq (.seq (.w4 12034303043641558 261843924593871906 117448563015878454 116047712343234594) (.w4 125893628365835554 169241947481641846 278592265594540750 217374669950389494)) (.seq (.w4 94508648915213102 316315757032736734 70863732964265514 112246649054104190) (.seq (.w4 301535418310004122 117589674087325079 246087064152379038 135041084049263594) (.w4 41034003935205190 774066944934234 124066506471833842 175292383704976570))))) (.seq (.seq (.seq (.w4 167975314256761498 116041621933464490 313777720106881738 178218498817856730) (.w4 107319900557218710 175575370480421294 267019640536501538 86772223093183430)) (.seq (.w4 307448458645539690 313783883293070282 71286460674678826 109567190613559374) (.w4 75930643146803586 188101384876787358 212022858066236370 112246649054106738))) (.seq (.seq (.w4 127579012247915930 301535418295062010 196964900312621855 78610316188388406) (.w4 211882639212906926 190349280581716874 267090197253000378 226801810508810413)) (.seq (.w4 114636042485832646 87192502762802466 38640564727356935 22589073403346966) (.seq (.w4 211889863502828234 22168531777162418 247914894790690470 184721563549899718) (.w4 181912258660897914 287178429244971954 267490266 0))))))))
def a4 : List (Nat × Nat) := [(67,1569466270613133443591916546386654734576196889246442930310),(2228,104913621866770859819249506409752703332658847976774133623768744000),(2056,23295503707770563820748400778160966356024037613706),(2115,1639259953978984848629335337032138499209388036),(1449,104913621866763376474124809775373480593450460309339712914776129600),(1410,5172579017598768404219202582601875),(2164,91056864367099720774044389098814316682),(1603,2676395714511852083204667906069526351928950848),(1657,1605759834356872094847856079965007718960431115),(1844,513391756978339540473805892237533025664459736128341422359724081976881121937159329239594958902),(572,35352925692731598266346566971962491617205434974272),(228,2074072761267201535008933246189628479112306692),(1422,5577143571335060046551663744273748568542536273500700241494604443805638660),(1264,12756621780178178156911779203287707986377653371495480021221380),(1893,12756621780178178156911779203287725324791795177995251076300805),(1266,209004190129461426315611555542795944065728295804016776152989040704),(2247,852700884029029975885704094775168032832269233028184918168509918740485),(557,5132006768937803696651071577759879),(1897,2832521350170177048278386820804684465736597639),(1921,1569465522324272829425254662974244420430853050772724203655),(1739,11105453392210841247749),(738,941225955316437867871476950579509153863943244816472877987261342365389612208390156),(2040,893088560323102336945104463525361064388605800750806116036482985699788431659573253)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91271351507427297 103937983179851446 175572411290157790 129270808493755618) (.w4 167694066874388246 116749217859572390 14144124035827895 296469117880966282)) (.seq (.w4 78465270811263234 167552139670916550 125893576736312566 104643761167635318) (.w4 59605090223065474 101122962783143598 175577651194172706 84903062861974818))) (.seq (.seq (.w4 271138397100251458 67908357227877338 101263403943004382 109284504481367718) (.w4 107315506806459446 175573540824353198 249916753332997238 12175045001156745)) (.seq (.w4 183170272752500746 34410593204376670 185986985538555646 316313129510311038) (.w4 217935542037578174 125893422213045998 177970686657892130 225682065489071894)))) (.seq (.seq (.seq (.w4 316346252406887286 112949026377769489 135047002457047978 99295737733385450) (.w4 100137005837391886 90707692884134954 178529079595042462 184161473937082010)) (.seq (.w4 122515409052699874 120265301408812634 70583413366395766 212059180808735166) (.w4 4433404833366157 226806565047304202 60452560264695050 70019045901272742))) (.seq (.seq (.w4 184442111635297670 87752794156897410 116751399635584982 112246648957899646) (.w4 166989189726670426 169241947356861070 177970686657893070 225682065489071894)) (.seq (.w4 292356601979671414 131661692061155334 53692625495069974 296750382404801642) (.seq (.w4 116041613455595190 169382663334726774 9078618133040394 221984675113668090) (.w4 261850113802175990 212285240968818 188944096089677942 34410593125734310)))))) (.seq (.seq (.seq (.seq (.w4 112244797828305786 175292383715200410 117450882356286154 87755792098563979) (.w4 211042334275864534 109144303843215306 60169397363477270 310124085925971614)) (.seq (.w4 120269836918527866 175433439076490646 317999780434745394 225676709482799762) (.w4 313744478256829302 266524777817114690 85642105314675785 59605090223066202))) (.seq (.seq (.w4 101122962783143598 175437411922023714 87894175797416830 249704093330508490) (.w4 214596016079490 261851672821565626 117448593276737838 129271121930164274)) (.seq (.w4 221424907724196290 229335209984068878 89157987030339014 311526448599861210) (.seq (.w4 104641700814723834 99997380750149710 59885637449222310 178812787992890162) (.w4 106749988486193950 118434206479747786 317437075163387046 317298304813307002))))) (.seq (.seq (.seq (.w4 175573442073790914 175295192762880890 493145096954234 249744915842799898) (.w4 114353227352052454 114773820566348574 317581063939367638 193171233045810046)) (.seq (.w4 167975361457231014 184440685705761418 87900244653315202 129271529962542018) (.w4 317999780385459610 301535426936378230 278593356653208210 239042952708793167))) (.seq (.seq (.w4 86068114730063674 276063985892788706 35115702274559638 351850217668950) (.w4 265650107677868286 175433202810687146 87191081125874914 113086001491021098)) (.seq (.w4 175295385886329026 82403622701436030 41870826623796926 134763547739724427) (.seq (.w4 137439750458775214 212603082972862 264516382096818186 118576881137032566) (.w4 314373642409938042 128426890190723409 128994332881914254 58054224954327562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45388872934430386 172055541742509238 41876698080416442 118573994799992034) (.w4 117447841467010170 59887235284801766 60589342092101282 58203022974879022)) (.seq (.w4 128145350883876022 264490518983021430 129975110153733750 175298134778646346) (.w4 239081392604253410 175292465495740077 149115909923769570 242565642026422430))) (.seq (.seq (.w4 34696397357519030 152634442680438990 153479735194620142 155449286938792214) (.w4 156856563039932750 157700957906079946 158686094555549874 159530489421828250)) (.seq (.w4 160374879993008250 161641478734418006 162767339987865654 164037954523828246) (.w4 165159795687624674 165863448770711494 166285635466235818 165441897727332242)))) (.seq (.seq (.seq (.w4 172618800957035758 36385719699706670 265651726853537870 175293251286274066) (.w4 138278819424046978 181766673260286978 157138948570288622 117450581714211554)) (.seq (.w4 129831941745840763 175288823221916442 117450581709229282 128145351062098619) (.w4 175289806762873530 227472114255727842 89019087828753218 115477692713208158))) (.seq (.seq (.w4 76809754269518254 2744387622870117 264517142534619390 136589630254423422) (.w4 175295836869037870 112382503130959074 39905714969611530 265643278433715210)) (.seq (.w4 129974985482116278 116043408687828810 318422743343010862 239047771610353454) (.seq (.w4 71005681466412258 224273144230512834 60589342092104566 125470011620891275) (.w4 115616871258463910 241472753080142254 170081557714115109 124771890402632386)))))) (.seq (.seq (.seq (.seq (.w4 126456496727723494 179090814239313374 72411952533671198 189510327561160922) (.w4 69033591372456806 101686028717591386 75649159568623306 60589312125242494)) (.seq (.w4 270295797517452974 310121899792865190 175295832652060538 217937036675453818) (.w4 137857916963458234 112381051373160878 74383346912266434 191475665977382827))) (.seq (.seq (.w4 91558886658739590 122797163172668250 121249089395297706 175295046639619494) (.w4 176840221348269282 96762389896172434 115479316396839838 98455375824358698)) (.seq (.w4 213185694802715470 210762530026096433 63159399011518210 45388872936792453) (.seq (.w4 188101385114166022 121392558373536934 122656429920554838 177264211784830326) (.w4 63127268435235694 116043417283922114 96903140343879730 137857917075131070))))) (.seq (.seq (.seq (.w4 118579835908328658 317999359558485986 132372865711511467 120797165415109494) (.w4 301960173397025198 116043408777084934 129839934526889375 175298134804468414)) (.seq (.w4 8936837147828967 265650081676329922 136730144400674466 116043408823488094) (.w4 318281516364043310 55943522358629238 172616004799628658 247487661441614786))) (.seq (.seq (.w4 318563271417862694 181768008974275446 15692511307043554 129839590938025375) (.w4 318281371279367582 128151204925447583 175298254850170270 136736187428150687)) (.seq (.w4 175298134804467294 25833624061578466 118997366894038534 314340992143003134) (.seq (.w4 90256211319001974 130115813114841406 37656089368134590 119560527228115442) (.w4 35115702245068466 266803100037742934 0 0))))))))
def a5 : List (Nat × Nat) := [(738,25511692519205737370771453479026261663098014346124726186541120),(1893,23295381055033101207683696610881763396190131568778),(140,859452390332556233728474694479304426323483772270287214619939744514112),(2259,326708461244122568750569812752627728449600),(448,2509136040140018924604360321069682711176757382),(1514,12907278363034411252754105124992953563663142622442268366733316),(2145,12756333656046333607959210093577294573971532192745578966540317),(2261,190088385868444134179084551922728618365679378540658692),(2233,446142462667849667860438217362048703831961102459852558671352564715299398262790947535071715332),(1931,446142462667853374565170998108195690885385905726778263475645152642386798194838277070348943364),(1895,4339248259182312663441012438080375043376513872973876797501596947858951537080046816159585823457284)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 264516184526101917 116043408778141046 37656814284674094 175296682968157766) (.w4 1169226753188218 5004991976901758 220183849969719958 37647288872672162)) (.seq (.w4 264517533148185310 132226557786660214 266771871413112642 278599060274877302) (.w4 117730015592813614 214712017427758 25833221147140710 129975268949958014))) (.seq (.seq (.w4 181766007574700894 248868786551590154 265649196941902558 318563267127873198) (.w4 266773099941921838 311390895061668726 117450981151940334 35115702221839775)) (.seq (.w4 33855863542448470 131808764826035034 129412293230923102 175855033063775646) (.w4 271837927113692062 317999921999449354 266812295807049454 45395908129268401)))) (.seq (.seq (.seq (.w4 265643433087402718 126597217029656038 113512925585411594 113652391883377802) (.w4 318843294660894254 69033879136044726 187535011862612826 59604162473428658)) (.seq (.w4 310121899792865190 116043412988958586 176279100900317234 176698869583907522) (.w4 87191081125880186 311385122583678250 178532009002863342 271878145087442186))) (.seq (.seq (.w4 191475180495641741 118717751804889642 121249089395297706 178533799873154470) (.w4 317999312131920758 87190398185185658 271876148148379374 303787609013691129)) (.seq (.w4 121530577254291342 177262618350390686 175295046727701874 217941503441441662) (.seq (.w4 317999307819130606 213185634635293050 258607447989751173 259452353659471526) (.w4 123079149250479758 122937896306937214 178529088371495854 181769117075837814)))))) (.seq (.seq (.seq (.seq (.w4 259317155858190158 315463163908653174 187822981039066490 138140319538943202) (.w4 121249089395297706 271840353766018470 116043417283921886 137857916963461170)) (.seq (.w4 59048633334861010 175292297806024058 55943522316553442 37655363421536418) (.w4 8936957236151234 59043291351027054 318843294574650086 60593211851343550))) (.seq (.seq (.w4 224270807857301150 175296648751683450 137857916997276538 314308866852852690) (.w4 75648253566322982 59041195340141778 211464920455780262 175295411659935342)) (.seq (.w4 178529711102169978 25833417820048650 220836486123182 37649097298479206) (.seq (.w4 211459500074532982 137715543035944318 175295411667668390 225150344149668730) (.w4 207386419371511457 247488692191692902 120407374723751118 122656670451437362))))) (.seq (.seq (.seq (.w4 116043412988958974 225148381315930162 5562951187504493 303502702183392102) (.w4 46655626297149086 118997354089880958 121249158119493118 271837931305113854)) (.seq (.w4 217937354558213386 315013980355892270 212171034557748442 122656429920554286) (.w4 193167612393491830 115481614165024302 311385234350216054 176840221348272178))) (.seq (.seq (.w4 301539773370010306 82409200932982606 71285391211830102 60593211905869926) (.w4 213007466648897182 135466285939233906 58339423519837734 55670126993023678)) (.seq (.w4 318418574093517798 175434628660141262 178529711102168290 265401265863724298) (.seq (.w4 15559006565240277 218998429781682 59610398779967466 9078584044888674) (.w4 128286363354339194 175434628863823274 265645593623858402 15557798796170286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 60873050490994870 247072174960740762 222443405604262774 246224271030157390) (.w4 75648575403131522 298021082723450886 238908339679986854 122938398823223054)) (.seq (.w4 175434628864089462 117450981185752290 256073636061027703 126735124072964906) (.w4 168818579510595158 265399260029853046 33286028788308853 127723396295098626))) (.seq (.seq (.w4 265364483643739954 265399302924342134 182474329160229221 58343275983470602) (.w4 41869529540793026 46656090182058262 126034258491678078 265364346195217934)) (.seq (.w4 181627267246132490 121358998674281518 121530577257701830 193165954534542750) (.w4 175290949134523766 116890986169830626 96759980493444002 118577838795727226)))) (.seq (.seq (.seq (.w4 98455375824357346 303363544416232270 220660677936606 116043408772375386) (.w4 209171391811362174 9078047134123638 128285912286700386 314344720164389142)) (.seq (.w4 69033879136045350 60167125429979238 224270807857301150 175296876327543406) (.w4 137859020708975482 181770573071061970 122380778927331559 312093831067534382))) (.seq (.seq (.w4 318418573879084590 117448975396314318 59717404767755646 123080553753021478) (.w4 224268655962038950 312126013094433654 303359942050123321 135601719164600422)) (.seq (.w4 312089132210130282 217935542082018686 312229984751293486 217546565559082) (.seq (.w4 187540517990762442 213007204434773678 129834299530355310 175298065993764222) (.w4 137859020708975482 300411905494979538 247487889041326086 135186464557704026)))))) (.seq (.seq (.seq (.seq (.w4 129412293230923102 181766007574700710 247068480398134538 55669491595545814) (.w4 59611588485906438 46655626296886750 118997384154652030 124908380061371902)) (.seq (.w4 175292126187425142 181769117075837818 314909676056388263 121530577257694130) (.w4 193165954534542750 71005067452031654 311385234349952298 176840221348272178))) (.seq (.seq (.w4 176698869583907522 265402223674860366 59040392174052033 121530577257702226) (.w4 260438473968389534 217935542082014474 304212883728538859 121530577257699214)) (.seq (.w4 177262618350390686 175290704505148786 181769117075837822 58195317864238926) (.seq (.w4 307307858709388638 120967674465943818 224266989681315390 265645593528963958) (.w4 916023317599278 289849967531204966 128141592948703498 224269390432243470))))) (.seq (.seq (.seq (.w4 116886025442893182 96766306985382818 70722741930630894 265368482222776978) (.w4 318005556996544426 41876380226590951 59040392174043394 129975011246671150)) (.seq (.w4 181486340824829546 265368482196688034 301539773370144682 217434002006674) (.w4 265649927273382834 136730646905032450 116043408739602014 96766306985381114))) (.seq (.seq (.w4 113789843775495918 96904265707756778 57462925006021454 52855570538109850) (.w4 124765207263642670 126597217029656054 70586694556913162 181627078213704938)) (.seq (.w4 96763528219402694 311390195170085570 312798784406659450 122373047894745846) (.seq (.w4 121249089395297706 213155024454880678 96904411597575030 213191312749824702) (.w4 59893531800702613 265397537640351846 0 0))))))))
def a6 : List (Nat × Nat) := [(1940,1557169635747731948832322800412257714339096335410117492765),(1514,23204014888340268637133194502302844528547565404164),(1885,8181174326126310452745852015103467383382507692734193665571918970569797379099793162248)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 175294995182064753 87189281561711482 109426005562329154 265364264712609446) (.w4 115480458650785642 75619314922752430 273110826598861910 217654054304293254)) (.seq (.w4 113645803451122650 59040641508253326 217935542082143534 167834572473308198) (.w4 217946049155786 319264776904443074 167129265692677906 43136055234596050))) (.seq (.seq (.w4 181626833400566566 60167592580190926 123078973272302438 175434628914027894) (.w4 21328071026350130 181626992245145614 117450538707915470 134729060070265486)) (.seq (.w4 59892659772923558 128143306489143766 271277940689931386 113084734483011434) (.w4 178528164867017954 42854571906107458 43136055267754334 169383110046716710)))) (.seq (.seq (.seq (.w4 46661128261147270 301535418311312538 271102878834563298 309978117125901038) (.w4 70583297136329654 128141635623256698 120824282949157598 70167368316689030)) (.seq (.w4 59604162487454218 265364286144848494 116889134999343990 96759980493444002) (.w4 167975309961666938 207799599494269358 172475108387390046 278593356607984682))) (.seq (.seq (.w4 115480209578594962 196969779531390327 114775319542566042 236659387613910786) (.w4 70167368316289986 59604162487453866 122656893859340910 175575370563263862)) (.seq (.w4 116885982532930786 317999307819127714 311384353825956218 219608189572050) (.seq (.w4 43136055224763586 181626833400566566 125440385929777870 33569393728489774) (.w4 45395057707781334 34701521244982758 59610561988725258 211459500074148050)))))) (.seq (.seq (.seq (.seq (.w4 121249205364133374 21322427611553142 224129713728454670 217937354558213386) (.w4 96759980493966522 167131310358078286 169241955946926738 87190398255305422)) (.seq (.w4 78293327422234350 210760670262659882 118712352821546362 315050495135522950) (.w4 59047496175916250 121249089396742030 193167612440546726 175575366212590966))) (.seq (.seq (.w4 114637335312272610 176279100900318958 301539773370010306 169241934485066790) (.w4 247037575868781262 59605854756604006 207805355028849522 296326516332634358)) (.seq (.w4 114634225629336438 42854571855385230 493279161287006 167270089221145802) (.w4 132197301453526058 75649928337365870 211458370514656310 175434628731178766)))) (.seq (.seq (.seq (.w4 315044992117476578 167694066948841702 12315838048835810 117450697555116046) (.w4 205868930254049938 196964269113284841 73961082857527150 78041044039829690)) (.seq (.w4 60169096896651318 277043169664107674 126597217035952750 58482707914231306) (.w4 172475108387391034 175293990021961954 181628379642925946 315152703420830354))) (.seq (.seq (.w4 122377721066758918 122937896306937258 205834471727371074 175295046630317430) (.w4 217941503441441662 96903157467913966 213191312749824702 101826190704839517)) (.seq (.w4 103514692675642222 217937350209380902 289014067309546706 121248028529462566) (.seq (.w4 315785797661691294 492587663172053 304352787916457034 121809329405235914) (.w4 198516702101447426 175151556025060766 193167543724610370 175575370563265062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 111962210549959906 73960656752314818 59887407033682774 91549742856085774) (.w4 264519813804130422 198513961927906474 317298077122891134 181769117096157206)) (.seq (.w4 117450882280393838 304351657233976190 175575370563256438 127684214195031266) (.w4 224127824181398234 184440685513872750 317302359146828930 129412293229355630))) (.seq (.seq (.w4 175434628620553630 118434094904841086 103516006917409902 137861657919520887) (.w4 4155456138191674 175575370563259658 4189622589921330 275782489414110605)) (.seq (.w4 289716059092485062 91271020774754602 111537871928624822 118152611413560402) (.w4 256072837239343254 121808302614448314 312798703875202494 181627267189645334)))) (.seq (.seq (.seq (.w4 121530564340681838 187819918548468658 217937410427131102 198513931742942018) (.w4 38606077084503414 304352788116866678 289009549948818126 33290147638353866)) (.seq (.w4 198513961996848506 173462706164796830 307581907682005934 181487496066435522) (.w4 116043417284055926 116890986169836178 176698869583907522 127549854904558414))) (.seq (.seq (.w4 218498414571102890 2749588828259866 129271122069363966 307618144267994050) (.w4 127585776659139929 198094356572209774 173041984110269078 56224645958275794)) (.seq (.w4 170082863355332130 35678170961224230 187536257353056854 276907508772312266) (.seq (.w4 122515482067144526 33848751131397722 294326660374662814 52707463121043718) (.w4 38920347486981674 25830880358894938 280145673877133890 33856752756134602)))))) (.seq (.seq (.seq (.seq (.w4 115484839566574858 125893628369376122 117450882361790238 287598107777341287) (.w4 264101866366505670 127545035724489902 116461957662581418 213006195242636498)) (.seq (.w4 217936207877184394 52848728736599450 212980533839204130 127582005857295330) (.w4 214638875186950 116043413069569334 33288361037600818 175292701471608314))) (.seq (.seq (.w4 129307736577217182 196964269113284517 294073239031582250 278167652299381258) (.w4 129276426116989270 33286029047045914 59045808204355438 136167361940098850)) (.seq (.w4 75652312122856402 78045390536902450 310116891754825642 175435930155027866) (.seq (.w4 254949531695093627 169379192889740358 193026565709173450 184440685441131334) (.w4 307167851305702530 118434013179349886 60167657935017850 136169432295083274))))) (.seq (.seq (.seq (.w4 213150665009729018 176276661413808830 114640388852880290 175434628819656430) (.w4 278634545467428066 318032018465431645 28784323234176261 493399427842862)) (.seq (.w4 200903217760239626 71847585281283970 77338894131596458 56791079121133930) (.w4 191052615816644182 171779809127629874 55666850138231594 175289613376357742))) (.seq (.seq (.w4 60026374954749154 11897521225667698 37794605420480142 57069070891156858) (.w4 120689601303479758 181910915473673338 265227766223405502 212285240975198)) (.seq (.w4 116182338001116422 103655967044209274 178673631063513042 11897521291727986) (.seq (.w4 279724104544913038 176312429900927770 2894011295276401 261423924149420478) (.w4 214557842361488274 184160456199441546 7431 0))))))))
def a7 : List (Nat × Nat) := [(2185,51476780023960266475016989742838602187157016927883732079952697098970057607929890951372804),(2091,103677735615035636524772310949427584450124717511808113193708134410),(392,1732315631255953952300071472293116245027099276136417321910037136236578),(1979,39881403925788561250236376104527528000),(2259,525580399176715471283260693212604653737932171107076424358793794329060779106295999681068670980),(1252,2286038742974763879286511441467497889239515140),(1857,5247767301716126874882739529454284630068508086339348447320355843883449265084049159612006860032109530247599607341721288130564)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261460272517815557 213182800029359205 225359643291618869 127158723841296782) (.w4 123356440761667094 113788417561264462 52428453286059022 774084114972846)) (.seq (.w4 250730417563959958 264101866366506034 2891623239451722 127019218985485022) (.w4 11900295787253266 116182338001113838 208927569677454602 96338274774097694))) (.seq (.seq (.w4 97042060986485434 74389265292139198 210616780316940242 60026374977293298) (.w4 301537458397710902 185567796669256662 494167369424622 206817422124849718)) (.seq (.w4 181910915546549370 265227766223405502 214557846601274230 184160456199441546) (.w4 264099005798356122 218500926093364490 2464493195563718 175297632045047122)))) (.seq (.seq (.seq (.w4 184161551299972322 14954946368312474 182191561610560970 15701934701744862) (.w4 20618117207728975 2041335924724442 119566200836654098 116043408579167170)) (.seq (.w4 114633491135925478 178673631063513042 52039488230986866 33852573800797629) (.w4 119278944997933138 116043408579171098 178673631063513042 55065130556003442))) (.seq (.seq (.w4 916440953194054 211494977478002 15692318269833538 52006541476692930) (.w4 240875795578426230 91973780499794778 178673631063513042 49013418556724338)) (.seq (.w4 172480030622810122 2885125147133122 59040409562579678 128286088372227386) (.seq (.w4 116043408774202822 280285084046134538 96338274960346206 97042060986485434) (.w4 178672789214010046 107600237361696014 184156835372534618 278592665133323190)))))) (.seq (.seq (.seq (.seq (.w4 58196198292693370 52042889947716978 134757203816153497 78745182456055802) (.w4 70724386798112390 118573140208455490 204562603100277926 201189400028579194)) (.seq (.w4 12455716790534162 116044563887489030 59463407817133286 268316182715506770) (.w4 112941922561363562 15696265097452258 185567998561029482 73294396562150358))) (.seq (.seq (.w4 28648928708985665 183175435305424874 268456778366124230 11616085077204226) (.w4 6685398139607374 271102161497948606 218780224657360858 54114004730314950)) (.seq (.w4 34698364327231906 133915227084754678 73257391035713902 268316182881830342) (.seq (.w4 120823612665954386 129834535752634030 117589300509744390 210615921439479762) (.w4 175292040221755822 117450886601706722 102248398862224594 311385092713813810))))) (.seq (.seq (.seq (.w4 60168224856673434 185567796669253290 91975511405693938 261463570970255738) (.w4 204287054980121649 116602583331673775 70869784538057850 46796948117069630)) (.seq (.w4 172901272412163346 51722725788031106 175289613376357742 100137602848591074) (.w4 184156835372534382 172932990665561242 119700826618791517 116043408722959030))) (.seq (.seq (.w4 282497074859805962 116747164949349342 168534884177839695 38352470983251630) (.w4 52283987662013062 132933762790393282 173038543682735394 261143961122050862)) (.seq (.w4 116043168171361354 248231094590570574 248194213688975045 264102720962496078) (.seq (.w4 117448313916298102 107596771317715894 262688293702928014 38640410036081758) (.w4 195239832102572782 57354454284830002 212285255130366 116747096027501362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93100968934050502 91974901520209714 60168675999550450 185567796669253290) (.w4 289251086951846638 6407552312084678 59323894586736670 217656759891463466)) (.seq (.w4 117730351449178558 240592997836066158 175292035798079210 117448313916296418) (.w4 107596771317713462 277186102041940787 132372517820498994 48911450652349234))) (.seq (.seq (.w4 5559498042442810 94368031545824118 120933964400757438 276479274886174442) (.w4 2048753334293210 276343334753207314 170503830191279726 117448979636097910)) (.seq (.w4 93100968934049902 113508184086222642 60026374972050098 107599472927380594) (.w4 97041305090853566 46802557246800211 232185255727664402 114772192969821505)))) (.seq (.seq (.seq (.w4 119700891043307318 112808903222559678 102674296393766638 91974828523983734) (.w4 12036008153125814 116039130901189366 71990753871038047 112807928300506282)) (.seq (.w4 246786615619032330 25264541933964914 304071922900208830 175290292067828702) (.w4 116188299360539518 117448313980785818 301533021700035510 267615437310724806))) (.seq (.seq (.w4 112807738063423118 102674296517102910 169523516720221766 48914169422091950) (.w4 175288908998968378 91974828523982050 267615617890978494 289111736781835554)) (.seq (.w4 262694491438519390 38632889486345806 27374251332505159 12314545289757446) (.seq (.w4 71146457559662910 25268501746879654 119705667196751038 234223201546867574) (.w4 15701509231673930 169945677790511882 264097820510458610 75931437751145334)))))) (.seq (.seq (.seq (.seq (.w4 177545961580857006 26670494944790158 201152979864847350 208787704220418154) (.w4 206535706697469514 102674296405035066 208927642691900278 60168224856673434)) (.seq (.w4 185567796669253290 14710029003197426 117446553029641206 116182359398354146) (.w4 55804121430658631 33855017626311222 261142410529150002 38635981917324878))) (.seq (.seq (.w4 116747164937949846 2751049010810563 170647814593119170 54824794943361734) (.w4 38352470973285426 168110940578447706 218777145103680974 132090566022209274)) (.seq (.w4 268463818009153166 170649390961334178 112382442955936502 175290704520747366) (.seq (.w4 96759903128063202 35677694234921670 177548401222288578 243834223828503798) (.w4 93945080346386238 185567998417110702 34833956626406163 113086628609988398))))) (.seq (.seq (.seq (.w4 35678725091826450 175290343538753542 59605910556576998 75929698237089434) (.w4 93100968934050322 208926650503464970 96338274774097694 184156835372534458)) (.seq (.w4 96760306919609270 11895279231634678 311390195117399478 227929637738488186) (.w4 102674300724773206 206395218212096566 172936538288491746 7815021591462673))) (.seq (.seq (.w4 264242599430260942 34551068502724346 281545721533762778 170649365246320386) (.w4 42158971815662326 211555063497462 201325138400973618 112801575829315018)) (.seq (.w4 74104590596246802 102674296405039798 117451097055104226 96760586027207222) (.seq (.w4 129975135940054002 276448889108370294 36662178239550170 277186102066610182) (.w4 125672210 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1514,702371385268367775658515052898983820230660),(870,7626800089684634356395550882463774),(369,2453297050899608945751448572035833406769283086),(1857,12053476046135836011630456089010879381252237682912161750556676),(1451,4103794495911835331029308942402155858874695752),(403,699656937291898919971753153576460651569156),(84,54284030229896551519021432729833190133404737104122393671793569271413943279620),(1649,5464022895057154378474666283792093826045771820),(194,16084223397102937546524851162598532428475183156778299936491539393124084331323582675541109525541783113513358688260),(1469,1427417852666631982908269240819638123307819012),(1732,175868157792237326561836917328577911852018511845130378),(407,98742075769944768607131733267618882668488508649276066045591003140),(1228,18414775865219063297750282925426393645179108003727398504110086612142016543823352404340168637254574804555513675780),(958,5451639828372286593885581641177993980230300062566265636311095988638425247354605546423581879603599873981204276505954212585461219128885252)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 276343334878645937 11894068089261678 116182338001112354 85641078908455546) (.w4 208927642679577374 113514287077465886 60026374972050098 107599472927380594)) (.seq (.w4 301532875671145150 261428051759794886 267761273083429203 15699950178995334) (.w4 276623495593662190 175296970715502314 91975532898618594 107596762746391762))) (.seq (.seq (.w4 60026374968773674 276660380814218354 19218318679938517 219213215237178) (.w4 46795977475431866 132227064602756062 118574763591667398 243831149839981290)) (.seq (.w4 116182338001116854 97042061005752954 96759971933915934 111402275560819254) (.w4 177545961580857006 102534825035666586 11900759652502646 301535418426531254)))) (.seq (.seq (.seq (.w4 60168675999550506 185567796669253290 302769501059359378 119557649588099954) (.w4 11932606814819190 127016371602263613 214557889453949374 116184146243426146)) (.seq (.w4 91975532956813946 60026374977293522 183881062993728146 34840558049367138) (.w4 206398611333123430 116182338001112246 169382732089330230 261842103575709038))) (.seq (.seq (.w4 302765175923608842 167267890068790130 183597665164238519 132083196070927518) (.w4 119705675820633742 115477916064879478 48911446354236042 117453424819373502)) (.seq (.w4 276623571816911506 37791668605755790 116601372276365354 252697199141784698) (.seq (.w4 116043408720858274 115480561744415974 208927642679577374 96338274774097694) (.w4 184156835372534458 96760306919609270 167691679036148278 48907439003341474)))))) (.seq (.seq (.seq (.seq (.w4 116745330984812550 220332403190239890 132223933357818566 120829681712172742) (.w4 37791634237886282 209631961400941582 48906640363167958 211473487692938)) (.seq (.w4 166990134659980562 116182338001116422 109567719001229946 311385092713813810) (.w4 60168224856673434 185567796669253290 91975511405693938 261463570970255738))) (.seq (.seq (.w4 172616223991339557 4575448032806482 493038833309262 265647539210624446) (.w4 59046040116985930 30049018258752222 225393490751718618 126314440675624334)) (.seq (.w4 71005492636486414 301533021679194998 78746439787317958 123218220119165442) (.w4 70724146368020630 51306526212164770 79309407978849874 115616871112707566)))) (.seq (.seq (.seq (.w4 51722725919498338 175429448924202350 117448313980652770 100137336536894674) (.w4 113506599037766306 124907482404031154 96759971933916634 280282571437706530)) (.seq (.w4 74389265292135518 242142295622749454 102253136243262174 107596616664680110) (.w4 177545961724775734 261425337340466330 236053691012813686 181903214597309890))) (.seq (.seq (.w4 170504710778717326 125433531003372618 115616871112706254 172474850882293234) (.w4 262692120674506318 125189807783091454 49329999398213199 169948710042541818)) (.seq (.w4 116602252682531570 71005492499385862 38632889432608222 6966945021134018) (.seq (.w4 125469891199828954 123219199401986414 252697632888922746 264099005764802126) (.w4 25827066427670946 125189584442428726 210615921439479762 116182338062191022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115478693512153722 113507904745572738 124907482404031154 96759971933916634) (.w4 59042986385279542 111402275704081934 177545961580857006 175297043924325530)) (.seq (.w4 79031475297165690 1059364537436586 14425753732448454 15277729206306778) (.w4 24703283940232314 183597665118525642 25411288055094654 74104590594411654))) (.seq (.seq (.w4 114493080147921298 117450886601708414 71286379057317998 96338274725725854) (.w4 124912954174016758 96622661751079902 46798498466302654 111402275578514922)) (.seq (.w4 177545961580857006 116043232600331418 243831149843748343 124908066518928870) (.w4 175292366531137038 51727261299808459 5560202419832174 118994321886609414)))) (.seq (.seq (.seq (.w4 34833956652521194 116039860940770794 97042060984257766 280282571499047510) (.w4 261423692398529630 60026374972053298 96762686324020338 175291825508518454)) (.seq (.w4 112246072304836986 21294472712883722 172474412642403786 118994334734287478) (.w4 74386310390025486 178669739942287202 102249309396471050 175292353585940142))) (.seq (.seq (.w4 25403230486830255 206397524705743982 125333547378476338 22589859404913838) (.w4 261850199541088266 167693843576459982 259732836551561870 261423696521399770)) (.seq (.w4 94368031545824118 97042061003918602 96622661721590826 107603011900738238) (.seq (.w4 60026374985817886 311387356065895538 29344643812663022 14992646351553498) (.w4 201187720741847266 130540559708132442 25544011152820374 204140884513066174)))))) (.seq (.seq (.seq (.seq (.w4 12034217281263530 114634633595912234 131801691070070866 126034318617149886) (.w4 218500926052340598 265225004612260550 33850907157397510 120401009453760958)) (.seq (.w4 7992201963310754 7956832948003017 120401400179531210 214558323344084106) (.w4 87193301523962594 116182337934400190 91975532956813946 126034370139850922))) (.seq (.seq (.w4 60168675999551282 214594834870503082 130534216062537429 264945385102183614) (.w4 227925520150757522 1478110882895530 120401400297360610 133601601145998846)) (.seq (.w4 71144194262893502 200625273275745862 114772188406022170 227932954485129578) (.seq (.w4 225537032896058054 214272832477136462 117730351440141770 240592997836066142) (.w4 114493080147921298 94370148964830434 96760586005318922 276339121507470322))))) (.seq (.seq (.seq (.w4 175292589918588510 306737689007790027 2747209506295054 33850975977540742) (.w4 172755905053098295 255796889984504938 118293400173354090 169808216100406210)) (.seq (.w4 212225073421650 112382442959339830 70869784538058026 276344597596150546) (.w4 117448313916296418 93100968934049902 280282885032709726 214558349123325022))) (.seq (.seq (.w4 208927762933157018 96758855103875770 107599472933538358 214313359940193526) (.w4 263118035282892845 277186505663120322 22595009160094094 169385558022488406)) (.seq (.w4 167693839280313034 214558349036820426 117450886601706722 116744686601571102) (.seq (.w4 136871053689293510 175292439533133598 60026374972053298 96762686324020338) (.w4 194611766 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1965,4103571252068259779749030411701997381183840261),(289,46953505691129627037375176592698117390562324922396),(1586,57450220159869847663821625055373848799978344234813725641346280275042695184412),(1857,21925145203814892759715367735488782178753832353856),(77,4305817418390021321595032780439516733569325195523983454008626688746012947910447034313480977203204),(1484,102856088308621513470920252656944141482631295366018461740789661768)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 247877186042271537 107597982512909154 60026374984113414 301535418348409970) (.w4 261463571052700306 186836139061090549 225399817298713434 71286460670216366)) (.seq (.w4 85781318127520266 86210359773825402 175434628689890150 175010590878405502) (.w4 283412778004321138 245800641292339373 118151052135565662 55670586759777582))) (.seq (.seq (.w4 115478650559333350 114634294348551022 33849635920874370 14285329774713691) (.w4 234117084766471874 215680868795875906 221877914071798582 118152563999578458)) (.seq (.w4 84374952762743614 92959088978894814 59885620270401918 245800400749398194) (.w4 116041510214109378 91975532878302438 121532166444616914 87190037386300706)))) (.seq (.seq (.seq (.w4 33848751186708546 35677595409386654 246360979862521026 74416748869913990) (.w4 265227903715186421 113646554841555470 182194353110292215 8941046214497334)) (.seq (.w4 45389641843545846 292916210187305922 41737648230700814 118295049479718014) (.w4 265607128799053454 9928304552116322 118712550319260382 116045577489418306))) (.seq (.seq (.w4 115477916066057446 59042874729106806 189751589802282374 116180950654322450) (.w4 74350371223704430 103658952050155382 301535418270943798 75649790947133507)) (.seq (.w4 115477740159966350 100559324800715182 78892306721474370 287072455222953734) (.seq (.w4 206819702703463805 2885906647029518 219865928892862 317014909846100826) (.w4 59041646364136354 115478693453958370 121389582070517110 94367292799915282)))))) (.seq (.seq (.seq (.seq (.w4 85465111048557430 280288447001594918 294324792018275538 38921932329911770) (.w4 302803924058439694 116041776485434306 118295208457604470 316976312174842510)) (.seq (.w4 9930642183361442 121393602161346626 116184146115630354 301532875671800442) (.w4 91270590213754066 79166742104972434 102671491819181802 118157791115774075))) (.seq (.seq (.w4 265650210519064018 34836142832294778 267789031445299646 41736892569820709) (.w4 252976410809668322 114492208148450606 115478693453958370 59042990693223798)) (.seq (.w4 121952776767472606 181062993468429174 218079234362512826 24278305569576366) (.seq (.w4 24982332292140326 220016382612911 258219534891554222 174727762976639213) (.w4 209495341715788658 122090357524595406 48914092086723518 121530362428064826))))) (.seq (.seq (.seq (.w4 46797016727227682 191477070315195806 181346199249458038 21040995594736278) (.w4 118152568380653574 64952818413405998 59604153883101562 257340806073223278)) (.seq (.w4 116182247709542602 175153145159420538 46797016727227774 115480952612130206) (.w4 175292259109768038 282397052764855443 252976410809668322 176844507576730046))) (.seq (.seq (.w4 258186639944649978 116041673418933214 121248930456210662 175292263448907166) (.w4 195978118653583183 237218317445955594 24278524776354598 45391450192019462)) (.seq (.w4 180918291645170374 12039362542507038 1343969547616494 8514869527647254) (.seq (.w4 211746790398296110 211847147624942 121105083329615602 195978762977872538) (.w4 277185509229137138 122090533610260446 191476842673544154 84379947659626894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99855208728304782 59885620270139774 107456467634293858 111959646332854046) (.w4 116182338100465066 115478693433644186 122656421379117934 113650871342271870)) (.seq (.w4 25403230727610191 59039679231364398 91975532898618662 166990379428547794) (.w4 256326765455545034 64249534877998042 111536278496545558 111959646512548946))) (.seq (.seq (.w4 94370149119495594 282287685618044298 58763078972146713 57774012436256470) (.w4 169382732089466166 114772909077794086 75655700812727830 212603084144982)) (.seq (.w4 84520852544358778 205691444905450766 86203973088908394 46795517913668766) (.w4 116041673418933214 175153145157586186 175292250565053814 9962346451899018)))) (.seq (.seq (.seq (.w4 22595494379455153 45388602554130846 115621690093407370 257200335026330742) (.w4 60449360536341106 107456467634816678 97463865420881694 176842046459153834)) (.seq (.w4 167693843681709306 74387929589686094 117448313916301970 175153145157585462) (.w4 261426247727254942 175293994467005306 916448379773306 269307031589033914))) (.seq (.seq (.w4 170086866223562866 196404338521480574 257733745087939270 196435777631491542) (.w4 122796007750437093 33428879551432338 38070644049646926 196123722304914406)) (.seq (.w4 113089970223779070 121813937654661830 115760073902198186 280282150725160330) (.seq (.w4 92682063740078434 85922708487736410 59885719084927838 109989682248092194) (.w4 107174232578001966 122937153267895138 121249089395296322 208507921363309426)))))) (.seq (.seq (.seq (.seq (.w4 175434628724235526 94368031727750370 278592665069884374 20618099195879802) (.w4 36662178013188826 291545813879030014 120119925450022998 291576432863940086)) (.seq (.w4 112382644761463281 17947884499438798 183597669437473274 20657042518770182) (.w4 224693350881105869 169941309662233162 71147973768188658 200625118804642982))) (.seq (.seq (.w4 115616849669595234 40885939232383678 175288711414744038 116187998712828798) (.w4 32900881913941282 38634212420814369 291538757278171142 97041451119742182)) (.seq (.w4 75937077098518310 184156835372534290 291576385511036058 9078618383000353) (.seq (.w4 291541519031803662 240878514294688902 175290940581414966 102249348074900706) (.w4 101410197361986134 95071572907067070 91979436971853494 97040330080586350))))) (.seq (.seq (.seq (.w4 242142295589984038 185567998527611258 68583239354617122 70724351427579034) (.w4 201891356578356238 126878584545542654 232990922776577474 34130543952727586)) (.seq (.w4 173042009915591898 181903781532997386 16960175218431030 228487318838771738) (.w4 119135299683163018 291541514735259154 117448979691275918 114633065909258350))) (.seq (.seq (.w4 60731321018944386 60449652602767034 179377249790658226 93949761951828154) (.w4 178954019413363322 242140792251943602 96619238654674858 175435642337036998)) (.seq (.w4 93107050600141782 185567998417110702 25966099001811039 133912246369848966) (.seq (.w4 32729439649994310 172619771755695318 227924708147139382 6685397933562518) (.w4 9081530212879586 175292400789291986 25966992384237931 5703))))))))
def a10 : List (Nat × Nat) := [(1348,4827770621558556463863622597337235),(2252,581893783033669460748875751564),(2039,581899828179303396153584918668),(1750,42373909289036638560511585442870747208),(2013,2620643849355509826552389641369195568775823424),(542,581898317022082924361985400977),(1902,54282345991452434455435985317469524403405898514332768206772206747124827824132),(1387,699644973550334928902287521663308225830916),(1834,1471351376738585056318928174464240925569679780455890788356),(136,1079542051864439023936159768628),(1392,5742684371104166307220104878134033871828399848254847396978883682032009220),(1468,5753804622676173098050120651117881484273418244),(1395,1557111262092987740761330282682116889431746667326829051938),(1857,326710122880482306192176450180743168589888),(487,123921759410949423795159178),(2071,792041003374963061363817503336015426931368952320777930229360789815300),(2138,64161193762890927350876388643349633452932228352393605194898639610083612240172387689086980),(1425,1605807474885486554004486676668489366732111883)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 86487178953297629 87470709322483706 70724386803617526 118573140208455490) (.w4 211555260367258 268324910231658858 9078618133038534 135604532257033578)) (.seq (.w4 175575366376558090 90707628489247974 59463407815166122 101410197351763130) (.w4 95071572907067070 118152568241718966 78605381369404066 94367353061447614))) (.seq (.seq (.w4 96340272022490246 69039127588833182 97041446806162678 178671595338009826) (.w4 60168117673593398 291578554586039978 130957025337087593 134052477255221738)) (.seq (.w4 279862635256283566 118573144518101778 220752031308387090 35115702227247310) (.w4 129974564463247878 15692507105264562 55071650263010830 169103069636789526)))) (.seq (.seq (.seq (.w4 219200257331950 15700418578029950 135744999074103554 137715495799819838) (.w4 117448979691282526 289570880635209838 111395571073223490 112943674854935182)) (.seq (.w4 78607361405685022 94367353061447614 96340272022490246 69039127588833182) (.w4 97041446806162678 178671595338009826 60168117673593398 291578554586039978))) (.seq (.seq (.w4 283237861084305685 265680735006557138 112379677093203509 172475984795602454) (.w4 225959588918267042 127441431663412170 263112267162918270 97042043824575350)) (.seq (.w4 114632516125001898 184162393063492746 167975305666172058 261842103562993822) (.seq (.w4 265501282574075058 208506151829574346 220994332959118202 192466227057462434) (.w4 42295233815715226 40884607759750006 208506151917649926 120929978736513914)))))) (.seq (.seq (.seq (.seq (.w4 126597285764735182 211473491627850 291542811853004050 289570545643885430) (.w4 111395571073223490 118150961924082318 213853012462213794 112803976779864894)) (.seq (.w4 68612465645000430 116743853497714450 116041020618902206 91977401264576294) (.w4 60026374968779130 316421956466185330 316484477067009930 37936838603244261))) (.seq (.seq (.w4 55064344428610618 46240255914870034 169103047970062354 219140127789806) (.w4 34410795041620714 127722945057980674 129411966813409026 78605329934257966)) (.seq (.w4 178954242838957238 68612465588378274 245383200543934226 116043408637501478) (.w4 117448313916301970 96760586163128886 301535422672210630 93099955318494166)))) (.seq (.seq (.seq (.w4 60026374985812590 95070022424005442 185567998417372854 281267883107524334) (.w4 116043408650997430 170790145482460759 248049851386757482 33284693286000990)) (.seq (.w4 116044873234842578 96342131661016294 235814249631779978 96618392501295902) (.w4 178671595338009846 60026374969559606 223320872668042354 24989049642751913))) (.seq (.seq (.w4 137430434447950762 135604532261621422 116043408738684426 281407548095008010) (.w4 69033832062327342 175435642337692346 60168143248233430 185565846754100906)) (.seq (.w4 137571910913792203 126597337304338098 175295355836239690 96342131661016330) (.seq (.w4 68616979708583742 208506151763773354 93945080404710266 113651141867538094) (.w4 34414358748828826 169241934560953310 259172123272778446 132508410601344786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 167274495697158786 117448979691280586 68612465701752094 96619848495598750) (.w4 185567998417110702 178671595338009142 248049829720135883 33284693031591818)) (.seq (.w4 131804826233930706 136871332865183534 116607823188528638 228772229848304762) (.w4 206534426958962374 239892510057766718 96343025123790110 267615802357652254))) (.seq (.seq (.w4 69034579246646962 60026374975326906 184158566278433478 116043412988958502) (.w4 94370148964835986 278592665069884374 240843391259320698 59886917394440150)) (.seq (.w4 91977401287116598 55487596310236302 497789015885370 182191338272267518) (.w4 45388434976216118 32449656945970566 228494882225586614 118291660732433886)))) (.seq (.seq (.seq (.w4 121532239405452514 244288709790993814 189365140386547829 114495961947637486) (.w4 99826278888180962 222724473490705494 93522846359394979 93558786783649930)) (.seq (.w4 273953696602456489 171776892862141494 33003218065759334 122233178222790091) (.w4 25692565449678494 37797041542201662 6826942897259906 15551516086436198))) (.seq (.seq (.w4 222436032011371158 211746571512910634 122659067165875158 31737310904254722) (.w4 19493913851134966 14715427687046390 116041767901790214 122374950566301046)) (.seq (.w4 87472078276498294 105767948589670046 100138049641188094 112241881521916970) (.seq (.w4 83951961678646694 174871661596183194 16537580463890079 637031714194138) (.w4 227927031725236090 212871054036114722 183457777855962366 67632779157641598)))))) (.seq (.seq (.seq (.seq (.w4 118152868934780590 31460015115404946 38640800950321706 71182670038006) (.w4 116039650434548130 121530564346711270 96901465173983490 121246353502440566)) (.seq (.w4 52187625938423190 15551739450428817 99012518958796018 78041993426569362) (.w4 78885524845954874 50035366237864747 115055540396689638 145880056776689682))) (.seq (.seq (.w4 145456641790251038 175153136623620982 60871017917288510 144186031526709578) (.w4 80858126043910158 28501177553455090 148693677037916238 150664066301497490)) (.seq (.w4 152775184462975174 154041869129814274 156012254072738090 157982634745991526) (.w4 159671540442534294 161078451471192518 162485809176186870 163611687609110498)))) (.seq (.seq (.seq (.w4 31319101370601778 31882068503368406 356888291378198 57636277275660194) (.w4 165863474516918694 181346913357336454 114354739227595802 138138103498871406)) (.seq (.w4 156298569485062638 171776892757414518 166563970828407598 22589528907913130) (.w4 188658609738023150 154322197337546918 121531238731551590 118435937251299302))) (.seq (.seq (.w4 138278810833978322 96899923353998338 53695069132491894 170086050171653526) (.w4 104500030143042426 60169002231335326 31315622341449814 918390739109282)) (.seq (.w4 14848275497287690 180924700892268878 138140989605352478 171776892757418722) (.seq (.w4 22596173182604078 9082913248444654 121809303445898194 122372884813386470) (.w4 222018951175179682 212195060817770 138557863363550310 138596432175894910))))))))
def a11 : List (Nat × Nat) := [(2248,12756615577603501495410568657617185918612254481978991914893316),(917,856063883214600669129401277107572990955894276637458694011258264608784),(941,190083635776282060253979377189034046972699296175218693),(1481,326710122880420407376454516863580259287104),(428,23204148706424749272820391533363238201625605832849),(1735,792034009980668011263126702912100288062559240049442045879256541798404),(1912,42041602277711311615394711018380042385),(1704,42041663137323754277428928853967233169),(664,42041622572500013428464034057328664716),(1959,8275839680438902572582452064747544),(370,2002728244398634737111198962767214483748406260412735937964907334023762754536680084538197725511684),(984,5013721016800047205774738464030431251657800790436702833612655800571317980423140973509572398156385703597524899107687349199212160307497716902011174916)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 112802688360714081 121815617052281442 122937153258855906 70863256048179998) (.w4 185284449023364238 178671277425628310 122372296358694262 103658952050154758)) (.seq (.w4 311390194961812022 244291458687636342 273945948436107093 228628077995164086) (.w4 33286028969057162 34410593038435982 100559260168061374 116044576991545950))) (.seq (.seq (.w4 109114265946884662 240879772705033302 3456736877447734 291261474287590862) (.w4 15695844171782806 14713950421943755 493037678595366 182325521424384398)) (.seq (.w4 171775299339489110 5566438725460054 52178902825631750 57210259347932809) (.w4 3453658535362958 291261474287590862 15695844171782806 99679073154172222)))) (.seq (.seq (.seq (.w4 100423815141854134 59604179698649366 90567333357880998 122233178036181254) (.w4 96903105982305142 86767060414833018 121106767169362871 117023434400766479)) (.seq (.w4 260857039906341274 121527270018980106 249642322100948346 35818118136136105) (.w4 41732880977559650 57218677611238118 249597942045809302 52145045583763982))) (.seq (.seq (.w4 246645890853965086 121530405453237474 121389783931355582 94367292799915282) (.w4 112247349021053814 227788815529182667 36662177996807482 213153181734211414)) (.seq (.w4 121809303344055006 15695084071880138 116182338065337646 121245623357738250) (.seq (.w4 121394061722190802 94367292799915282 301535418473062126 41737647375226662) (.w4 59040392174050614 121250764427431334 34413930281110910 52183592958497422)))))) (.seq (.seq (.seq (.seq (.w4 45536121598056509 170223394518144338 175295712439500806 169382732044111074) (.w4 6974513668850971 26818336559928714 351850174677594 41735440662595186)) (.seq (.w4 181908815350276014 122800620553575346 15693632313558334 269163558293933342) (.w4 114634393077746870 167549030119440642 96901370810274462 121387675087342710))) (.seq (.seq (.w4 122374125997069586 117448240956902814 22454352133065958 295765026720521074) (.w4 40885733152195634 234961243262878778 175292241891626210 40890114018810391)) (.seq (.w4 247248573455073622 210193502689626909 234820974027546270 192043078226083850) (.seq (.w4 122801002858612214 239890620385789586 121530362500679646 96901370684706086) (.w4 94370277818697162 175292241891626214 172475430716217879 42856337122073898))))) (.seq (.seq (.seq (.w4 118720994222474314 45954507272952342 34417769976238798 121530564368207074) (.w4 103658952050147586 311390194961812022 261426247728041334 64781884285850486)) (.seq (.w4 222723189295483990 200377878887466734 110552413203795033 240910559021308606) (.w4 182049531356843861 49334723009156190 47358184202765378 256078588128986686))) (.seq (.seq (.w4 198370724809611902 15419579261983998 228494882225586538 82516422460119394) (.w4 110411044357474850 174870059558439226 309100763745162098 309170607483589686)) (.seq (.w4 72277528854726805 59885646054230190 83534577813359126 114636343057648026) (.seq (.w4 261104671674666166 15271213904233598 31319294542020630 47361890740280826) (.w4 122799512453710790 240875817221949078 102670254947110190 122656305360080098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121386360838622590 94367292799915282 123077615864581230 122374997809898130) (.w4 74001936633498998 59604978545008637 222719938005239462 54929602756151490)) (.seq (.w4 171775312344324162 297168832552836350 289146348825542914 171630648300110242) (.w4 3448663330718582 198370527262347094 289154238704717218 211555086173358))) (.seq (.seq (.w4 15693018080813162 121809681505914158 116041810833901622 121530564368207078) (.w4 189788207464910010 121248226079345538 87893535847026070 311390895116848554)) (.seq (.w4 92964569355683895 111256096304465650 102536028541885090 91974828523850434) (.seq (.w4 287353741218614146 294359352477811573 261842279656920458 211125579481990) (.w4 15701247246664034 200347165620899102 117448979636096182 9081066362966966))))) (.seq (.seq (.seq (.w4 91975112060374394 87893535847025274 122374997809892778 167693817812290934) (.w4 261812834556777122 291966475860903038 45391462814122718 33290336721901754)) (.seq (.w4 87899329768130614 244253667093842642 116041222569135482 91975532878307986) (.w4 121530564371750638 175296519842499990 170503807746154874 182050600777618166))) (.seq (.seq (.w4 316730325410192050 3307719685243802 52854496970080282 116041810857886642) (.w4 175292276333543682 267336333297483871 93381176873126962 3310288165869026)) (.seq (.w4 116041510228920046 250587312522235062 252976410764712826 34269855545754046) (.seq (.w4 2750884910564658 197673574138580822 24981486400247666 118714328546476970) (.w4 121530405453110226 122372292062413058 250623631884092722 109853768118770561)))))) (.seq (.seq (.seq (.seq (.w4 197105702208997494 197141578087991022 3738139872665073 109885963041178322) (.w4 24981486400242297 118718086642860970 52146196625165362 46802862223594150)) (.seq (.w4 121530521418534114 175292276334199758 99997324900080595 206430252503865066) (.w4 67631546543573789 183881347781036698 169525956366898274 172756931411905906))) (.seq (.seq (.w4 256078575467823546 35115581796980538 121530521417351254 3064792091659406) (.w4 4011445954741417 14710535980388182 184020937221833902 4011626415985766)) (.seq (.w4 24277665597296470 182194111757911030 261282606944526931 272404373027626698) (.seq (.w4 34270315024947270 14847815788598006 15129299348423146 17278994890167894) (.w4 145597559600648221 147004925960589542 147286280682672202 148552999679496374))))) (.seq (.seq (.seq (.w4 148834444592746654 150664066301493738 152775184462975174 154041869129814274) (.w4 147849466856935722 146582855230361926 145316247898886502 144471848737509754)) (.seq (.w4 143627458166198674 159811792480965038 356733674259338 159385658831081426) (.w4 183175980900356046 161504460688790622 157138579197989650 175433679439598326))) (.seq (.seq (.w4 116184146162814178 34269855545758870 140530683664076734 138841782262763406) (.w4 180218573817188190 235385285466035203 121113024807110530 163049343262196154)) (.seq (.w4 59325831470715438 168256393943123466 175007343928611690 158543196617378998) (.seq (.w4 138134452562367414 12033310811160618 122935212076631014 212268056383834) (.w4 1416958 0 0 0))))))))
def a12 : List (Nat × Nat) := [(664,14433967946298972213807661585690850860432890142724),(1752,5132031529552051974701302223839372),(724,42540427933788083957631331765086183597),(984,85405495192083757341885073644251766810),(370,188587514997298345987643890316591518279974286017159173),(1756,116744843550097365931048848326639241885686318816796677),(1423,39549096966470015762682450750144356497),(1711,348491517940590930614347005577016406024318),(2054,708149460464846882977265885188),(1409,348490520776172983592992278455045275058230),(1582,12857049287690413381338898677722749014175454602570547021881408),(2041,347130055861647323142418852648220126953598),(1735,326710122880452595631233601054145589608512),(23,188587514818892384399398905184304517580563398229360644),(1400,42540427896645348864515502041155870865),(780,130212672325824246967614523813112372635716517907013637),(1780,6488399900059676237882477626180421929277919441432779622477422427017642015),(1466,348488194363509041187888655767871591424096),(299,46953215682079262184241689391174179691256730566660),(1983,384633891710678807843605482197311210483618259872563204),(2196,171521256577266050315058451993935237824519),(10,2129502191685176378826797646328877612591171009545163481125502426269762618106594521101005993256713316602778317763293914333767321665616427826069508)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121530555670269321 116182338001112438 100099584851512462 95492449800095406) (.w4 297872704547135134 199220956478640942 211473484939306 116182338125766398)) (.seq (.w4 121950079492885886 70865081426578542 121249080806671282 87615139185267574) (.w4 59329091350891922 37788357289647362 49328874074479282 633342322869314))) (.seq (.seq (.w4 198651439459796546 238628411043943210 215321911694362 53276868374626870) (.w4 33284461251728098 94368031545822630 34273278537305470 97464127446519178)) (.seq (.w4 113086066012655018 206395093733670955 164878986363211018 111962124601332966) (.w4 175292297791736530 183459507808471910 138142041784391226 9081036472916858)))) (.seq (.seq (.seq (.w4 262096585723151310 19914361173382174 53270374381458962 9081109313946546) (.w4 170223038153559414 63831646131688162 109706716921268850 19917311786556290)) (.seq (.w4 15699950178999762 185565919757929774 144752241360440586 111960140286332286) (.w4 250586854061837010 175292087329950262 2744387663860527 9087002023239422))) (.seq (.seq (.w4 169491640524014542 211795607492466 279158003074144310 121809303364633118) (.w4 121248930476397358 122374967746039166 94367292936754038 87615139344780518)) (.seq (.w4 55105579336011154 123076743938117026 229198963772460454 221169768282002762) (.seq (.w4 145738099516968334 144185997188861978 169241955946269854 106469972733169062) (.w4 60870933018904378 144186031526709578 148130709903970366 150241840951005314)))))) (.seq (.seq (.seq (.seq (.w4 152071479840936122 153620476978073846 155590028722245914 157419671907406162) (.w4 159249315092173194 161360428958683578 163330826812330486 165582699642556990)) (.seq (.w4 166567892126995050 25263094427097598 166850127411746034 163893192633025814) (.w4 157556573977645402 37792742406034530 170229721009033186 49891699625497382))) (.seq (.seq (.w4 38352471015490662 31737611685531606 352962573566162 215446297575450) (.w4 141371187169395034 33288721711176758 96902040782049182 62423374785481978)) (.seq (.w4 116183506177034442 91975532878304402 121532157858091602 121245623376872398) (.w4 97464127495540118 167693817763662714 157138738106929082 169382474399158986)))) (.seq (.seq (.seq (.w4 175292164617474942 261847292051099579 19076941227294726 141655999354569414) (.w4 139545452524146566 166990130309566302 121950079717806894 122375663726304694)) (.seq (.w4 208506289226976638 175292125982432518 185565924182002914 92016335239187066) (.w4 260857039901622325 228346577005911374 2894028441452550 176141911058350814))) (.seq (.seq (.w4 59043329990528222 175292568406131978 352404426489859 16543279889977142) (.w4 130681898344978874 29203906096237694 137008200511062022 6967409868872474)) (.seq (.w4 72835758443660250 6405907320997882 208224908799181242 112804530758557570) (.seq (.w4 63263908617854650 185286252906874846 114639886320735386 228348183596532183) (.w4 2888685502142222 16540333720404702 133772784462790658 86064463917949622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84796911674657174 115481227457662630 94368031727750370 126175111995528182) (.w4 59744891478675238 85641143284206098 59605566928259958 113651872062834330)) (.seq (.w4 175572823675573170 60026374946365818 114055176852594 172478999786100949) (.w4 58060890664673130 220466347103159490 59040392174052030 34414342638738442))) (.seq (.seq (.w4 74498562136154 129552403816582370 91978212977085954 109573336815309694) (.w4 185567998417110702 228733606281027310 208226510866024290 113084979398910090)) (.seq (.w4 94370149029188470 100136709442832038 59604192537675438 63686692106339994) (.w4 212727438877693187 51410860646141114 29767497058944466 84091321636029078)))) (.seq (.seq (.seq (.w4 134616934670863538 200764060867694390 99297159353535130 175434645970160398) (.w4 179938365848226426 131945245802825650 69460137511294530 70582829051741970)) (.seq (.w4 172444735615209010 358138041145406 116888821493733442 212414237054910) (.w4 312649715539842986 78042890918498106 59605249118899062 94367542044591770))) (.seq (.seq (.w4 2889282506132634 131943510780743010 202735876076279362 87751965090056118) (.w4 69035640081812182 185567998417110702 175293899909434882 112240782112102159)) (.seq (.w4 69460137597144354 70582528413206290 311387042367999538 91978213017457650) (.seq (.w4 69035081951155070 184156835372533706 295020963445544090 120542043190532462) (.w4 45388546532114454 114353394858926962 131944923729168782 200483212973377886)))))) (.seq (.seq (.seq (.seq (.w4 179795686977506514 301535418303714298 293051141018029242 12042072650483438) (.w4 219059702582280198 135325874691575462 177403072451772886 175293899909434882)) (.seq (.w4 90707134514405754 69034351598569274 106188301183289006 185567998416586398) (.w4 16576961158516006 52571978212384481 312649715743397450 126175111936020282))) (.seq (.seq (.w4 95774324085688490 250306740548863646 25828793092213534 136447110408113506) (.w4 115477722869862054 70159581482522242 127862162187815358 184156835372533674)) (.seq (.w4 175293899909436570 112240782112098227 69460137468300578 70582528413206290) (.seq (.w4 311381695149051442 205269790904488946 301535418346572342 60167417377393706) (.w4 278595521285260970 137292836743451639 205275129544643574 111402924164188726))))) (.seq (.seq (.seq (.w4 185567998417110702 55944007560961774 49758151779746034 15551687890764618) (.w4 124345047804220830 130676615579375638 18190323695947266 221310235184793206)) (.seq (.w4 25263712775111134 137013728087444654 115760748247714262 108987016353874) (.w4 89587784439110137 94370149019880194 205408140246163063 25263296150968466))) (.seq (.seq (.w4 216950826282978454 133776925006039274 88594251194762174 64533840235531386) (.w4 70863230278637098 179938361475927182 301535418310135298 57461572014509274)) (.seq (.w4 235805689765627530 44126964405961410 25404489181890006 179936557763862978) (.seq (.w4 94368031545826990 59744891432930914 93945329407035922 80715189454178122) (.w4 7855 0 0 0))))))))
def a13 : List (Nat × Nat) := [(10,23313032429070979093929463174796288145420732447439004156853405635040859615990101715843062106939396),(1908,3066096747361813298743606057508780624000409617731845204549052395802346466698051330052),(141,23020936826705194186088214222996814599609227788292),(1983,579699331964237756471185949440731442695384068526086226605722868883460),(653,39881606796926319259785066023207108672),(1277,326708460331305196049029865907392344555584),(1949,27320889479110506400150874915900751470855741198896477646880832),(1278,20443953363912644935113661124983832131437967257902609411087836013839898250005664867728326800216423799258746183694),(1963,229636333080642658132901110294071667818267849254947614920590020776733742887716204584377532988975004365221048625744529086257268562287363458723577893597995012)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59463407843483309 185424817222651098 60589342082799086 114350637446401778) (.w4 197249545106163342 87333497856919926 267615802487543442 184156835372533674)) (.seq (.w4 132792561340454042 136450409056769014 175572823743862474 199609377382798198) (.w4 120543821459950730 114355164518222898 197249618041963826 87330212208252266))) (.seq (.seq (.w4 135325445352131802 132793987349286046 80716052753093622 69033741697484838) (.w4 90707297747143454 60167095247111846 60026353463658146 177403557706796838)) (.seq (.w4 175575366296212594 185565924182002914 91981150867098234 86203960112223947) (.w4 293052884724550062 112245879149790958 184158626404961702 175290790275914546)))) (.seq (.seq (.seq (.w4 177545686810037474 129587656723993530 175153140830899601 28780822838281899) (.w4 77061224601551086 186688752903192774 175297202742037874 113086070232257682)) (.seq (.w4 280667551957321478 43702449793076466 59465302047261402 60025597539582798) (.w4 112381601132910510 174731250585375890 118433811399512938 112528566314534878))) (.seq (.seq (.w4 78886813288308410 175292259083028110 77055997737994723 89723170509883242) (.w4 86064700096322290 122941615799077226 78888840726912698 175291992818779910)) (.seq (.w4 175016268825171098 114636106826978162 89054306596621606 922840341747773) (.seq (.w4 122098316007381338 42857191683203098 84796911580677194 33856276085538822) (.w4 116041669123966218 177686497312969582 115478723516370302 121808384332595934)))))) (.seq (.seq (.seq (.seq (.w4 76493317154509686 232859057621276934 15699348860899158 121076531457491678) (.w4 122794792394230070 115336899372846466 175153140868909182 232888981767654782)) (.seq (.w4 291124129853413877 1061954414903302 122093484178610662 15695771229948238) (.w4 121108231537361630 29457955651261302 114069531782610970 59181640786052710))) (.seq (.seq (.w4 122797030029333690 115337101422434794 114633564149191546 6967564490312998) (.w4 282993254158110066 9218312088395613 291121750482164214 233276602627986466)) (.seq (.w4 78746337735017298 70724283981437190 15695698245913826 175292164554162910) (.seq (.w4 182298867930046842 58063038212020390 210472920291542006 213572443824653238) (.w4 232009320992544370 232851233456851718 86348898078362910 84375876013198454))))) (.seq (.seq (.seq (.w4 244391127441932370 115477770010692910 175009946653625570 90708392939819890) (.w4 93100904474675370 80715125035566794 91270780290664094 129552575431117638)) (.seq (.w4 65093701953981438 177686535898728110 121249089445631126 205275129640847926) (.w4 81383367403967350 112388026488261834 186695685216868126 175434628688840850))) (.seq (.seq (.w4 94370144734483602 276762433473547186 176839061552957190 240735224669773962) (.w4 35263603770592654 14847815810875738 202451351599520126 186696905009466738)) (.seq (.w4 175437738265218302 185427303995084002 121245623275555450 78885292876960630) (.seq (.w4 290455936027397254 32446680552115597 239184974432895002 112381588215893414) (.w4 122239371412049014 174729133251430838 118436019010343786 88353307809743106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115898595278787289 19492200132319698 36662564542546018 213153181734211414) (.w4 118712550340624466 34410592959007182 62702285764500218 311385234307353990)) (.seq (.w4 122656421381344486 65094170059150198 100138066676615338 101121721582422094) (.w4 59605519715862774 91270780264319794 205271049328986950 175578518783724086))) (.seq (.seq (.w4 129587656723997050 214835782454550713 59040761763929094 116041587545017766) (.w4 121245825264717182 294815203227534046 191896125917823621 121671306073282898)) (.seq (.w4 82685802074410382 175153140868909182 76529499110576794 12597265994028381) (.w4 23151323277629514 118436452843459926 77025294028837514 186834713158027758)))) (.seq (.seq (.seq (.w4 83253347753992514 185568032798738754 192215723061351574 225393542248207985) (.w4 219621870746932566 112240481385382874 114352815140178626 25834325001439594)) (.seq (.w4 89020178789499326 175432803336783918 174728471676914914 121250764482483054) (.w4 90708392939819894 100137336525096762 61153524680428542 59604789548615550))) (.seq (.seq (.w4 91270780264319794 185427063470885702 118434094982697854 294813279204706787) (.w4 295485514419208533 118721067351213710 167692331753608306 199040581730112162)) (.seq (.w4 122935787363959426 290415425835702794 276767716258024850 113084734468458690) (.seq (.w4 177686424298261734 121809303373417766 244008969930738026 23010723272267925) (.w4 12462425283035306 25834252112429062 33010386455691710 9080155830164218)))))) (.seq (.seq (.seq (.seq (.w4 89020196086940626 129553971345822414 177549844283460902 59889150791191926) (.w4 109566516304612150 60168572728970014 100840229414439738 101544883211536398)) (.seq (.w4 91978213015491546 301535427032454294 94366416756051555 201713936937585774) (.w4 242742989795819782 169523512530634269 23011659583002610 12455656414576666))) (.seq (.seq (.w4 15695698407004914 121072142000915394 40465058229585882 89023017887141114) (.w4 291959926049277002 122935581236855518 175009315450457478 121245825211241330)) (.seq (.w4 78604535177715615 14707172773235203 204990574913326934 3486721025573310) (.seq (.w4 234820750576779505 25825434495947426 6969256713585578 202456930853913542) (.w4 99714668829412722 9081178009176838 15700920931917730 110552902787075374))))) (.seq (.seq (.seq (.w4 97463878306303042 175433232931949678 94370140556692706 175292284923483062) (.w4 65093856565069494 60168675831777666 100840229414439738 91978213015491546)) (.seq (.w4 301535427032454294 97603391712038499 175292495377008598 70162974604993170) (.w4 177686535898728110 278595516904445642 28045899426763646 244110004636419638))) (.seq (.seq (.w4 30188403899433142 113929168042397070 112526766686275266 24278992727212891) (.w4 221311034054083058 114247141561926110 122090245773525849 73114982840208754)) (.seq (.w4 122236536729573886 87049884083227826 260015939350366562 242428696845294334) (.seq (.w4 199639561163576510 70863230278633258 175009946653625486 100980975568884594) (.w4 104827410 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1458,39881403816848024035458608495451504704),(523,133593424352899974290579610),(1308,990420041143532933364359471249),(426,1084509830731452835083833638966),(1966,1007962912837233485633516239190910105916572404823685332344301200617152029853360224),(1560,95043827675887563932613692927625946638464322038374405),(2094,153542914269582817880449197),(449,9736547038861553075338214863397009),(1724,460108950835324584753011454834067986685964),(640,9087153404207741854251960130445376),(24,13428393819306839131936775397773023684950447235076),(920,39881403849036278814542799060781826112),(811,20106865620897614238769215439183659016),(799,50989122722268165403532243507765883349164635512712870547833337593676659105538050753882048231992700536415887443879516449482334510642689728541)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100137336513039485 61153524680428542 100840229419943974 178810077859350542) (.w4 115480467339940794 46803381790903590 301535418296634782 223710407947159954)) (.seq (.w4 169523512530244334 35255915552773806 351867344062002 188800085828502210) (.w4 243125812951321778 175153145158110630 115478809475355574 25404544757206310))) (.seq (.seq (.w4 121952742599757214 6410978533282678 60028264674165578 202454096272624574) (.w4 99714668829412722 182293452048501510 105486319042762918 8797194736181274)) (.seq (.w4 24840190317887922 85079301547557566 115478577544762222 86209320166818782) (.w4 88743143800540278 94371682252428174 212831026005347010 58899362755581018)))) (.seq (.seq (.seq (.w4 633346637759486 138099758900642230 35966788441669886 188801911189736702) (.w4 112245880147741982 175436999474481858 121529701142957286 100138066676615278)) (.seq (.w4 59605249144326766 101544883211537202 199919030317812894 101121721578753318) (.w4 185426999045329882 25406816777079186 109850959157333386 116041493085887450))) (.seq (.seq (.w4 121251009240703634 60167232742690206 91977371202947898 113650880078091414) (.w4 175294806069937118 112558760078811514 273945944141664085 6972928797376930)) (.seq (.w4 113651940932390022 215786178214825102 42996456096503926 211117005407598) (.seq (.w4 59186043237631610 215856885165261790 15555218378523017 275780509585836954) (.w4 122237095083317082 117028923217612062 86349847383968098 258186674132028534)))))) (.seq (.seq (.seq (.seq (.w4 94370148964830434 115478818062930798 175292284833825758 84484264857373838) (.w4 175014486568012150 85644184225780594 265474023543606270 58335699672045934)) (.seq (.w4 219621441304205478 169237592212050814 104500030218539726 61015869923494214) (.w4 83389017075812590 122092217340726422 174730949928227702 48732811153707882))) (.seq (.seq (.w4 117586178134312302 194295711446013598 275778856007173778 115053916989751738) (.w4 242423345310533870 175431441951953614 59887510087339238 100138066681334582)) (.seq (.w4 95774324055934846 118433673850588062 121809058571813854 118152546800962974) (.w4 87049866807282018 115480454445340534 178810064945482114 311387051130557370)))) (.seq (.seq (.seq (.w4 282501911188149110 211387815629510 122090791398998114 121110787046706074) (.w4 99717881422224302 116043413045316358 175292250538710162 112241104071623646)) (.seq (.w4 121139881152151998 273945948441218901 109849305589679102 118719727221538922) (.w4 87049742286657526 260015144895711586 112523339463328454 118431659499001394))) (.seq (.seq (.w4 185565924182002914 122656421379117934 100138066676616574 104077655501375262) (.w4 59605249137903278 91977371202947890 121954391891055766 113654723977615050)) (.seq (.w4 104114081152179638 274687809609997949 175854521865279977 250445721438067246) (.seq (.w4 94369839782235538 97464127495672682 171914379089710139 12179876565685862) (.w4 351850197614654 138134297953501438 15699465080478586 49469975811424362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47647609142314070 198235489163478142 5560202436222062 198264712165261318) (.w4 198234351008947857 198264050560860606 237072726492122965 171776565463059614)) (.seq (.w4 279298736368849618 36100465260042834 351867376042418 16818862173127358) (.w4 33710354363125122 113649230659261954 25406816777080230 175292263367901290))) (.seq (.seq (.w4 250867933837462578 85079301627514158 185565924000074130 121951496936820086) (.w4 285911731720360822 118154462429252018 67344853209090295 105066713473288502)) (.seq (.w4 175292272028228558 174871661655954298 99152483334427506 97469912741382110) (.w4 211748060797439086 281691243506376542 138107257932677538 203119503717761138)))) (.seq (.seq (.seq (.w4 229474036153783082 353349155231806 49752418025013266 122795269183570766) (.w4 4019614809661086 121534635888018422 33851109055726278 29804884780584358)) (.seq (.w4 10344229028173569 29773673421144722 99153127625266026 116182337903861446) (.w4 97464127395400314 45391561607023902 122937896306148290 85078438197010366))) (.seq (.seq (.w4 267620264839945038 101544883202230570 90708367173945966 129552601188992670) (.w4 104081258972776526 85644106914010038 177686535898728110 175578518783724086)) (.seq (.w4 175294806246362322 34559648923623802 3738453453635590 245942383939486142) (.seq (.w4 122936659355566790 192883393060216766 311385234294246286 175153145222860006) (.w4 121530564371747766 85641529864554142 74804842011233054 82544751070217902)))))) (.seq (.seq (.seq (.seq (.w4 177686535899122210 175578518783724086 301535418374229386 175186942396927134) (.w4 122089816294891001 86486753729252754 284931418472253882 116038160260336750)) (.seq (.w4 188241422382601142 121245623408988754 113086293596636110 122936612104112094) (.w4 249146284634346358 172192929300159518 192882319131346398 9082986208365794))) (.seq (.seq (.w4 175292293432413558 14392000701207242 211580832907682 122233719361314462) (.w4 277186080432524538 118434013351583650 188241508286531018 186553246793532338)) (.seq (.w4 267332828478641342 116039964040697386 177543221508510866 9081036283122618) (.seq (.w4 121952768165875062 70864776673956726 212727821142963 116038667149188862) (.w4 33003703407938942 121949156179381638 229868023160966566 297876874846208690))))) (.seq (.seq (.seq (.w4 15559908566042262 97469169733017342 45395719291735150 94368031545822630) (.w4 113083617831228342 19073672759412702 4014718645896106 138106540803165578)) (.seq (.w4 15276522469654606 24700170088939526 97466596982332594 4018897761406206) (.w4 100138431834426594 59604385849476782 185427063470885682 24981950016066430))) (.seq (.seq (.w4 121809303454944670 295732527761132918 207241215194498534 41307404336960230) (.w4 31737611644764518 22589073403346966 33010820294580610 105345727351423518)) (.seq (.w4 122656266887171298 100980975516717074 90707628474173110 111397018513901370) (.seq (.w4 100840229388093130 101121721551492718 185424447834756058 121245623407025902) (.w4 267617679308424142 175294806077017482 171918148937294202 6807))))))))
def a15 : List (Nat × Nat) := [(749,517466823941731714683779106344513011615257526963320328194865336822451690236409104631047905309),(176,2942737187003797576003379399652006344083227544583492714592),(255,3200393793620490553413352344552444056746450958),(1565,500954467314530152730476693317227232206882),(1847,6110749953157610860566123367470446973998489672),(569,8843757060114760268259466224500788),(1951,135409100649732091019632785),(1684,26126282132223813263194721146867182184075570036740),(2001,46952680419269249160900541664195585658371866599438),(28,662054985827213316),(1244,39881403878746839757391925658360807488),(748,39881403816848023998565120348032401472),(1701,85738370048967384117001025688929665028)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 219488310265715349 9081036294657202 15692344030593030 75194693019960270) (.w4 175995259370408394 235814357064684422 192884144528233650 94368237614729826)) (.seq (.w4 75930965252969398 202032132807658270 178810064945481806 15697588096013242) (.w4 34272930639971026 121249055035952534 114493488085799798 105486112652299687))) (.seq (.seq (.w4 86772137193835218 96901186205059946 94370140430077350 100138066667574198) (.w4 59605249144326766 101544883211537202 101121721551492718 175575675508167642)) (.seq (.w4 3738139818655982 25406851154117054 175292241974070666 2891540630834406) (.w4 213389121094570 25403230567079750 105345633072513470 113650867047695310)))) (.seq (.seq (.seq (.w4 64109879712484746 121532278044952238 205271049275379102 116184459724393014) (.w4 116043417283927790 136277576351555962 307621176557380134 225393563878493629)) (.seq (.w4 209632017235380590 492587663170614 167692241436214466 25688569913905870) (.w4 131664020137777462 81140425688420126 77481895234307034 169379974646009018))) (.seq (.seq (.w4 45388873216203063 136308460220912682 494366038461887 52707505872113474) (.w4 252836175817544486 169383926096139306 33847372628527363 81139317540331926)) (.seq (.w4 167693886483798326 115481468056052262 114633048825205742 287459912764557506) (.seq (.w4 125582411791009854 34694383009204430 302804387853173690 252836283085817306) (.w4 125189855089333294 208371238278336014 287459912873086162 43532456079853630)))))) (.seq (.seq (.seq (.seq (.w4 169377956090806298 181763499279062786 126034593505678378 112382348629315350) (.w4 318842659026046250 177125596110589194 178810138070815714 179516574392456362)) (.seq (.w4 72411570295212834 61856735409539250 59604171077520182 64811604160743102) (.w4 62986122805577538 175291425883096806 301533610165343098 114637043069424446))) (.seq (.seq (.w4 87195375993034802 49469795333284498 6411005357261046 133493293742884058) (.w4 82685806413418266 115338471479380282 77337790603363711 84656195720255810)) (.seq (.w4 115478607608091454 86204110438074430 83253166175130578 77481452964481390) (.seq (.w4 115195994465574850 241019754394092926 81841454461422094 59886002538350802) (.w4 318843088484501150 173604981301777362 115481760059169874 62278737417668670))))) (.seq (.seq (.seq (.w4 633886783277458 25967400196964850 124064075278392090 82967277100404434) (.w4 6442259895355694 78182765221188569 211898853267651 83247115683434106)) (.seq (.w4 114919102083696962 217939785508130018 214031884923243726 190072130620557421) (.w4 73678667230550782 86203612248216390 223000395088202118 175572282399721658))) (.seq (.seq (.w4 243125070042536703 223000395061595938 217934266394675386 49509761035867006) (.w4 59610570578663433 236940037961226962 225391283068144750 60449652592413206)) (.seq (.w4 15694727734696130 181767996150189402 173605050021385078 87189139834346578) (.seq (.w4 301531969397525686 18091726220528018 120686053540561398 232993448227440946) (.w4 115342156529470802 112100680328577527 290279305445051754 120965295039513562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 18226026791901446 110974273481803390 60446766281195530 42855877372216998) (.w4 75789458947900618 224411738581436518 175293990021964646 173604981302039418)) (.seq (.w4 87193524899747618 167972823077554362 190528917685342926 120826559085222829) (.w4 231868639179776382 175291078001756470 290309795469005690 120826559085222829))) (.seq (.seq (.w4 80012889244377470 46663335971719490 116043408757165422 278740175692568354) (.w4 109708074145223494 87189272983045814 216498301069887550 241577717932165222)) (.seq (.w4 111963902822782846 95071233758142522 278737401119705622 175575370692367654) (.w4 87189139834344262 301531969397525686 190524884670548370 124064075296611461)))) (.seq (.seq (.seq (.w4 83108018834181914 290307312826781418 256916291447626189 130395089019148498) (.w4 82967277100404166 136313116013431098 124067592922765523 134336292726182742)) (.seq (.w4 204567555070433490 186132206848514354 85360076372118030 59886002538350802) (.w4 318843088484501150 173323566457621770 74245675971057442 86203612213873070))) (.seq (.seq (.w4 15696441324802718 257058798465746947 82964944922024414 208362910489841386) (.w4 15696441323232338 261143634746843195 38639117091544462 18788461138214934)) (.seq (.w4 25973026613035530 133493293840139922 82685806369115930 15697394806229306) (.seq (.w4 211996438531874 6968032773872302 83389511029165850 290273494367017282) (.w4 175292701648817346 137996605820834630 223000395061592510 217934266394675386)))))) (.seq (.seq (.seq (.seq (.w4 216495685378708350 241577717932165222 111963902822782846 95071233758140086) (.w4 278737401119705622 49475040507136002 114492345574295954 301535426936378230)) (.seq (.w4 87189139834344262 6973890981561727 118853829210213710 230601847217133670) (.w4 251571595533028122 96901186068880326 22870462777855338 492587663163998))) (.seq (.seq (.w4 177118410455712962 117452282593350438 175575370563261394 208365289793065790) (.w4 169383109998484562 190528921939813082 284361154041152913 58337400724063854)) (.seq (.w4 38913926268126618 266066023717740898 9219540549404059 45389641981167002) (.seq (.w4 86345075591023950 169382732041882838 270111965508734318 108868055877358966) (.w4 301674493609315446 82971825454782686 175575370477406510 41872871174769890))))) (.seq (.seq (.seq (.w4 12007078381686126 59048595766968326 14144399143248267 257057028937155658) (.w4 285769628437250246 34701010139417718 181484459701243218 41870826724987946)) (.seq (.w4 313924169907244398 48739562760378630 49751486005844370 120686040656053514) (.w4 112381437887450474 89864513525189750 115343578075562426 100278662453467398))) (.seq (.seq (.w4 223000395077061354 87192687511933822 50457888029214782 119560187925693606) (.w4 138002687420204414 179234729949991982 301539571675895586 21743957004552939)) (.seq (.w4 33432113693131278 82686957454826042 167696502197651770 119419407572734630) (.seq (.w4 261138416121710907 266065254953197718 175292229018257038 169242372571598050) (.w4 11717060844131022 12157298 0 0))))))))
def a16 : List (Nat × Nat) := [(1979,4868335426861331022973951053201472),(879,190088385879646234350663222780388537776620734561624069),(1273,21925033674222123065236281926627542864208255778847),(45,154165771615305379893365729363391893508522097246347272),(1584,11155924515718005875758155628363938),(1520,178547590389801552980178605165777433885866748911384469256381054993),(1727,345767098685137433592112506856993027539083),(125,27041058772423852903121402443185543470817650966544),(2062,10345889800786588567134882494841895037122278802442127193284614),(564,856063060211280857218239150835100334488393923178796066666367324045317),(351,92569977196204260669450019816785009151835503249193675758590222365),(1353,448400122498859482630691095198348302887918683560881643163459059567350012059050013),(358,7012865216377645558164975068488552199714569435749862871247652091185987589),(2146,12756027098567337345404520973875552634658435384278373776990213),(698,1509861514953240457178820007608529478570199738074004024775635049373725),(590,82284920845323391954032992981361708826717151714456120191575261190),(154,1544908917559601209281277684407242409623133466896447545349),(92,47190758062261263166654668736385155084)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167689084607208585 55944007405638306 264240452098130442 211623800936926) (.w4 13054422127935858 177829068763891977 85782400628362218 173604981301905698)) (.seq (.w4 85610963635997906 174165148032370350 241018689212582158 78182765095883738) (.w4 175290962186012342 115478607607829374 228070950924421182 8374436792047986))) (.seq (.seq (.w4 30365038835733158 228911330953463185 58061161299383078 212285240968598) (.w4 242001768403764062 83108233571274034 169240354005519698 74241686017086158)) (.seq (.w4 41870942638250034 119421297398973742 119560187902495862 137998456760247002) (.w4 13062604206445614 38639447801273597 6967431239238050 58195506587734730)))) (.seq (.seq (.seq (.w4 120684202550827334 181488776056473938 271030765279056550 83529471202757989) (.w4 30336773609947142 255094967714250950 119417036665721894 138002687369610202)) (.seq (.w4 9226273753633838 211555092601214 70724215004929162 13019276410554878) (.w4 87194658684603510 46655755189555914 175290051538914670 181627275801338586))) (.seq (.seq (.w4 21788328484475942 48774028755673801 45395959865345242 112241576607288678) (.w4 266104575258594602 82973019377306961 15555119810939390 119416422547915046)) (.seq (.w4 116041059290515646 46655755189553582 175290051538914670 181627275801338586) (.seq (.w4 278596217065378854 293475848982176402 118149127971734466 84654975818730858) (.w4 68475628063497642 223005007889239286 59885646039157118 98307899512261130)))))) (.seq (.seq (.seq (.seq (.w4 120965295062058394 208367149460296574 169242372571598034 138002687368303910) (.w4 179234540848354350 114637335091415470 50498776204910318 82827656200784185)) (.seq (.w4 187823366296407366 173604981347521470 111537360941289298 6973908161438063) (.w4 211890303470914 261145880774908926 118857973783273758 106893809741275866))) (.seq (.seq (.w4 187539740640479194 111541690379474126 175291052243487522 255091995649708922) (.w4 181766677718698414 252098537602878758 111220801559010094 274798336312020006)) (.seq (.w4 97187710832446674 298299663079378170 169242368269292410 21780159431905106) (.seq (.w4 12603974557303101 211129864488010 252131899752383082 84657286517425090) (.w4 114777089143411542 223004007279696578 60449137197255218 190489730338982178))))) (.seq (.seq (.seq (.w4 167834619854261574 181486538312979102 173327419040535414 87189139834342586) (.w4 311390195040847230 225392932374091047 242002209746557122 124027423298229110)) (.seq (.w4 90002506484876114 59604922710428866 117030890428636142 82264577406738026) (.w4 286613434854739578 136167593850506358 117454305395147702 9226275048986074))) (.seq (.seq (.w4 175575366315084954 208365289793064162 74242549331070138 181064308542212526) (.w4 29203477827359778 12173962394141770 15701114096779274 251323002996164899)) (.seq (.w4 208365289650330809 251571226368705091 169525260529245826 96898381464802070) (.seq (.w4 136307674352652062 38632812101044514 5699874721170006 182049501293904030) (.w4 173603233250086738 74242549331070138 82296725207319262 214839360162308289))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136164905142262790 175292559712521442 134303922782667198 124062520693555398) (.w4 285774348561489978 91129961183122542 116463057134622034 107179429357884330)) (.seq (.w4 173323665184988102 217935499206660934 15694890753002706 118295208471368330) (.w4 86345874623236802 173183073792986087 231302738739141554 22736171982723466))) (.seq (.seq (.w4 35678132306511474 8514624488276798 124060308813454474 79455033232787418) (.w4 60450271244651030 175573287548552602 87189139834346578 166985508825137886)) (.seq (.w4 169382732090249890 136309430840659062 114636033769802018 107215983883786018) (.w4 116319549163503749 100000885562606094 109286213849126226 178529088361929854)))) (.seq (.seq (.seq (.w4 96901370890228542 237500985422089334 99855629655807358 59604162421394570) (.w4 211604614101016050 35680515973906438 175575581085467642 255091995647610082)) (.seq (.w4 175292211999083706 182365769687175818 100134866954558045 101119900471722150) (.w4 226100231996375566 35860659948162306 124061429650755353 8374436982751726))) (.seq (.seq (.w4 124032362415066746 136031314526149422 230042483685397806 29204336705346222) (.w4 134341382256132854 208365371506100434 131660008427297874 167975314256101822)) (.seq (.w4 290310233519100622 60167885713380633 113507161695651494 295763278500795774) (.seq (.w4 116038426406755826 167832115703516346 48202732607474978 173177662145370318) (.w4 774732643893782 261568746267017462 25833113935482310 167975288442785438)))))) (.seq (.seq (.seq (.seq (.w4 267162920699499614 286472985119623550 261562780413266446 58062265077012910) (.w4 211623812072642 183317053516350602 116465870274499302 130400917298943038)) (.seq (.w4 112240782025623742 175574176556976834 114637043126178622 74242549233948722) (.w4 15692318022502830 131663590482580174 169562691226764670 214835782454549833))) (.seq (.seq (.w4 208363236668547178 256602897349804766 136166477356274890 116043507424365542) (.w4 131662581291619134 240140974988661622 99856046263179854 59604162473298566)) (.seq (.w4 77759843948496550 112947570514266278 124067000342743002 182332887265643758) (.seq (.w4 172195884010766358 252134481206248082 175575370442277826 114635982268992738) (.w4 131660008427296818 118435945944777150 60168674834615406 178813453712824494))))) (.seq (.seq (.seq (.w4 190037578789884790 274932773107469266 222300594666146150 250166449808542686) (.w4 120262694365891694 175290051604975262 217937298721808762 311384353977862206)) (.seq (.w4 109425709008524262 50461268262455822 125047159007021386 114772209904455142) (.w4 278031119713640154 49473069115970606 208371053641012086 87195375993034802))) (.seq (.seq (.w4 237460838149202578 59886758484708122 269022021958438122 117455164489932330) (.w4 173323575044674514 3870759987778374 126036779633417082 62281885676016502)) (.seq (.w4 213431740500451039 44128051034265890 44546702881264554 182466173209215586) (.seq (.w4 272680075647585514 52566884515520754 175433452048687390 112665657432018146) (.w4 181484515361625890 169236947976257982 43749202 0))))))))
def a17 : List (Nat × Nat) := [(1719,1551066594631910074636841987379577100106594672316272173110),(1925,149675399089211970442069907284757374979460897867956240),(590,1226140869339159011151870745855244176592949618487888838662),(2139,413078734130054611549372731446099148698034510383431759),(698,170160127251517061030492217430382966153221),(601,5192928284428498133143082019143834),(358,22107821762193041804991149757398294844665759023168),(1785,460108950835324584753011387280073576128524),(144,5776298651249715599952938511226329553275559948),(761,128719931380944562317271679290434242099477220685914117),(1579,2843689420111262231098992968519665147920531590),(351,21925033674222123065236281925483840228038636208159),(1975,815637128757076788081788943626880675271728857097239464586832022929439),(333,10454062188644916057806887360094407915807877920285999944749816607367550991391358658611520686623942495342457168149951795044358)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114494093737264437 223000395088202118 217934266394675386 108197293682398078) (.w4 276199629545740157 117735229691893346 187399213605260522 118434013377927758)) (.seq (.w4 276201493558795818 95071233650396258 278035414636365494 175575370473211626) (.w4 74245676058350406 3874127087602094 135887592085851486 109426447955759990))) (.seq (.seq (.w4 86349383551880226 136730019817917558 117452282610916830 173323575044674514) (.w4 3870759987778374 126036779633417082 271734452720833398 73115352219065941)) (.seq (.w4 86063514649397279 185142396161198510 59604506071336998 226378627356362406) (.w4 175575366280221910 237496678503319591 73401075014767818 304770580932790298)))) (.seq (.seq (.seq (.w4 5981719158134750 633333730182838 38915094706458238 261141912212931670) (.w4 175571049940721210 87189139792792802 3874127087604774 137998272187010398)) (.seq (.w4 271702206100608046 179230701264768790 301539571675895858 212167478401212703) (.w4 223990788744485806 96197133552782382 60449304684202318 25550659559165566))) (.seq (.seq (.w4 217937358853311678 96903110237162846 241965485686202746 7252058846988590) (.w4 217236540299609014 41587934251778466 272256840879898886 136729104977696750)) (.seq (.w4 278030930735866142 3877833758282406 126034095335997886 87192343723052822) (.seq (.w4 301533610165078078 255093056504537746 179267844181663470 92400030387869585) (.w4 175575366392419290 49506333631779654 74527374377031145 173604981301774914)))))) (.seq (.seq (.seq (.seq (.w4 125016949264682114 115616630633078478 125617539194230434 175292379416432142) (.w4 46518866101080958 39054672367392994 261139597202228862 95604407724741670)) (.seq (.w4 200061567580965186 277473259151886834 264660418283375858 112245545272803678) (.w4 102949487764507938 87469536607276302 92679125850720706 92259327227665662))) (.seq (.seq (.w4 178812384280513214 100276970343962494 90989176456153770 92960257219824674) (.w4 100981035597236206 60730045200008886 64811599870756518 78889458989729602)) (.seq (.w4 94507386004506366 116043417284055926 114635982397579642 181486460980893746) (.seq (.w4 278595405278155466 112950680002922479 253403716962552790 99997333601196442) (.w4 59885646041122722 75648712901723806 496006622020010 308150136010509674))))) (.seq (.seq (.seq (.w4 117448253887550246 173323575044674514 113651880650937158 181766677584090154) (.w4 175292173253280002 267301454769097910 211602501027170406 175292173250142522)) (.seq (.w4 119839489885380655 284503472075115878 100278202873354830 116884328852163214) (.w4 111959354477582530 175432966754599858 214578786800510 296463993925076042))) (.seq (.seq (.w4 175292173249482070 38913930574111098 311703517202160894 119840735223679473) (.w4 299421319346325158 118293284279885230 113786734039868058 73822591790817514)) (.seq (.w4 173603233160038122 169241947369838370 9083115077702350 301535418293882198) (.seq (.w4 17669244311737607 89863624469186974 89899569101087302 120685039914392493) (.w4 26389703038143822 87469304755719506 31352941393545666 34418586056722289))))))) (.seq (.seq (.seq (.seq (.seq (.w4 89864577946159294 90988858572612166 60731011613394642 100419271046399670) (.w4 230602001863215906 229055487231984058 58476982893740518 211116999770462)) (.seq (.w4 43137348038492174 172479502312871122 178529088224434410 173321758273639290) (.w4 169382693448258374 112241104087089410 33012272114503018 137999466207841606))) (.seq (.seq (.w4 175292173253284910 19638812079006074 42855267645592358 12033435359182866) (.w4 174305729930040014 238027597678450882 193305970583212950 193341549954800434)) (.seq (.w4 185002256770991981 175431922870062090 310364656631876834 119985917957183882) (.w4 90008656889580902 169382693435284562 15555119669117186 208367394346441070)))) (.seq (.seq (.seq (.w4 33008488098111986 81524727493627206 67346343540624586 86626636565517450) (.w4 78746269208873274 193305622625455294 91270694374147930 95211820769019582)) (.seq (.w4 177827556935666318 15558529877874922 108021956023356578 104641653412006630) (.w4 65655904543902486 190067796998556170 120826559019292542 116750879877438050))) (.seq (.seq (.w4 189365939187556850 175434628728556854 173604981419348862 113652172710549282) (.w4 181766677582648362 111965526179616007 185001478486461738 75789145439805470)) (.seq (.w4 99997058581334562 290134190468335946 58485254931680374 187533972436484110) (.seq (.w4 224413641251951814 175434727510313830 208367149513642878 137998276481848362) (.w4 289326441184826414 126594794596277565 290169135230820210 223001288396966421)))))) (.seq (.seq (.seq (.seq (.w4 41871204769760143 115759266497234222 290172167643661198 257481547887872525) (.w4 290134191377161646 62278591385509918 25826121651260898 15841233221651646)) (.seq (.w4 313915086146964642 71430054496502830 311390895117112182 137998577176221474) (.w4 299386003132978222 211599821020798674 91410508577574562 100981035597236402))) (.seq (.seq (.w4 64811440952772254 62986122805577538 116040943285503718 181627267285848902) (.w4 137998276483158686 175292667180028974 115764021035566463 60736453250321510)) (.seq (.w4 99712525625655722 187116205262572778 117452282518511070 208367149513642962) (.seq (.w4 169382684858322078 15692507146293074 112239416238342254 62278591556518351) (.w4 109426289032005818 237501914141362458 25547404052205182 236372144335031442))))) (.seq (.seq (.seq (.w4 5708095490168814 234820505763643810 267334881398562934 211600632731339542) (.w4 136729427126714830 116750879877438050 120401400180449518 126034546146739582)) (.seq (.w4 137998224943679470 175434628785706030 311390895061668734 255093056504795966) (.w4 179232659809574638 87897792278988783 173605045689977966 64952178472851506))) (.seq (.seq (.w4 100277455522040934 91416353879033526 62986122805446302 175291425874970590) (.w4 118299150275154750 316701863801066310 493554268833266 14848262542000138)) (.seq (.w4 273949083789759866 117031551779148970 96905159062788906 118431646794190622) (.seq (.w4 91411985929935554 59604171077519538 64811604160743102 78889458989729602) (.w4 46106366 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1962,380153842556567531021838857865101762242068549937021068),(519,4728291583391492975097627629448114266549829672),(518,22107821762193041804983720001247245825887482167360),(521,1416179296603417872823834920707867015578682447020884820004),(1273,2676395712185317756986850820981904742877233183),(1381,5780769021525600947680370806243333),(1238,6133290255481000043483707950035625352958853259),(1373,941272550276708089830751252097357582789964685863247836812739772706410251101667422),(770,104043220185770628986123223808533802027004655542513486990589858562454973513748),(227,23386724906005651247512881386250490560163295264832),(1899,129364397674610656955179147),(507,2676395712185074335883351041179931953978671135),(1712,37388716065442864404342749439296389192),(1706,121237042997813063462712974399658107007231198719246340),(351,567452925229886440941078896256118902526498622435123898914341775686535689903614917633803087285818160476353919209678364676)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94507386004505981 208367140870360206 135041462031027386 137998667337110390) (.w4 306742546612127103 208365470124281634 125890699203772674 187254194130034851)) (.seq (.w4 173327152715997770 181065429720044358 118293700825517906 81381571936195538) (.w4 114912354748139818 110409506780154986 87893720445420486 136304899599310106))) (.seq (.seq (.w4 187256951339548678 237641749795118190 116746937108333694 117448253952295022) (.w4 173321758273508306 255093056448041798 181199793485843642 137998663041487898)) (.seq (.w4 135038635946869182 73820306761518586 12737810048131235 170649407994398238) (.w4 44967249111749366 95075404249109270 136306939886896822 217938359578992770)))) (.seq (.seq (.seq (.w4 182190234384793858 33288025930665810 111960049125395962 235246244523478270) (.w4 14715067135891722 60165282814954590 40469280131456110 236935124479968746)) (.seq (.w4 175431678042906786 173604981246595966 181199793388722226 15696441336599578) (.w4 33288025962122586 293970778301206270 353022700755941 291124404577959942))) (.seq (.seq (.w4 116047029310783570 120260662817002550 293970778301203838 20486193000817449) (.w4 31877687510638146 124060106723229702 70721041031692706 213010348516382986)) (.seq (.w4 178529088228625366 112665657432019834 9084218993350434 182049471121264382) (.seq (.w4 107069649995891134 25968225078283897 29352513260292594 633333854306474) (.w4 306737817593381794 92679795866147082 92256681524794582 107037317544086774)))))) (.seq (.seq (.seq (.seq (.w4 99997333490441250 60448604620917262 76070938236356262 86772819931891818) (.w4 78603787838229354 173321758273637558 9084218862539590 137998641566519038)) (.seq (.w4 125891193126846910 293934399915494082 11303154834281334 293649141187154682) (.w4 5699874721169826 25825417431160746 15701200113435562 116042270410476890))) (.seq (.seq (.w4 135037897208174370 49513613659672058 294919193085415193 116890513534948890) (.w4 22597667908687530 59046052891918678 116041669099980254 166988871790300950)) (.seq (.w4 169382732090118814 175292211862112894 218812660250255738 295760538340623509) (.w4 114352797926883950 117169862574675350 186128891111211946 267338326185807518)))) (.seq (.seq (.seq (.w4 218780581119466218 78323201942162210 59604171077519954 64811604160743102) (.w4 199780478995859266 62137523180214978 116041729286539230 113649020291846974)) (.seq (.w4 175292383603265302 78923672794898810 286333823911005249 187819914319169206) (.w4 212165180424001730 263815976134446346 208367141038530690 214716355513530))) (.seq (.seq (.w4 38357861252006230 295478736907206826 15697351825887902 286367857214557690) (.w4 20486420636441629 53274656388355578 114492199754076902 9081066443836546)) (.seq (.w4 21041373505852106 35395845541266422 633501269432598 135042737805656418) (.seq (.w4 225993063789433506 225958055520443389 295478736907207310 167834572443028986) (.w4 112947738011015447 116047111067602158 169237106878516410 175292383609426638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 269725172647101423 192321937618568146 211605292786453462 109712433495870710) (.w4 61715486807755302 75648721476322998 116040457956957614 217935439001228094)) (.seq (.w4 169240950776859806 91449532557885886 247807692329523721 211606375114021645) (.w4 99855101322005606 221457685729184550 117167521752618918 12461201490247698))) (.seq (.seq (.w4 306174764546985194 131660927550300278 136166477173295654 78886813244004630) (.w4 49474344766739150 135885886981079298 175434628783605742 311390895061668734)) (.seq (.w4 278596217060135742 75793744379746354 310257775371290278 173602576022837218) (.w4 303615416141679798 70581785356345950 173323566580305210 87189139834344262)))) (.seq (.seq (.seq (.w4 119108568930125546 62285807139496510 74245676025975670 296890994383227310) (.w4 238202109724400658 177827294979099914 90990194343352190 59885654629091974)) (.seq (.w4 199778846908679986 70863221673632306 173605045726284414 181628379586172706) (.w4 115480656274330318 104359232682953134 224413503832655822 173604981303478990))) (.seq (.seq (.w4 74244572186217658 123815740329101742 99858958321519373 59609174808531866) (.w4 303648817136869982 70581785356340670 173323575044674422 74244572186219334)) (.seq (.w4 308007627997022638 204114011979719282 61713764648422554 43139486947672078) (.seq (.w4 318846043601963110 181628087531014722 137998276481847966 209384098928989230) (.w4 176422685909256973 241581325654758602 59605227662280806 278737401260476086)))))) (.seq (.seq (.seq (.seq (.w4 175438391116764990 181486289184428926 74242549297385298 62278737443097006) (.w4 296889645669517714 75648219012995378 318847628429824806 175434628782951690)) (.seq (.w4 208367149513642878 137998276494691514 62278999437022254 227508749370041191) (.w4 82967294227712534 318847585291667126 209350486424489394 87189139793056638))) (.seq (.seq (.w4 37656480265735642 276168526443120826 76070457246685498 128144440337045090) (.w4 78603787849766718 74244323230421878 59605566970042175 211602578359257754)) (.seq (.w4 15977284902787682 229051746398964982 38632824999320830 46513746344607770) (.seq (.w4 23152027755810058 252135125533262466 118299129691833282 208367149513641186) (.w4 169242372571600946 25826478186237778 215510432821743130 99994163932368034))))) (.seq (.seq (.seq (.w4 109283976171159566 117453132970398502 173323575044674514 181629513544831814) (.w4 181766677584089758 175292452418817166 83530888607472643 33428733458845214)) (.seq (.w4 229051681830278806 49613205217024394 59602968456003930 211598820185014298) (.w4 5559304742050402 116047171122826486 255093056504795966 167694260199692338))) (.seq (.seq (.w4 175292349404352338 298610554079480974 105907728192965581 83530888441044506) (.w4 33428733458845214 49335247844873878 45107556871897742 181487831212819754)) (.seq (.w4 99261954576290506 249324851004382798 83956760345253082 111396468917344666) (.seq (.w4 99856441397938918 190067796998556170 224128013102552958 298578054041767346) (.w4 96901186049481730 201642424755359290 0 0))))))))
def a19 : List (Nat × Nat) := [(1760,699662753556987245017453584834269439844357),(1273,326708460960092082017010625144034192523295),(879,181106453535878980060344600184016761700078490376331294),(2204,92569977269768537460191094295458312975762513999477676574559674384),(1487,815630956005647688696502205505360910345575227592171451940709398200337),(1432,40958697873282751790768013863342747267499114381002810495871513015071161851287655373176029475039418205305378214810859669263884293)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 37653667086667289 87190651576066674 175434628724230206 173327719805555582) (.w4 179235842284131142 310299479508455250 224407744166304369 308292900849518386)) (.seq (.w4 120121600319096586 175575370563259942 181766677588022078 65375632168100411) (.w4 70869990683779650 256499498409495166 223000395052944014 119136437900616254))) (.seq (.seq (.w4 175575370563264390 73818713238606662 128143645948549091 306074150806162746) (.w4 120824952732064521 288308014329825218 306035822436484874 178529088337945142)) (.seq (.w4 175290940772915170 173604981302039418 181766677629310754 69883990711902779) (.w4 59885620277348998 199778846908160630 87751758960330470 175292430951319510)))) (.seq (.seq (.seq (.w4 211570195463082874 59605889269834234 33008874577011186 70863221673629230) (.w4 175292177554672254 137998650181751622 68193769628734510 175431257289328286)) (.seq (.w4 62141696963220294 63017145359600254 119562430131150545 308148315126171390) (.w4 181487350096528306 70585397488981034 243585043719850430 64812497516041773))) (.seq (.seq (.w4 69879588260351338 70585200013810146 292490570377791934 42855916132047242) (.w4 114349890062057478 78044776481361086 207237787814400766 116742040973024346)) (.seq (.w4 112239154314289650 238340858640141638 243549107878433746 119136437900609290) (.seq (.w4 175575370563265082 114637043126178622 169382693435282474 217938565745020754) (.w4 69883990755284963 64816886970258386 70582528381355774 175295106720271670)))))) (.seq (.seq (.seq (.seq (.w4 173604981302039418 215157982401992754 192321250423807453 68753314833570202) (.w4 75788956453766874 128144908632918118 92401009717613482 175575370566274314)) (.seq (.w4 208365289793065790 181766677582517290 61753922516356238 38632812344188157) (.w4 5559304736407562 113510807040529098 92255801157682854 224411352051944694))) (.seq (.seq (.w4 116043417284055926 114634122548417342 269060440442082342 237462706403347529) (.w4 61996742832362374 177123929646237358 69175376870448606 173605050065684150)) (.seq (.w4 55944930875903106 59047775452209506 69176008219104542 71008623542998094) (.seq (.w4 169242372510649506 62278737441788622 118291007923882034 308146352147465138) (.w4 175292430903482146 181486538312982906 55663452649463439 128009874877259006))))) (.seq (.seq (.seq (.w4 111960101636476478 181482531063531930 60449523760173770 126842400568842434) (.w4 15974497464682826 284680205581746318 82827892634226209 126878760734230846)) (.seq (.w4 25969685215775866 78605338453411758 46515623313344234 284645017103966774) (.w4 37652816614066082 255092244722815646 26389126313382774 82967294272146974))) (.seq (.seq (.w4 115336482698497458 167975314264099318 33285564957263922 181766677595365682) (.w4 208371255390438654 275221360609529382 58344470171524751 191051146885137630)) (.seq (.w4 313359072525361506 190210600365138230 275215691171301814 308146150282560998) (.seq (.w4 208365392820765618 169383110059956274 215118400024153938 175292431129452270) (.w4 275256811273265530 5145605002299889 112943026259165354 178810541810982142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 77760539857455630 75648712886388390 128144908632918434 175575366162521742) (.w4 217935499206660934 137998272186749990 215118399960192046 78611089380811378)) (.seq (.w4 61757074972418706 233135066383585041 224413641378304806 175434628782951690) (.w4 173604981419348862 137998276494694178 177795693537858606 173601837311007866))) (.seq (.seq (.w4 251710039578549371 246509714636347334 301252732153829858 86486779430901994) (.w4 226379834265379062 71712555922823174 256495917286885550 63411037031831566)) (.seq (.w4 73818696051263934 175434628689889002 173327719805555582 217935499163145030) (.w4 169242372571599846 278595405278155470 245659649287496306 127972329188563102)))) (.seq (.seq (.seq (.w4 126881213261355902 181629513544831806 247668342212072102 89581462265730185) (.w4 67913395199740234 91270269152856602 100699500483118782 230601426337860390)) (.seq (.w4 224411188839257298 175575370566274314 114637043126178622 137998276481848362) (.w4 301535418297947182 55951265981369462 46515116456738978 255093056562593934))) (.seq (.seq (.w4 169241947369968678 37650729310555986 228068979556713182 354388608221706) (.w4 108438928498825622 114354515883400122 208651441932670334 60452070638947862)) (.seq (.w4 188101384909294670 177825430833798230 111400759517190378 104641653412006630) (.seq (.w4 61152498213653270 59604162501216074 237779038347662618 123361629235383414) (.w4 15980957173616186 116742041071979682 25831262895282542 175292430957740970)))))) (.seq (.seq (.seq (.seq (.w4 173604981302039418 217935499206661922 137998233532175402 301536633764123694) (.w4 130822897927884327 251709786270008266 137432672125787422 60732364554571438)) (.seq (.w4 118574750690380922 187539972682745810 296892580171551950 175434628782951690) (.w4 173604981419348862 181484489722631970 169382732090250282 87751978084929362))) (.seq (.seq (.w4 38640409068144394 111964465205021942 303789563175305858 116043408653230042) (.w4 181487642185110342 113088118972289738 69428038002083798 60448896823658386)) (.seq (.w4 114350976875433214 132085635659269542 202593094155308722 208365470124280954) (.seq (.w4 70585019572492338 46517349880498622 43286108535194878 634824125121762) (.w4 494365820388438 169242368350815314 110375161044602706 111678137183309094))))) (.seq (.seq (.seq (.w4 59885654663433210 97322092829280210 187957868574476178 233138498028639450) (.w4 175575370563257982 181487642152735550 70585397488980682 58515220762790334)) (.seq (.w4 194432879683902553 58479989362991414 175297812464476726 181628379673465670) (.w4 215118400024153938 22140241886250966 109148263840025870 59609801728918154))) (.seq (.seq (.w4 255375428968451286 116743063218624382 112665657506075430 167975309974771490) (.w4 96903307811427022 114351595323296799 23012724702906038 68190283078633398)) (.seq (.w4 173607661440795734 167975309974637754 63407785582858954 22590142891199507) (.seq (.w4 193587904914326758 60450893817382382 116742852783709274 109143341748259858) (.w4 109180532045191402 0 0 0))))))))
def a20 : List (Nat × Nat) := [(2204,21925033674222123065236281925483840228039106035776),(2017,329432215662394915996689843694766740561936),(2174,181107367186259391260202294994621290656118670616674320),(1693,4471628844521052334793001029471085915735679006),(447,990420041069691903977314197643),(671,2509126511735629440870394503353339080094236688),(1528,11300046053438542159283110591057687205698972609094832053534736),(488,675962414168982076700603162629),(786,154147487882386319509012670),(1822,11196489330089015642328377559441438),(438,179609875859211298264496417541088408940987866700840989),(1575,2746553811982074647726657234111046571329351003714131968134),(905,758333253191299173421879754934060432928701296160131733268796090335261),(2109,54736343078469121073035162324533726832401013270195992232789014136582995943441),(2158,444694549486844447673940347124992129156627167419945957225208888548393525727969309),(772,815633425869587251971209237557988775008955379493756400920481979801630),(775,2873619864618666953443643801636694515514017538517488823654978360519443565499942711446089240197680659514657728828568210964358973324623877)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131527938260537101 173323575044674422 167695368238994246 70585397488980646) (.w4 106013844983581118 236231905109412506 132226841122245750 114355787263705542)) (.seq (.w4 106192342798502078 5841303771747162 211598828830918302 187958478414093434) (.w4 172479532378035418 175434628784397330 255093056504796030 167975309974768826))) (.seq (.seq (.w4 113088118972289742 215576582752765910 44121891995845865 19634522484310638) (.w4 167689724829959426 288697104922383014 130115847524255378 123640286778956582)) (.seq (.w4 99855634004773990 59604171063493062 69878308370192522 494700821545310) (.w4 38915996532539410 261146486571992150 70580999471567910 188099688367720894)))) (.seq (.seq (.seq (.w4 137999955832804570 264697329227863086 86626636565514509 152349372796575462) (.w4 180641207159034106 154182529283854546 155308403421810874 156152798288089250)) (.seq (.w4 156997193154236546 157982308328869978 158826698900181050 159671085176393750) (.w4 160515492927442942 161782108848984046 162907978692104150 164315323511672758))) (.seq (.seq (.w4 165300460161666974 165863384346070914 139968158910320670 208649496361897958) (.w4 82407123205952354 193586818442397914 71711069788767934 244956504085039278)) (.seq (.w4 237781413323804338 36240197695642714 163896881984505338 157561358612501726) (.seq (.w4 96901186186189034 46523070841032806 296895002474125294 127439949713573642) (.w4 175293251286271706 144753804858432594 217937036674144034 138701920973820966)))))) (.seq (.seq (.seq (.seq (.w4 169241625239687006 137998276475294586 215120702120858670 311390195040854642) (.w4 34132673260527994 126600893662173126 117730068118315378 216387472592144794)) (.seq (.w4 78181863274912622 256497931611998322 73825611170125838 175575370473211626) (.w4 217938359578989374 181766677584090154 124765718391490518 45394047392519030))) (.seq (.seq (.w4 496440354997622 43141625890409594 224411188884478434 175575370566274314) (.w4 37650729299022890 25830678611167190 46514339232126615 42855916218946342)) (.seq (.w4 22589064813412366 33145063893178518 169382732102964262 251710456252892395) (.w4 114358273933640310 191338523183614142 17101990933759106 22871068109242886)))) (.seq (.seq (.seq (.w4 211117026250254 183036931421831182 42855877487039562 172480984010917066) (.w4 173603233250221074 217935499206661922 167975309974770726 181766677584089802)) (.seq (.w4 87751977950710926 125186784134760202 175292400879209154 44121230558397487) (.w4 22167797274706582 46515116456741906 112245261785695278 25831537529654794))) (.seq (.seq (.w4 87751758968720870 160796418115438550 175434628905637858 173327719805555582) (.w4 179235842371425094 181766677582779038 117452238623448814 256498245144617526)) (.seq (.w4 73825611170125838 175575370473211626 217938359578989374 127721948660305406) (.seq (.w4 112242318737642358 117452282644863458 173323575044674514 181766677620396870) (.w4 175292439495118334 23152620368730083 308153202762391782 137998650156717858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 191306835982357550 35538601899789502 60447127079552286 43425342735974422) (.w4 252840161421493450 114637043072570234 181766677584090154 78185512884864778)) (.seq (.w4 70305996909251774 97319992589746830 261146361811634066 39091772380222278) (.w4 232991880519156597 22595541639823366 217235934817484810 78185513896315070))) (.seq (.seq (.w4 256501865802043186 39058215744110866 233138497955103278 120410325246217334) (.w4 33009506098808574 123782746611846818 127721424690284298 167975357339209214)) (.seq (.w4 175294080276172626 301533610165343098 208367149513646738 179235842284134126) (.w4 238764119163048999 175293989998632098 112665657432019834 97327198646667150)))) (.seq (.seq (.seq (.w4 173326087719946814 74240960095130438 99856285843949454 213008007718704330) (.w4 173323665309375478 78152151620588358 248337205995965334 303646536433604494)) (.seq (.w4 176842042317020126 175290807405190306 173604981302039418 63404916481920186) (.w4 68190283298539407 236829446812930878 134333960582666325 246505784830269790))) (.seq (.seq (.w4 175574228107599882 52849179749190882 134299739490029342 246505784865003462) (.w4 136026375265782170 247066960964292386 118574750690512026 76070998377170950)) (.seq (.w4 213008033531370114 92397294504451194 173605050021385170 68050696699972738) (.seq (.w4 73818713272031282 78610685688745758 127583822512064958 236758460786348918) (.w4 223000395226352190 216669518734887490 78603787838234626 70585139825939322)))))) (.seq (.seq (.seq (.seq (.w4 68050696699972030 301535418386026026 91693722871570435 68190283251386294) (.w4 55209686258881450 252412691966139274 45389453028171934 33009299880086818)) (.seq (.w4 293792932304953503 136307927524377310 65235444466910974 60452465811069410) (.w4 117450839487748006 173321758273508306 63404916481921862 217935894169456382))) (.seq (.seq (.w4 110378824645676702 96343600540093550 60731170525875302 187957052510373542) (.w4 97325378478740698 116744699466680210 294602040731702134 312936533659425198)) (.seq (.w4 35537940288308878 774084230186178 23152027742568454 174444789043495554) (.seq (.w4 70163094881373362 60448587419945790 45391132325909786 116043417284054306) (.w4 114637043069424454 25825417285796778 87757097575320922 127585184016697098))))) (.seq (.seq (.seq (.w4 191866182590729886 263816633137693314 114353369238805634 193591774769253610) (.w4 78183082927655686 60448604616854294 70300525120390814 97322092829280194)) (.seq (.w4 116041621910259602 114637043069424454 96901778698600530 233138124298851546) (.w4 175575366223857418 17492365838717758 95494536975680342 15976726553369810))) (.seq (.seq (.w4 18366394972835050 25825417225765026 130396708287876442 181345779502093174) (.w4 43002323032382675 95494536075510406 15975038607887814 5002441030569194)) (.seq (.w4 17100165570166906 230035435458330786 82404202572746362 60734065413654746) (.seq (.w4 90426759086541770 60448570255935662 187822005985153982 188101380700835074) (.w4 197629838 0 0 0))))))))
def a21 : List (Nat × Nat) := [(775,52926815550257247427764691630563000070424310044195160437878031535967692079134),(2172,38883407733445102429179139974626516997),(314,38882454460193729767561468286219862021),(2189,386279307041469726351925026845),(1289,326708460960092082017010625144034662350912),(1832,22107721378891476997300305391195476848721347567646),(483,2698696457384213508074650171160947705806323742),(1682,2509131955754978817859162586428669098007289886),(2048,20554664014448338576053180985681584804730851541021),(1258,313097166547002632094432922071333059256350),(1268,11802330662679967470537239307111173524602155293725044553007133),(766,188590895076740526775056883370454662407181160280055838),(1350,96273316649343992008224980291857718917887838446299808368364339229),(1634,86069825201573397761657926231829790732),(1507,7199130569581637962915659840778621956153852933196416889647340315541928207428733741974529987044635599249309171130196951282690711867675216513635137625234006914187272)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 96901186186188685 2885906814799646 178532777564507482 135046418440061866) (.w4 70582528381355918 181485138142367274 175434628819653606 173327719805555582)) (.seq (.w4 255093056448041798 77869667369950958 102676697447992358 173603233253231490) (.w4 109460482150566458 14712279476149825 181205072007733162 183319454365026471))) (.seq (.seq (.w4 247495929381983282 123923501065375570 112663900792229206 55774783772104482) (.w4 8234824556414518 273528520720323310 181068204234966502 255093056471634974)) (.seq (.w4 55943410647794610 296470226007556442 120972412038615714 175296094719247282) (.w4 247525616262909154 257064029720347041 138002154851865686 124486511107836070)))) (.seq (.seq (.seq (.w4 255090239007821582 12175500000140895 167838502417012562 136868223257874258) (.w4 273530861434244866 247529842381230966 263108990226471185 216228138652366)) (.seq (.w4 59041753758502738 126461277026846174 247490719533174190 118011551630036238) (.w4 267339558644553454 61997704958774034 59605386553395370 101122962783667886))) (.seq (.seq (.w4 223002113064504006 175294630144316378 173603233250349946 114638469087693954) (.w4 92115566076824806 70863492303881998 73818713238603738 186695400714505254)) (.seq (.w4 225399817286653198 71285923776366690 59604171077388810 200483182909131142) (.seq (.w4 175575370563259602 114492105064254074 58196022025619642 52848728907648866) (.w4 225426549108704210 137296182413301837 217171927993530 292808573131490430)))))) (.seq (.seq (.seq (.seq (.w4 137290470059345550 75228317145433010 126175322485361954 78603787838235026) (.w4 116187998712828790 113794761426011918 310933525249984482 97040587917956006)) (.seq (.w4 103655971317683014 17812198013572939 260577162661790846 172619689871343634) (.w4 280842111146201910 173605045726288414 182047409611282210 195422319896208007))) (.seq (.seq (.w4 112801103518307014 9220184781167854 181205072087288986 255093056448041846) (.w4 177824713548433122 218321325706646394 49336858572956318 211125767701698)) (.seq (.w4 12033435434682574 117591632761915758 175294788862807194 112663900792492922) (.seq (.w4 74242549213894434 181910785556974858 132089745682406458 175436982373912210) (.w4 185284449109349190 132337940163142302 274236511673060326 81278319849314502))))) (.seq (.seq (.seq (.w4 178953018660164862 137998224942240462 117448958161258586 104641163792811746) (.w4 313777711466089418 93949469803874366 245800426627992122 103656057185175722)) (.seq (.w4 175293899777445050 177824704957975370 185426938922865530 291256513721567875) (.w4 208367149520854962 171207560635517771 8805131971927490 58054585466684514))) (.seq (.seq (.w4 211116970410006 18226065252483606 183738402633227502 167834619794232370) (.w4 130815583567810386 120827168990760778 255093056506366594 117026724222668006)) (.seq (.w4 299562555107908142 313777728767985854 74241922118912170 60448956773501826) (.seq (.w4 185286257262135950 94686804071879494 263817612439134381 131808403849805830) (.w4 94649635390820146 89159928433806066 245805219891317950 60167657918762078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 306321545219738250 175434628726066050 208365289793064162 94370140374895802) (.w4 71005535415503418 204248010566993886 263812428399969646 208365392874116094)) (.seq (.w4 8233166699268739 290694976673220162 249180935234851566 59042264890672382) (.w4 208365289739457398 182190234384931922 352215418832127 33852612257323946))) (.seq (.seq (.w4 120967910945792086 181064334479000830 208365392873852754 14568110362625279) (.w4 265509301394931722 169242488474899454 218949930160846 223429638368070962)) (.seq (.w4 225818898726589530 175575366160023966 252105452504157410 132367411015785262) (.w4 175289914276253038 116186581459602562 173605780111168662 35255005235938559)))) (.seq (.seq (.seq (.w4 5986589557981202 138001995861917858 311101238294389323 208365392874111390) (.w4 173605780111166694 34695902353134242 85079898549061838 777584532719238)) (.seq (.w4 183175435537291414 244816664397939970 124486511099847242 175289914101141166) (.w4 116745270719614178 85644059692173210 185427097758271150 38070647061975934))) (.seq (.seq (.w4 263820610277415102 124663755980215110 55099115418224197 249180930939753946) (.w4 182188482029618438 269689593998152758 294211726088667502 169244614569565514)) (.seq (.w4 290553702403441007 58758272908592194 8655379156500498 183316989069426930) (.seq (.w4 167829848063546454 131801690826542930 120404711723962162 116604614837077246) (.w4 209072735279451270 93949396737788690 59604218344835770 68471874112784046)))))) (.seq (.seq (.seq (.seq (.w4 308992718449609414 89444762132488710 116043417284055926 114638468998566726) (.w4 92115566076824806 113792910151328122 311383851273226210 89482360178811282)) (.seq (.w4 263817633865080385 255093056504798446 291785371218023454 225531835986413106) (.w4 211649559593482 238629909987791658 181064334351209186 255093056451187578))) (.seq (.seq (.w4 45388628293651686 249465060250787907 290556756082627278 117027085006997134) (.w4 235814215240060074 93945673172722390 45390737006069930 306321545171899326)) (.seq (.w4 173605045672414082 185284449022056226 113788198598806138 25827487449024574) (.seq (.w4 175292387955772726 5560906768752707 112662736964099350 775848270863442) (.w4 14573221567731918 118152714224209746 61579031548988550 59041268388137582))))) (.seq (.seq (.seq (.w4 101123744529319598 308992718449870746 290558632992252422 126034052331802086) (.w4 175292065836370414 112665657378673534 94370144669865762 217933940176783930)) (.seq (.w4 70722750520565486 101650381771711122 120128201728527494 113505061653645014) (.w4 100981035621354598 42434180304281378 495443892699562 116744708220197422))) (.seq (.seq (.w4 116185155441333062 103655434468263694 118819513425531958 175289914238506586) (.w4 181065137629893498 201325520516849731 15129299331121682 238627590705451818)) (.seq (.w4 112809964035178758 114773824845319422 93944629464472110 60167657889007530) (.seq (.w4 181342141549578890 173603233250218870 114638469087693954 63545787136414866) (.w4 103655434468265118 235286831950110787 0 0))))))))
def a22 : List (Nat × Nat) := [(1548,39881403925792490480592117327152611392),(777,4766923392445296170177782797934731),(553,1695029517474169469604124649114559766000107527),(1943,12756615635227131678534131625172487005942819825147915547156506),(1601,4237314471934693773197367394672532805703147524),(975,348489523226366975715426332900247733256264),(2148,21925033652442057699737725195421974317998245675039),(1490,4766923396072147470039511421173899),(2209,470636048760999720051062416562324413339876098313825564620747428842946983297761287),(722,121237042997813061635004180446170623495818504124334087),(672,815637128706890626355475177653303466025580366446105761842097145102408),(103,12756554357109710364549649470520098547165239076995985846820869),(2194,66650769326335919881796053150147704406352295474889784962268102660),(885,701025264115163262104507957248353167878218514202687553178903131553799),(321,466920748813968968520085025591842976829186849247290823946088183707385175793041415),(91,4307202016571649266687743185608759385896187943682620863533888287738568709),(319,181105814218125149677446979810741088292047165117898759),(635,181107823905500639228691661734654865938325148973662239),(439,2019414624598960840301284523110311222380998746666686764738646844965796202185978351325230093541383),(2064,30091622838359753819115930060944592608864031457424466655035978996504774517264509315555335),(1671,12756296839484641864902818219738099168588001485329206845087760)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 235281562131697001 175297451931405977 12851206807031010 135604369057186730) (.w4 289574561600835246 60731307952639078 213968915990182 97047855052954158)) (.seq (.w4 116043412988955894 94368031631807302 103656744383089210 292350030555189918) (.w4 123641665269596418 183451322753027378 175434628859370826 255093056504794338))) (.seq (.seq (.w4 18333951750247114 33003484551382582 167973858218020162 18227280765029479) (.w4 130112858120591526 22139808183815834 207805672841610582 21042026204299430)) (.seq (.w4 18506986161504270 130259823311913482 255093056448040386 55944931033584738) (.w4 34411323279481362 167696502273284730 55943711262872230 130957240101050898)))) (.seq (.seq (.seq (.w4 111682474958458546 94791893349110882 101827178717187362 117026195924128678) (.w4 114071236931159766 313776586275494446 102247892059098110 94929272066868962)) (.seq (.w4 137998233469916094 173605045726289986 116182295125757058 63545787136414866) (.w4 70722750520560798 290590892394482954 114774396284505905 78041804255599150))) (.seq (.seq (.w4 116747173370332846 116182295049866710 74524084293538962 78041292274764674) (.w4 94927579833109694 5982513799300150 12464323658583286 138000720366605362)) (.seq (.w4 2885395567419314 120404711722520226 116043412988960834 114638469087695686) (.seq (.w4 92115566076693734 70722750520559374 290590892394482954 35123501822320457) (.w4 126452639771984110 116041622109887818 117448979722081094 182049466826296750)))))) (.seq (.seq (.seq (.seq (.w4 283240450151124818 235807540878314630 61996970389477266 44968524494341806) (.w4 175433490740220862 94370140371620678 125752530101537338 311276928159649198)) (.seq (.w4 126454018445088917 175292104707480366 58060988214645574 126593927023886342) (.w4 117026196067000178 93944629486356670 260578356701366442 249462749385921470))) (.seq (.seq (.w4 125186784308433610 126034258486300078 117447708314247234 208367149515608950) (.w4 94370140374895802 70864797927148090 9079944460208090 118891659153444206)) (.seq (.w4 291124052393791129 492750874412214 208369902675755014 77871574398342198) (.seq (.w4 131522956120097026 8663956321247887 351863321723882 5559304741781510) (.w4 175297099629011026 35294136614587618 135182534429444261 118862307269086666))))) (.seq (.seq (.seq (.w4 281869789595111250 120967520088826389 116185155499658582 173605780111168662) (.w4 229613218707833775 34415914563345546 123641922945360110 45004353265405594)) (.seq (.w4 208362244530709129 13165351450677922 223426559001695942 58758272941228202) (.w4 779341143539730 266205635689382134 45111955088545618 135748778623703314))) (.seq (.seq (.w4 167692258739162562 44966415812465314 58203873271192658 123919635553001626) (.w4 208365392741467390 199498952527256658 169382732089987910 307024906352362415)) (.seq (.w4 136874678529622954 120404711722520226 167693882231292846 208365392873856842) (.seq (.w4 199498952591740134 6552373146653510 6685286501253350 180081667424321542) (.w4 182049471195584290 272503167041213498 249182210840264710 6690277041439278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 77901663890509086 137998637272339514 116186581370473698 96621583783890166) (.w4 185427097758271150 48068197020046206 221452218195444094 352013611507186)) (.seq (.w4 311108320465453982 116043417288383818 185425186641221410 169241951651955422) (.w4 199498952647054030 19633555298947910 167977663737431298 126594158908347038))) (.seq (.seq (.w4 118997306764894066 103794909244231158 235809263178026258 100137590072871698) (.w4 101122962783405726 178810541720931014 175291271468881446 185426938913821562)) (.seq (.w4 63552178045651578 71005535615785010 302383996412430302 89159026570725871) (.w4 135325857607519322 109989132515973275 96900395884680838 295057379340097179)))) (.seq (.seq (.seq (.w4 203580962383136010 74245787821085390 222154213439770374 136448673715785382) (.w4 302377223349538306 113788426212280282 311390895061668726 278596217060135742)) (.seq (.w4 71043898112412858 310962923043100345 119560535897738058 181343064906863478) (.w4 177824713548433122 70901807773717370 310961282268471721 120967558502352138))) (.seq (.seq (.w4 181346612606604150 310933525088506934 101691023820128518 70870553126838354) (.w4 185287262280553334 70900721143321626 33856615170117077 131804834827796562)) (.seq (.w4 78746196066110814 245805219891317950 78041804287451114 209774653173204654) (.seq (.w4 117448597377851906 173603233250218870 116182295082241154 63545787136414866) (.w4 132189849656035390 175292190444560454 303119724349295842 228493318857490793)))))) (.seq (.seq (.seq (.seq (.w4 78746616045994946 48769068071461154 915165235189210 25825503065210890) (.w4 228490999702298706 171918446547895554 173321758273374850 137998667337108666)) (.seq (.w4 175575473573792290 131802038804062631 118152714496707934 112802993255287930) (.w4 99296678428220262 96619152735803066 60167095248292638 301813633373768498))) (.seq (.seq (.w4 308992718449609414 70867413669585414 311385234350216054 185425186508575558) (.w4 63552178045651578 137995372993779762 52715171305463534 45389642015773410)) (.seq (.w4 120826705131013058 235814215278857542 78041804287451114 209774653173204654) (.seq (.w4 117448597377851906 173603233250218870 185284449109347458 74240964370958970) (.w4 195810281088685110 249182391228764910 94647337487504150 120404569975229806))))) (.seq (.seq (.seq (.w4 112802993255288082 93948520599591470 101121721539562270 96759984905324442) (.w4 178816331534503158 10344684565239334 137998663042271198 311385234350216054)) (.seq (.w4 185425186508575558 63552178045651578 70898676829460530 4720867034734669) (.w4 17100165382734166 351850413752482 265509322867938394 255093056504798446))) (.seq (.seq (.w4 167975314256761482 192009325255267018 268884166274390978 119560535897738866) (.w4 167834572480648054 120830836889525723 275072441073572871 30617625924801834)) (.seq (.w4 359456711049738 175296494125782066 255093056504796026 169382732090249866) (.seq (.w4 48063618685963466 296182188145840898 12174486385399570 351858772870770) (.w4 18226065252483078 192041910111901978 137715624635077350 268922361645042662))))))))
def a23 : List (Nat × Nat) := [(1671,12756615631485687486956131118626757229627880581111176551964688),(2074,5753871323669815726026542046067760543066890252),(673,6681625210284735005007208098336059774712495376852408377803919067101503493),(2057,1226135630129653420020982150161140608394091560116039180296),(1694,17363138445550877456523066704021917898092703405155612866119843965618745104380431600559907797320474629),(2028,16543086333397408400550214702392829671994310220638331500329642553515417863094632247250651648673021959),(844,1557165144279057351179326181122840098423229685906058313735),(1992,10044503082019471700127130055423723293998396130634511486689287),(2211,1557165144279280369520347228824286286876669969806741536775),(250,690925157945898959681477003768329631729929914577971417364051691446276),(2002,856077047251059237279699227090411700631516568544134442144485702082564),(235,31583698815090365035806812759475724660462309336363065651459780345400426794091557712814109),(47,3673291950837284339050668710285578336719527704608440978910798136496590632326724263940),(2210,17363322041568999955243894204167124995772585956597004808133368268674710164269514597606510172047548421),(1446,42540427916453900539621590490751787066),(504,2676395709526618344315032002254412450630205471),(1623,2810068140358384134910528693687556375325016068),(503,1483635293433861236561442092917900566988608986592053534724),(1793,190088385812667765867714402555043778617441150516199429),(1910,2884990584387892431533789671181495257150326745654813447015384939789101463939300342371857176167825605576672368567736362715813407132549125)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 112663900792233433 167975310043191074 263814030661426651 136734215942242310) (.w4 268882645970128690 78746106084789502 313781426766941374 111395927766670154)) (.seq (.w4 60167121033038446 209774653173205646 117448597377851906 311385234350084982) (.w4 208365289793065790 185427295340793018 63552178045651578 278592123902171186))) (.seq (.seq (.w4 290807041988956874 14573221490398298 175292190444555950 167692262978950014) (.w4 119840198386289867 293516710053348058 58054224684189234 14573221527881338)) (.seq (.w4 120967554207384842 137677232997076330 175575366118607846 199498952613104866) (.w4 78751731310367558 134053791325949578 56507615815468394 252139750952730650)))) (.seq (.seq (.seq (.w4 173604981170053314 169379832937649954 130788006585896086 115617180549187774) (.w4 22730609961665898 58337477777489938 252135413142067406 25830936403313922)) (.seq (.w4 173321758217405146 74242570709702434 301815106741150214 100141584269642274) (.w4 175432356634495650 204704573204138686 209069144681809634 235809254543264442))) (.seq (.seq (.w4 178810064945482350 94366425283499158 173605780092815930 298436470554397899) (.w4 253827260868396422 58054224684189234 33854257432561274 136871380113490334)) (.seq (.w4 117730424552099490 62142913401130270 99293336918759982 93945196393076982) (.seq (.w4 91270153224784570 100841509281531550 97047708842134330 306465310603152062) (.w4 175296747467379674 311385234350216058 208365289793065790 92115566076824806)))))) (.seq (.seq (.seq (.seq (.w4 71008713691308410 268916318650435646 120404569969597445 111402494732869406) (.w4 177824713548433578 103656499796055882 173605045726285066 63548630423639842)) (.seq (.w4 115197307616856126 99573669462609194 95778108065123078 60167095248292638) (.w4 97040587816766258 136591820731517630 175290704513008062 173609194664956794))) (.seq (.seq (.w4 92115566076824706 71011265102157874 280841982527047647 260583635317620750) (.w4 182050299991626566 171356796875150394 352292596947210 214414119724711942)) (.seq (.w4 170088536955622186 117027085007003438 235814215273613502 78041804287449930) (.w4 126458060066850478 117448597561218890 173603233250218870 94370140373456674)))) (.seq (.seq (.seq (.w4 55841122584824378 56374252521849005 204706308416015494 169097984474158078) (.w4 45389641892303598 126597191415039662 301813633373769226 178816331534503158)) (.seq (.w4 173605049909974566 92118344942029954 175292387997320974 118151712465327162) (.w4 55665505659586766 170503473692607418 260583510888485618 137998662980146978))) (.seq (.seq (.w4 60167889922756106 173605045728643722 20336706698774915 351858772870518) (.w4 18226065252483078 238625692329514958 125047060222251746 114773825066962446)) (.seq (.w4 245807599303200054 78042336826957802 94930337202112182 125189855085790474) (.seq (.w4 103656499796055882 173321758273506570 185284401864708934 74242549187286166) (.w4 137998667330817534 34693317794242883 78744989181218290 49329977915411938))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56224633040995954 170649408035423790 126314784324524970 239609179659633374) (.w4 224834518041169206 96619152735805858 45389641806056222 126597191205062302)) (.seq (.w4 68471874112785930 116744699471143298 199500846785045070 182049501074760002) (.w4 116043417284054866 185425186510410566 74240964370958970 22132674235403774))) (.seq (.seq (.w4 493231918094098 257626636236817610 114774993136977550 111401223413243678) (.w4 94929272066869870 125189855085790474 103656499796055882 112665657433984266)) (.seq (.w4 94370140373456674 126033944902044218 78746440024822646 48769068071461154) (.w4 633325185998998 225820118381299314 117727697253368222 235809293357354270)))) (.seq (.seq (.seq (.w4 95781105952298806 59042432324274798 60167095275554058 101545956994387430) (.w4 301813633373768498 308992718449609414 306321231688049158 167693843576459982)) (.seq (.w4 175290704379971122 311385234350216058 116185155498087230 301532879945274518) (.w4 74241192121403150 72697085743308526 75508417796317194 90426011742046214))) (.seq (.seq (.w4 85781318127519846 62282456858429818 114635973624268986 78287859708005586) (.w4 293094592031558442 25828431421081318 207062025843441746 39907129110762198)) (.seq (.w4 116890934427452434 86346634842802762 59886638217107082 120543555277358902) (.seq (.w4 173321758273636162 94368031631805570 177405056640420410 131945606675631618) (.w4 104359717985293174 103801326027607138 21609927256804050 38211725179683890)))))) (.seq (.seq (.seq (.seq (.w4 292951749948674786 116883792088733362 52568280136883082 250305808776765550) (.w4 100278988849220762 92960257311315434 65237523182585526 62144545645987638)) (.seq (.w4 173321758273637518 116185155441333062 182190234285313234 192882143142809426) (.w4 94367297057524614 136446371662730198 203542970307907238 120512688255732854))) (.seq (.seq (.w4 131949845964326146 116042270533290386 126173325294245666 63546143710449446) (.w4 217937453267094074 278596070997300146 301535418249061010 60449137175076543)) (.seq (.w4 200483182909525162 74242549234862266 262688130754582083 181903218767895806) (.seq (.w4 33852530929637954 92679203311362463 103096234203090074 293087801683151442) (.w4 173321758273636070 92115566009062214 40468583368984334 120542137689252034))))) (.seq (.seq (.seq (.w4 45397080665694346 169383685539431362 203580962406604478 126175322378016106) (.w4 74241187789870002 311385234349952210 114637043069424454 92115566076824806)) (.seq (.w4 278596509015417210 304489242320013282 175297902642400598 137999466193161442) (.w4 15693851514669119 74243167716052810 113507672884190122 115624546197507346))) (.seq (.seq (.w4 118574759248463586 99292134218211618 101545033551911158 96759984896412474) (.w4 199500846555925750 73820152243099842 175434628689889002 173327719632802686)) (.seq (.w4 185425186508575558 63552178045651578 182047465274415154 249219409521480762) (.seq (.w4 213155286268182945 92679138736802950 100137564157577990 177824713548433578) (.w4 212967946 0 0 0))))))))
def a24 : List (Nat × Nat) := [(970,99565079193979100290461769214401648525483328131939539085500219397),(1995,181105814218125147516944406609493875532767662079967239),(2042,39549096929331209678435324328085168267),(464,1806572720375851715132656402070282283851587591),(737,5172616155800020784133890595217550),(1446,626471110423902185029853733003),(1424,22199120981724531446568458305278909395406869848128),(2151,56997437925115384182781521010086937370235593049414309779140179271117606830085),(820,2676395709526861765417019075174290622316544031),(527,103677082698379934259490641074722289322915003863455474706330894340),(1770,12153940323810191116104140175064335092987488398537130521108484),(1624,354944541120286916838212920413334777827810144119554067185030191076961744056530334960869016116267417450752518761813034322660985724932)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 96901186064554337 33010270413065578 175292207612494082 114635982215648122) (.w4 63545787136414866 74523663595278162 291259674624953027 61996970307164050)) (.seq (.w4 94935469688029190 177827007013520338 65374451240341146 175434628706927038) (.w4 185284449020220230 113647461110450810 287459904244487194 99258071890725762))) (.seq (.seq (.w4 93663751345998614 111959646490270818 55943844275522170 291262195914309794) (.w4 2885906668519870 97464750229228910 74523663595276994 208367149515476234)) (.seq (.w4 96937156379347514 312654710717093613 99293714785705978 96619126972943358) (.w4 97041584211036958 96903849015315134 311385234350218154 92115566076826438)))) (.seq (.seq (.seq (.w4 71011265102157874 115624953320410322 136869992941691406 101542576826813218) (.w4 60450314014367858 223004638581689694 78604140058713966 173604981428523902)) (.seq (.w4 217933939983848598 9086070015199202 301535418415124226 2893829868981458) (.w4 103661932756533694 116043412988954694 206497168995715706 288028811383739210))) (.seq (.seq (.w4 108019052516412534 100137671546571638 96759984718415534 131800746077393882) (.w4 249179848457652930 116043417283923794 94370144723346066 301538570892020282)) (.seq (.w4 309243051709630434 120967558583230654 116043417283923286 185425186510411554) (.seq (.w4 116746915740060282 173605780092816062 294957242258366190 175289592136929037) (.w4 284334350270401762 135745510269060582 56513109101846290 180073622793945506)))))) (.seq (.seq (.seq (.seq (.w4 181908797905371498 296745352997835862 113508373078409662 92679164478164242) (.w4 221735531679254230 72559282830908058 99574154628500054 60168061788031750)) (.seq (.w4 101544870339349282 96759984896412474 199500846555925750 73820152243099842) (.w4 175292035775661802 173327719632802686 114637043069424454 92115566076824806))) (.seq (.seq (.w4 278596509015417210 167834572424808418 263076590103368398 306604162604664286) (.w4 208367149460294902 117450603183279334 113404580736730066 169382732164046133)) (.seq (.w4 18227280765026667 170227852859218086 176983943689470314 78744503891987778) (.w4 77200991540677822 61997983978556014 177824713548433578 119557546508094614)))) (.seq (.seq (.seq (.w4 175434628728556910 208365289793064162 94370140374895802 117448902277794362) (.w4 119453217523310570 116751103449697965 132261600339104630 236231647556341417)) (.seq (.w4 118157958530145202 130117204775737302 78746105863146750 313780709465984190) (.w4 102247892059097234 60167657889008414 131523218155440778 112665657433985910))) (.seq (.seq (.w4 116182295125759778 63545787136414866 169382693434625182 114809769438678282) (.w4 211383288668277 116751103422697230 208367149460296566 236232007157910794)) (.seq (.w4 94792249848304422 255093056506371310 169382732090249866 177824713548434206) (.seq (.w4 221842593298977658 215240192624274 226102052881897302 130257671674860882) (.w4 60168332155753334 173605045728643722 353624191569527 33003299867792790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 286756607524668370 176842055239798046 78746105863146750 77204088190212654) (.w4 102247892059098110 94929272066868962 107172385630262206 173603233250217150)) (.seq (.w4 116182295082241154 63545787136414866 169382689140313246 74523663595277578) (.w4 130924552273330622 78041293155932442 94927455279055378 11757006980453782))) (.seq (.seq (.w4 25825606169333362 114775461296933862 103656134549766590 175434628726065222) (.w4 114637043126176994 167690656638899346 209034000090993314 312657120224285514)) (.seq (.w4 108019052516412534 100137671546571638 96759984718415534 99575417476944858) (.w4 173609194609513342 217934811862209686 115477276287377134 53559622032137130)))) (.seq (.seq (.seq (.w4 118576829457698606 78041151626614942 246786216099906514 296467696132229666) (.w4 15695002442599202 97047416814766918 120402766085163710 283100263388222426)) (.seq (.w4 175572415531256870 173604981428522210 94370144669865762 71010564965992206) (.w4 135178634822750926 115484311326231310 58060989436305643 216301034341878))) (.seq (.seq (.w4 34410795064041642 97469483284237662 175292125966175106 116185155498085602) (.w4 169382731992992314 120374660814930178 34411928938027190 112242323946414774)) (.seq (.w4 103233977918491758 101121721575082582 178810541720931014 131801665286903334) (.seq (.w4 99575898335944938 175575366337106638 208367149642222818 92115566076824806) (.w4 71011265102157874 43700477498854610 125614743266329314 352812281698390)))))) (.seq (.seq (.seq (.seq (.w4 52856408297766918 117730738078289166 92679164515388934 118580033664386774) (.w4 72559282931833498 99292679651789398 126595206959143782 101544870339349282)) (.seq (.w4 96759984896412474 178810610406591734 109432036730672678 175572415520507954) (.w4 173604981428522210 92115566076824706 175292388092741390 137998663041491322))) (.seq (.seq (.w4 220053892079342 96766380076240394 173603233250086134 125441236244174626) (.w4 86630948701405658 126314642485609690 51729292830907206 169096098883371526)) (.seq (.w4 208367141004975434 60168332225614902 95070018139785866 112241963203498942) (.w4 633887980425927 268175745931219754 214703789639407674 125048700984693670)))) (.seq (.seq (.seq (.w4 235808064830901502 108018378394507154 61997983978556014 177824713548433578) (.w4 126597002194526350 103656134706274162 173605045672413254 185284401864707202)) (.seq (.w4 63545787136414870 301535418300173470 206537566493254359 111960097514266618) (.w4 93100999006161670 101121721575082682 199500846589741766 137998641514357462))) (.seq (.seq (.w4 173609194609513342 217934811862209686 125752792054832878 301535418290609066) (.w4 212624704705571 126319053471419886 92679164478164490 298440611001601322)) (.seq (.w4 99292679680755726 126595206959143782 90848984436907890 97047416814766918) (.seq (.w4 199500846555925182 62278591409494210 173321758273636538 92115566076826438) (.w4 301535418300172046 47219207784013939 265509301394407434 260617002922745070))))))))
def a25 : List (Nat × Nat) := [(692,23295381055033101106301363687702148729066382016608),(2095,17363405492826194559785910212053274129092803322089475138200056964019644486970104661296184188838477829),(805,57450413462693622629758304638489408030741562703946057836398105633944514985989),(90,104497373991461382667038890104594129051216625369199235455642738693),(939,6681692618791306346136294335819666453548369589925921419266347864944795677),(924,815636306004798137956090617184542440177981336020987729881202327527441),(1770,22107888660339433256175046614129152986280569856029),(2083,99564978760351335199718092913050016027168457411153329450436108316),(1288,22107888660339433256175046614129152986280569856004),(2076,6681648797357833209268727170207722916332860586223375536743364897655717893),(1851,856077870656328147793512491824024910868704831086673480951763900547077)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 169242484179934445 58196722277913294 192043993206555142 214698644353782502) (.seq (.w4 78744503891989414 93944629464472110 78040829321349034 25830755892790958) (.w4 283238058749010062 74523663418335210 112665657433984266 94370140374895802))) (.seq (.w4 125752414090758714 293371152541913974 111960097486867982 60168332233608490) (.seq (.w4 116744699471137594 125189627472712666 125754480068468850 175575366337105406) (.w4 278595156331531490 301536719646037142 225363508649854946 208367149635797438)))) (.seq (.seq (.w4 59885902718143778 219910887633000338 211473727425890 118294976572496394) (.seq (.w4 62278591511594638 219340425844164794 103798027452749994 178671655390875430) (.w4 175290708665113514 173604981428522210 301532879945272550 113654023937656590))) (.seq (.w4 69038217175533539 177824713548433122 59886664110508742 175432442573954098) (.seq (.w4 185284341702790370 62278277860756090 94654832439495527 135745445968019902) (.w4 112663900792229206 239291804185073442 137433775929623382 70727900104559366))))) (.seq (.seq (.seq (.w4 273527300949611242 113927475778756522 75509349857562334 74242553454068642) (.seq (.w4 114494158230066038 58202765291783914 295338059706597794 15697476303651762) (.w4 255090389456326474 208365392873851522 137998632976583838 101121721575082094))) (.seq (.w4 306705061101114330 136730144312721854 117729797500636978 184156882780753050) (.seq (.w4 65092980384931246 97041584211036270 199500846608353982 175290442338339686) (.w4 114634122548417406 92115566076824806 94685356612323086 65380455502258981)))) (.seq (.seq (.w4 131523321317365522 181062216998523766 493232142483462 182190234410229182) (.seq (.w4 283800831444094802 14429065052100854 175289192442563874 113649020205863802) (.w4 279295257354245150 493876155850346 182049501216841150 113789288380862290))) (.seq (.seq (.w4 9087117872139562 282671896175120174 99855638204849922 60736586439527074) (.w4 56085184074942110 213964621021610 267901860220174350 116744699471143434)) (.seq (.w4 173604981246595958 94370144669865762 181202984502757946 137998667337110554) (.w4 181097126454037770 21185005911605825 59181640955363931 89582600443465062)))))) (.seq (.seq (.seq (.seq (.w4 119840614964468654 119560157848213590 119595106247185270 120937576392499285) (.seq (.w4 175289188410395974 172474764959097210 43036845933397190 37932427470903485) (.w4 38359141055661254 633325140508842 14992148401946634 214695491619193250))) (.seq (.w4 176838550511361642 235807540896533638 108018228041684882 109567255042656878) (.seq (.w4 60449519427716834 177824713580938926 117447708314244122 173321758273508214) (.w4 114637043069424454 94370144734219494 182047409432889914 87471237506864186)))) (.seq (.seq (.w4 115759266451622318 311390195076892642 173746808603386234 175579558261364462) (.seq (.w4 281801178488835298 242423353897453530 103234244387212406 60168332231117398) (.w4 116744699471137594 94650172320191450 116187298686767998 301536719646037142))) (.seq (.seq (.w4 87189242792447194 94690647972317622 181908798165029885 135601049195582550) (.w4 175575366231461206 169417920757042402 59042406569156797 175295720896924834)) (.seq (.w4 94648329675279590 267333915108904118 117588158114760814 116041012025690698) (.w4 93949469804529386 185427097758271150 92115565963318142 87190007400565446))))) (.seq (.seq (.seq (.w4 173603160362387426 93139683956825838 15416976235890313 70727900294221634) (.seq (.w4 273528907279044342 93098327712145538 87471881731511158 235809254572755646) (.w4 169380528703474286 62278230587673754 184157256282475066 60167593655732026))) (.seq (.w4 116747104728976186 113648655187252774 71004745163541122 217935546386424466) (.seq (.w4 278593296514747578 211554076172666 183456905982318974 137712111520782378) (.w4 175293710832962926 116182295082241250 167834572399119578 173605780111166082)))) (.seq (.seq (.w4 65096708399766958 60167168262343834 87190007381297978 185425109384234978) (.seq (.w4 301532879915389822 112662612341753614 58060094938390254 12038645325037574) (.w4 120402534250914030 135182534546231086 235809125740121306 93950431939069654))) (.seq (.seq (.w4 60167593467381474 178810541721193274 62278591403202086 173603233250349942) (.w4 92115566076824706 278596509015417210 87471009826933918 167834572607260642)) (.seq (.w4 37796456464222850 131523321317362662 48907439100203894 113365011202868591) (.w4 224831756421897526 181912259743779590 6484524736262 0)))))))
def a26 : List (Nat × Nat) := [(1851,1557196575333938897688751918660357793653119106322235113477),(840,2329514459159148877768150194242870221818033019010511249412),(504,326708460635573528358583898360878171947039),(729,329432381815899344498514394418505447604363),(2069,82211124837582974746722311),(2221,25412724130800638166453640737268961250782985118954645435547787),(672,22107888660336940689996757074539021442378291716100),(1192,22107888660336940913118130689564117500148041637917),(347,14246060541759639155388021816860283711028770297096607614716456689268400133),(1509,498001645303736009944554668895284048725276593296825708130830449747715874831051909918966997002466053057623112175524652852220330120336741245803866784718478123348509950732322209976598533)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 47).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 32 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c82c0f35150829f453c0a7714d6298c52c89ed12e4254048c08e811a422ec4550887110a2204428881f0e2a1afc34a860d0b6216102b305600aba150029e0538064a0aa8099812d01aa01b400b0014 else 0x287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd) else (if page < 3 then 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d else 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d)) else (if page < 6 then (if page < 5 then 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd else 0x2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd) else (if page < 7 then 0x2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d else 0x2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be else 0x2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe) else (if page < 11 then 0x2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e else 0x2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e)) else (if page < 14 then (if page < 13 then 0x2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be else 0x2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe) else (if page < 15 then 0x2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e else 0x2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf else 0x307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff) else (if page < 19 then 0x30fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f else 0x317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c409880)) else (if page < 22 then (if page < 21 then 0x31fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0 else 0x327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c809900) else (if page < 23 then 0x32fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940 else 0x337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc09980))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0 else 0x348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01) else (if page < 27 then 0x350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41 else 0x35806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81)) else (if page < 30 then (if page < 29 then 0x36006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac1 else 0x36806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b01) else (if page < 31 then 0x37006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b41 else 0x37806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b81))))) else (if page < 48 then (if page < 40 then (if page < 36 then (if page < 34 then (if page < 33 then 0x38006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc1 else 0x38827100e1f9c3e387a70ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c01) else (if page < 35 then 0x39027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c42 else 0x39827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c82)) else (if page < 38 then (if page < 37 then 0x3a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cf939f073dce7b1cf539e873cce791cf139e073bce769cec39d673a8e749ce839ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc2 else 0x3a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d06) else (if page < 39 then 0x3b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d46 else 0x3b927720ee39dc63b8a7710ee19dc23b8276fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d88))) else (if page < 44 then (if page < 42 then (if page < 41 then 0x3c147824f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca else 0x3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1a9e343c6678c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b) else (if page < 43 then 0x3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e else 0x3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e)) else (if page < 46 then (if page < 45 then 0x3e1c7c34f861f0b3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece else 0x3e9e7d38fa69f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f) else (if page < 47 then 0x3f227e40fc79f8e3f1a7e30fc59f8a3f107e1cfc31f853f087e0cfc11f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f50 else 0x3fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e54fc99f92)))) else (if page < 56 then (if page < 52 then (if page < 50 then (if page < 49 then 0x40268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd4 else 0x40b6816902ca05840ae815902aa05440a68149028a050409e8135026204b40928121023a046408a810d020a040407e80f901ea03c407680e501c2037406a80d1019a032406280c1017a02e405880ad01520294050809d01320254048808d0112021403e807900ea01c4036806900ca018402e805900aa014) else (if page < 51 then 0x413c827504e209b4134826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a0864108820d0412081410081fd03ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c else 0x41be837906ea0dc41b6836906c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f)) else (if page < 54 then (if page < 53 then 0x4240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e941d0839d072a0e441c68389070a0e0 else 0x42c485850b0215f42bc85750ae215b42b485650ac215742aa85510a9a15242a285410a7a14e429a852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d0912121) else (if page < 55 then 0x434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c12181430085fd0bf217d42f885ed0bd217942f085dd0baa17442e685c90b8a17042de85b90b6a16c42d685a90b4216742cc85950b22163 else 0x43d487a50f421e743cc87950f121e143be87750eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6))) else (if page < 60 then (if page < 58 then (if page < 57 then 0x446a88d1119a232446288bd117222c445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110b22154428884d1092211441e8839106a20b44148821103a206440a8811101a202440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f8a1f043de87b90f6a1ec else 0x44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c4898512fa25e44ba897112da25a44b2896112ba25644aa894d129225144a0893d127224d44968929124a248448e8919122a2444484890511fa23e447a88f111da23a447288e111ba236) else (if page < 59 then 0x45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287450c8a15142228345048a05140227f44fc89f513e227b else 0x46008bfd17f22fd45f88bed17ca2f845ee8bd917aa2f445e68bc517822ef45da8bb1175a2ea45d28ba1173a2e645ca8b8d17122e145c08b7916ea2dc45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22bb)) else (if page < 62 then (if page < 61 then 0x46928d211a3a34546888d0d1a12341467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a330465e8cb9195a32a46528ca1193a326464a8c89190a31f463c8c7518e231b46348c6518c2317462c8c5518a231346248c41187a30e461a8c31185a30a46128c21183a306460a8c11181a302 else 0x4d5a9a192982c705266ade120ba69e5856af5152228a557eca62558a2c3751e0b30965aa5e359a0b3451c7a38c47108e191c2a38447068e091c0a38046fe8df91be237b46f48de11bba37646ea8db91b6236946ce8d991b2236346c28d811aea35c46b68d691aca35546a68d491a8234f469c8d351a6234a) else (if page < 63 then 0x522298015c92c894a40a6bd380a96d57dca88d4bb2bfb5548a611568a7cd4d92ab355ce2b6d4b429e893c52cbd4bb8a5a14d8a47d52c0984d5e92acb57d8b30549ca4424a2caae525ba9a04acca77d2beac204b6a92055ad26d75580add95af28e753069365318aa6e58d2a5dd4cf2c3857fab2a521c2c9a else (if page < 64 then 0x4a6c9da9363ac96538e987937f2a0154ae9bcd46faa874bb0ac75641252f58e29bf137caa1c56269c1d2eea6944b68aa49639abd655aaaa7d552ab6049b0a32d4ad25fe4bf697f151026ee55dc956d32726af58ae91c9512abb04822af19544ab944c5cacb150924f4494a9c8133aaab14b6cb08d5d1a59f else 0xa7692a8289d4d2ab28960526ce4bda9cf55982c184f229e81227a71a4d52b1714c2a99b4dac97155f7abc04f7eabd95262c9748489381277ac98577a9d05607a450)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9205 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9205)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 35, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4131) : wantedMask i=outRhs i := by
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
            · by_cases he63_64 : i<4096
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1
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
