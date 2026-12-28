import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 44).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3980e403880e103780dd03640d8035c0d203440cf03380c803180c503100bf02f80af02b80ac02a00a1026809502500930248091024008b02280890220087021807a01a805f016c05101280490120044010c042010003f00f803d00f003b00b002b00a0024006c01a00640180058014 else 0x72c1ca07241c8071c1c607141c207001bf06f41bb06e41a506881990660197065819506501930648191063818d062c184060818105f017b05cc16c05ac16a0598164057815c05681570544150053c14e053414904f010d043010b04281090420103040410003fc0fc03e80ef03b80e8) else (if page < 3 then 0xaa82a90aa02a20a842a00a7c29e0a742970a542940a4c28109e427709d827109b426c09ac26709982650984260096c25a094c250093c24e0934242090023b08e823908e023308bc225086c216084420207ec1f907d41f207bc1ee07b41ec07ac1ea07a41e5078c1e207841e007641cd else (if page < 4 then 0xf143c00ef83bd0ee43b50ed03b30eb03aa0ea439d0e283890e203870e183790ddc3750dcc36d0da83670d8c3620d843600d7c35e0d4434f0d3834d0d0033f0cf43370cd83340ccc3320cc43300cb83240c5c3160c503130c182e30b842df0b6c2d50b482ce0af82bc0ad82b50ab02ab else 0x129c4a61260496124048e1220485120c47e11f447c11ec47a11e447811d447411c846e1144450113c44d112844511104431108441110043f10f843c10ec43a10e443810dc43610d443310c843010bc42d10b042b106c416103440c102c40a10244080fec3db0f683d80f583d30f483cc))) else (if page < 7 then (if page < 6 then 0x150454014fc53e14f453c14ec53a14e453814dc52f14b8527149051a144050f143450c142c50a1424507141450313e04ee13b44ec13ac4ea13a44e8139c4e613944e4138c4e2137c4dc132c4c913204c613084c113004bf12f84bd12f04bb12e84b912e04b512cc4b212c04af12b04ab else 0x18c062f18b862a18a4628189c6241868619185860d180460017fc5fe17f05fb17e85f917e05f717d05f317c85ee17b45ec17a45e517905df17785d917545d117405cf17345ca17205c317085bb164c5901628587160c57815dc57515b456915a0567158c560157c55d154854e153454c) else (if page < 8 then 0x1b886e11b746d81b5c6d61b4c6d21b306cb1b286c51b106c01af06bb1ae86b61ac86b11aac6aa1aa06a51a906a31a586951a506921a446841a0c67c19a4666198065d197065a19646561954654194c652194464e193464c192c64a1924648190c64118f863b18e063718d463418cc631 else (if page < 9 then 0x1ef07bb1ee87b91ed07ae1ea87971e587951e507911e4078f1e3878a1e247881e107821dd07731dc076a1d887611d8075f1d6c7591d587551d4c7501d0c7411d0073f1cf473b1ce07351cd07331cc87311cc072e1cb07281c947231c846f21bc06ef1bb86ed1ba86e81b9c6e61b946e4 else 0x214084f2128848211c84620e083720d883520d082b20a882920a0827209882520908232088821208081f206c81a2060812204080f203480c1ff07f91fd47f31fc07ef1fb47ec1f947e11f787d91f607d71f587d51f507d31f447d01f347cc1f2c7ca1f247c81f147c41f0c7c11f007be)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x23c08ef23b48ec23ac8ea23a48e823908e323888e023788dd236c8da23648d823588d523508d323488ce23348cc232c8be22f08bb22e48b622b48ac22ac8aa22a48a82264898225c8962250893223488a22208872210883220888121d087221c487021bc86021608572158854214c851 else 0x266c99a26609972658995265099326289892620984260497d25f097b25c096d25ac96a2598961257095b2568959256095725589552550952254094f253894d250093e24f493c24e493824bc92e24b492c24ac92a247891d247091b246891924609172458914244c912243490824188f1) else (if page < 13 then 0x28f4a3c28e8a3828dca3428cca3128c0a2f28b8a2c28aca2a28a4a28289ca212850a0f2838a0d2830a0a28249ed27b09e927a09e727909e327889e1277c9dd27709db27649d8275c9d627549d4274c9d127349cc271c9c327049b926d89b526c89b026b09ab26a89a0267c99e267499c else (if page < 14 then 0x2d80b5e2d70b572d54b532d3cb4d2d2cb472d14b412a3ca8e2a34a8c2a2ca8a2a20a872a18a852a10a832a04a7f29f8a7d29f0a7a29e4a7829dca7529cca7229c4a7029bca6e29b4a6c29a8a6929a0a672998a642988a612980a5f2978a5c296ca5a2964a582920a462914a432908a3e else 0x3024c073014c012ffcbfb2fe4bf72fd4bf32fc4bed2f9cbe32f84bdf2f74bdb2f64bd32f44bcf2f34bcb2f24bc72f0cbc12efcbbc2ee8bb82eccbaf2eb4bab2e8cba12e7cb9d2e6cb992e5cb952e4cb912e3cb8b2e24b872e14b832e04b7b2de4b772dd4b732dc4b6f2db4b692d9cb65))) else (if page < 18 then (if page < 16 then 0x33c8cf133c0cef33b8ced33b0ceb33a4cd93360caf32acc9f3274c8b3224c873214c833204c7f31f4c7b31dcc7531ccc6f31b4c6b31a4c673194c633184c5f3174c59315cc55314cc51313cc4d312cc49311cc45310cc4130fcc3b30e4c3730d4c3330b0c283088c20305cc133044c0b else (if page < 17 then 0x36dcdb636d4db236c4dae36b0dab36a8da8369cda63694da33688da1367cd99365cd95364cd91363cd8d360cd7d35ecd7735d8d7035b8d69359cd663594d643584d60357cd5e3574d5b3568d593560d573558d52352cd4134f4d24345cd163454d14344cd11341ccff33e8cf833dccf3 else 0x3a7ce9d3a6ce993a54e913a3ce8d3a2ce893a1ce853a0ce8139fce7d39ece7339bce69399ce5f38a8e283898e143830df43790de23780ddd3770ddb3768dd8375cdd63754dd43744dd0373cdce3734dcc372cdca3724dc8371cdc63714dc4370cdc23704dc036fcdbe36f4dbc36ecdb8)) else (if page < 19 then 0x3db4f6c3dacf6a3da4f683d94f633d88f613d6cf563d44f4e3d30f473d18f403cf8f3d3ce4f373cd8f353cc8f313cc0f2f3cb8f2d3cb0f2b3ca8f293ca0f273c8cf153c50f0a3c24f043c08efd3becefa3bd4ef43bccef23bc4ef03bbceee3bb0ee73b68ecb3b24ebf3af4eb93aacea9 else (if page < 20 then 0x4055014404d012404500e40310074004fff3fe8ff83fdcff63fd4ff43fccff23fc4ff03fbcfee3fb4fec3facfe93f98fe43f84fe03f64fd43f48fcc3f28fc83f1cfc53f0cfbb3ed4fb43ebcfad3e98fa13e78f9c3e68f983e5cf963e50f903e00f7b3de4f783ddcf743dc8f713dc0f6f else 0x41fd07941e107741d507441b50654191061418105f417905d416d05a416505841550534149051414104e412904941210474119045410d04040fd03e40f503c40ed03940e103740d903140c102f40b502a40a5028409d02640910234089021408101f407501c406d01a4065018405d016))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x44991244475119445d111444110c4429106440d10143fd0fe43e50f743d90f543cd0f243b90eb43a50e743990e443890de43710da43590d1433d0cd43210c643150c343050bd42e90b842d10b342c10ae42b50ac42ad0aa42a50a8429d0a642950a242850a0425d08d423108b4229081 else 0x483d20d480d20148011fe47f11f647c11ee47b11e247851df47751d8474d1d1473d1c747151c346e51b746d51aa46a51a8469d1a5468119b4669199465d193463518b462517f45f517b45c116e45b1162458115f4579158454d152454114f4535149451d143450513b44dd13344c512a) else (if page < 24 then 0x4bbd2e94b9d2e54b612d74b592d44b2d2c74b192c54b112b94add2b64ad12b34ac92b14a9d2a54a912a34a8929b4a652974a5528b4a252874a1527a49e127649d126949a126649952644961257495525349452464911243490924148ed23a48e523848992244885220487d219484d211 else (if page < 25 then 0x4e4538a4e213824dfd37d4ded3734dc93714dc136a4d993654d913624d8135c4d613564d553544d4934e4d2d34a4d253464d153444cfd33d4ced3394ce13374cd93354cc132e4cb132a4c9d3254c893204c7d31e4c753184c593144c4930b4c253084c193044bfd2fb4be92f94be12f6 else 0x5109441510143f50f543c50dd43550c543050bd42e50b142b50a9429509d4265095424508d4225085420507d41d507141b50654165055414504d4125045410503d40e503540c502d40a5025408501540150013ff4ff53fc4fed3fa4fe53f84fdd3f64fd53f44ea13a44e7539c4e5d393))) else (if page < 29 then (if page < 27 then 0x52994a4528d4a0527d49e5275498525d49652514935249491524148f523948d523148a522548752194855211483520947e51f547c51d547451cd47251c547051ad46a51a5468519d46651954635189461518145f517945b5165458515d4565155454513144a5125448511d4465115444 else (if page < 28 then 0x543150b54255075419503540950154014ff53f94fd53f14fb53e94f953e14f753b94ec53ad4ea53a54e8539d4e653954e4538d4e253854e0537d4de53754dc536d4da53514cd53194c4530d4c253054be52f54bc52ed4ba52e54b852dd4b552d14b352c94b152bd4ad52b14ab52a94a9 else 0x5615581560157e55f157955e157555d157155bd56d55ad56a559d55b5555553554954d552d54a552154654f553954dd53554cd53254c553054bd52e54b552c54ad52a54a5528549d52654915235489521548151f547951d547151b54695195461517545951554515135449511543d50d)) else (if page < 30 then 0x590564058fd63c58e163158b962c58a5627588d61e587161a585d6165855610583d60e583560c5815604580960157fd5f957e15f657cd5f257b55e957a15dc576d5d657555d057395c9571d5c157015ba56e15b756d55b456bd5aa56a15a456895a1568159d56655955651592563958b else (if page < 31 then 0x5c156ff5bd56f35bc96ef5bb96eb5ba96e85b8d6e25b816da5b5d6d55b516d05b3d6ce5b356cc5b2d6c85b196c45b056bd5aed6b85ad56b45a7969c5a5d6905a396875a196845a0568059f167b59e567659d567059bd66d59b166b598d661598165c596d65a595d656594164e5919642 else 0x5f4d7d05f3d7ce5f117c35ef57b85ed57b05e917a25e7579c5e6d7995e617935e497915e3978d5e317885e0d7805df57755dd176a5d797585d5d7535d497505d3d74b5d217475cfd73c5ced7375cd97335cc572d5cb17255c8d7225c8171f5c7571c5c657185c5d7155c4d70d5c29709)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x624d892624188d623188b6219883620587e61e187661d187361c987161bd86c61a18666195864616d856614184b6129845610d84260fd83e60f183a60c182e60ad82a609981e605180b6029804600d80160017fd5fe97f95fd97ec5fa97e95f9d7df5f717db5f697d95f617d75f557d4 else 0x666199766519936649990662d98a661998465fd97a65e197065bd96d65b196b65a996965a1963655d955654d951652994064c993064b99266495923647191a64659156449911644190d64218fc63d58ee637d8da635d8d4633d8c663118c262f18ba62e18b462958a2626d89a6265897) else (if page < 35 then 0x69e9a7869d9a676971a5b6965a4c6921a476909a3b68ada2a684da126835a056811a026805a0067f99f967dd9f367c99f167bd9ea67999e467899e167759dc67699d767599d567519d367419ce67359cc67299c767159c267019be66e99b966cd9b166bd9ad66a59a7669599e666d999 else (if page < 36 then 0x6df1b7a6dddb766dd1b736dc9b716dbdb6e6db5b686d9db666d89b616d81b5e6d6db5a6d61b536d49b506d3db466d15b446d0db326cb9b216c7db1e6c6db146c49b106c15b046bfdafd6bf1af46bcdaf16b8dae26b85adf6b55ad16b41acf6b39ac66b05aa46a69a8c6a09a8169f5a7c else 0x707dc1e706dc1a7061c177055c0e7029c09701dc04700dbf96fd9bf26fbdbea6fa1be76f99be56f91be26f85bdf6f79bd76f59bd26f45bd06f3dbcb6f11bc26f01bbf6ef9bbb6ed9bb56ed1bb16ec1bae6eb5ba86e99ba46e75b9b6e69b996e61b966e55b936e49b916e35b896e0db7f))) else (if page < 40 then (if page < 38 then 0x7411d037409d0173fdcfc73edcfa73e1cf773d9cf573c9ced73b1cea73a5ce87399ce5738dcdc7365cd5734dcd27345ccf7329cc772e1cb472bdcab72a5ca77275c9c7241c8e722dc8671f1c7a71b9c6c71a5c64717dc5b7165c537149c507135c4c7101c3d70ddc3170bdc2d7099c20 else (if page < 39 then 0x7719dc376f1dbb76e5db576d1db176c1dad76addaa76a1da2767dd9b7665d847609d8175fdd7b75e9d7975ddd7675d1d7375bdd6c75add6a75a5d657589d60757dd5e7575d5c7569d567551d537545d4f7539d4b7521d457509d4074fdd3c74d9d3574d1d3174a5d237475d14743dd09 else 0x7919e45790de427905e3f78f5e3978e1e3778d9e3178bde2a789de24788de1e7875e1a7865e18785de147835e0c782de0a7825e067815e04780ddfd77f1df977d1df377c9df177c1def77b9ded77adde977a1de57791de37781ddf7779ddc7765dd87755dd37749dd1773ddcb7729dc7)) else (if page < 41 then 0x7b61ed67b51ed37b49ed07b3decd7b31ecb7b29ec97b21ec47b09ebe7af1ebb7ae9eb97ae1eb77acdeb07abdead7ab1eab7aa1ea77a6de9a7a61e957a51e927a45e8e7a2de887a1de7f79f5e7c79d9e7479cde7179bde6d79b1e68799de667989e5c7959e557951e537949e50793de4a else (if page < 42 then 0x7d65f3d7cf1f3b7cddf367cd5f347ccdf317cb9f2d7ca5f287c9df267c91f237c89f217c81f1f7c79f1b7c65f187c59f147c4df127c45f107c39f0b7c29f097c21f067c15f047c09f017c01eff7bf1efb7be9ef97bddef47bcdef17bc1eee7bb5eec7ba1ee47b89edf7b75edb7b69ed9 else 0x1fa2))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2689 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 1, refAt (2688+i.val)<8099 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2689) : refAt i<8099 := by
  by_cases he0_21 : i<1344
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
        · by_cases he18_19 : i<1216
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
  · by_cases he21_32 : i<2048
    · by_cases he21_26 : i<1664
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
      · by_cases he26_29 : i<1856
        · by_cases he26_27 : i<1728
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
          · by_cases he30_31 : i<1984
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
    · by_cases he32_37 : i<2368
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases he37_40 : i<2560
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
        · by_cases he40_41 : i<2624
          · have h := inPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3045, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2689) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3045, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 238629798206581249 302797992878609390 180500027313556902 348959218857086298) (.w4 146720530337409539 49189249009126770 287035342464812254 176556697451169730)) (.seq (.w4 362470545894080522 229904117131450886 20200818535897474 377674124857642330) (.w4 123360203256566790 248198130743317494 366413222876882630 238629798206572570))) (.seq (.seq (.w4 169801066382824430 179655155890987422 376836112129527622 346427532330378942) (.w4 78181807307294814 346996367275397990 294919106989064994 242706499862604274)) (.seq (.w4 52709481544353818 377533387305198118 294219547095148230 302806221918771958) (.w4 92819545675733662 122945318063377842 65799957851473070 78322493230876138)))) (.seq (.seq (.seq (.w4 190073633853081082 7952721784966982 34700872842019842 914933265137666) (.w4 51726531245838886 142929624982947150 96760667586236490 292105731879144854)) (.seq (.w4 190075854652776618 248335999193517490 242846154992320610 103940122057581214) (.w4 52709481575033006 364445204549149222 377396815805088942 180500027313556902))) (.seq (.seq (.w4 348970128272730570 34552129417161195 265084447464687282 378131147793302302) (.w4 214979401834762205 212731231461644266 210338616847570830 245945119794599750)) (.seq (.w4 215827232860215058 217234573392811734 218501180724680374 220471471203227294) (.seq (.w4 222441757387462262 223849106502784602 224974967756101182 225537883350570522) (.w4 257626004926305790 196405579743958498 195702935996274822 163472552292059994)))))) (.seq (.seq (.seq (.seq (.w4 44403358340285054 262127345358545882 362469966094337470 193590340321487354) (.w4 65800640763204978 94088845728224578 309559465297779686 312651974932371402)) (.seq (.w4 34410550014182642 19492294640993714 351863048306702 37507693880083502) (.w4 218924316755166210 308995012070679562 227086871900002694 123367930003921202))) (.seq (.seq (.w4 198798095553992946 192747560363037118 242701904005899974 248197971885367966) (.w4 366413222933891662 307583389366291238 42161999747422846 122945713315189466)) (.seq (.w4 376407921030009842 377574146608409046 35257521876176969 172897342372646294) (.w4 49751962980648062 37507397493003162 308999062244501566 51732574204139910)))) (.seq (.seq (.seq (.w4 244398111309370374 20199104646418982 377680571363295802 248054700276519946) (.w4 92819992405547918 72983569756394486 307583389366290978 42161999747422846)) (.seq (.w4 122945713315189466 376413912509387762 282817056365192894 179520216334273906) (.w4 369338985838480838 248198130620636914 348965618420090030 121113845211769091))) (.seq (.seq (.w4 369370926516472118 352378482787462 227368428485411882 96625200137574710) (.w4 113929782225472774 92819545690146266 122945318063381118 179801382337318322)) (.seq (.w4 42158452065374654 376413912539403250 377955001492941286 57635645823193054) (.seq (.w4 174728192642713394 312791320732303722 176562134939010762 18507549067383414) (.w4 154040945806354398 248341174638411874 53130027560537090 124345769469483994))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179514255010368090 211697067687938 348963479426245206 915186681290575) (.w4 350799723864594766 119417788374650954 61158528321652326 121246203090375578)) (.seq (.w4 4855849240698702 309279712369377282 331936790250855562 179517948736642386) (.w4 248195261838338166 349245259271045218 248336175439744298 53130027560539122))) (.seq (.seq (.w4 94225387034053458 190073633852818930 117591675637272390 118292639142880958) (.w4 354873212803416106 264096824207672926 121950384594293606 364722749523166302)) (.seq (.w4 1760793011890110 777794988612534 19923015408222214 281827389514777126) (.w4 248054524349975850 100698959264160654 94929057295436330 190073633852032474)))) (.seq (.seq (.seq (.w4 15834378554117958 159817294333285082 283842979179338642 121527819811367033) (.w4 364620830001923246 330804306045378149 267190351695741955 4714862626275342)) (.seq (.w4 118571361879523458 73826357156357822 166282092061332006 142923397254939650) (.w4 64811372287952738 331936790193970542 179517948736642386 121246203228530810))) (.seq (.seq (.w4 233414535362584450 154046421741936462 42150983220272010 323629473308283610) (.w4 108162242558103998 101965931713201998 53553489849812474 137576695454303726)) (.seq (.w4 117591675608305102 312796490733823678 108160524562271142 53835201049200106) (.seq (.w4 8238530294154742 34280262147054030 146718850999713854 15842771004621906) (.w4 39336207480071178 229197998466345078 302800324873627430 42150983220272010)))))) (.seq (.seq (.seq (.seq (.w4 179658982504211438 65796650611574526 53553489849288170 137576695454303726) (.w4 281972631651854014 373694404699685434 33707764757110650 2463745984626690)) (.seq (.w4 270150683513131082 38916761255879934 264104026692979366 324055349168376398) (.w4 52989298694621814 53130014664099306 366415851587836890 154042058107724190))) (.seq (.seq (.w4 42158456463367050 377398233144300530 118582821180346182 64643582088120866) (.w4 309978018379662942 249601580191654718 154040799518859958 227086863135342690)) (.seq (.w4 229902261617239050 179517948745290174 64918013318470010 297732757275348290) (.w4 44269557376684902 369930036791411134 42150983132581162 248200467270406874)))) (.seq (.seq (.seq (.w4 5146348074506630 353409268252686 229757680135635910 176531285489949578) (.w4 121246203369555658 38921571543492882 180357936761864766 169803544355343630)) (.seq (.w4 154040181128890958 100559836741444174 5144204980061666 353409268252686) (.w4 264097627294335942 229758148284322798 5808268209232778 7116827492155562))) (.seq (.seq (.w4 122093415490195422 6265663741037338 100556937577562318 232429579105403842) (.w4 122233435748375802 179517952895688018 226946134411385218 179801382337324026)) (.seq (.w4 179658982586388762 376828823753402054 348961387773766090 104641271359251451) (.seq (.w4 93277350377622094 146718975539355049 302807918270556286 248054524216808438) (.w4 137581552831896462 342199594 0 0))))))))
def a0 : List (Nat × Nat) := [(2009,25512372990629009699994570248821087419093126384411814213844997),(2624,23202754758747188284670745080954123322691546267653),(648,2832514539869445252994271240210133897653239825),(2003,7849891752438625222989975517503650),(276,289609888327117393013653124794297205412940246856097809),(2302,2832475061797726965421194964208929646877851665),(662,42041723984547729455352225892660232326),(2610,147775035869136671352236703805811722713576232449294703179743402585183172936170950837041052956398236480624463664218123)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 32728464905283785 364440209307795530 348963784422393006 332354063709284471) (.w4 166288710605808874 364443396164364610 94226594036918054 65798012169685462)) (.seq (.w4 53553313799932930 53411524000417242 323633510301763030 159812600187524378) (.w4 377393057781845830 324053575342950946 376413912548714670 120269724335187646))) (.seq (.seq (.w4 100004123751550274 100560167493369870 261004765342794698 104641271201073898) (.w4 179517952895688018 117315818575698306 377390360612901898 137576377624100962)) (.seq (.w4 376829807116882202 348970089549080750 122935345200409047 101965352164851726) (.w4 53695082036795854 250871567561205630 238205923709233282 138701706300300174)))) (.seq (.seq (.seq (.w4 376413912551199758 146695135527117214 119417788491038802 179795850291781586) (.w4 49337802582364606 74150487982906 271699109443080822 290835709807632326)) (.seq (.w4 241162467471329958 121673037136202634 137575771970542622 252697740365336014) (.w4 52990531341585830 105485515934337590 348960318308289098 112950594151950467))) (.seq (.seq (.w4 70018418823735094 163471070228450190 20197858985972342 122231576047977018) (.w4 376833372074613254 121533815762659562 73116279959660674 91974751155717594)) (.seq (.w4 122937415240852590 98589438996716274 323633446059312702 180499623529353662) (.seq (.w4 179795729987079430 57467597974608910 64809959211863350 48767397314103098) (.w4 154047014369956762 322257308409466694 120973885178717613 355019529343402526)))))) (.seq (.seq (.seq (.seq (.w4 279442389991498694 16117253534058098 49751296991232334 262827270290605538) (.w4 122231575970913958 253260729148578310 137576394808957990 368241354212969034)) (.seq (.w4 377391369858390898 229200906286862618 366413630956444574 323633441746392054) (.w4 118160608599675326 51581837044328126 174726199572234262 64813313581325726))) (.seq (.seq (.w4 169801057596933826 355292706661894691 41876397166100926 280423145737594815) (.w4 4722851265449330 113226094779374974 53271636927253658 137576394683391654)) (.seq (.w4 248760505324608362 154039038809807222 39347052409063358 368243244208165898) (.w4 169811060587172286 121106095947228862 4294724845373458 65657291865654754)))) (.seq (.seq (.seq (.w4 119426271087896470 4716211358866814 243553664629808914 90572599198030286) (.w4 69738210990034322 166292266905568962 322219757686555742 121533815762658314)) (.seq (.w4 180222087163481386 368241354212969034 323633446059318122 180499623529353662) (.w4 179795729987079430 252699342363503078 322264313674279370 329685063351739221))) (.seq (.seq (.w4 55384679196861130 290561325925076258 329962823273089998 91552547336953914) (.w4 101684461033032354 263815173075175110 253266943790226050 56227635390389282)) (.seq (.w4 118153998711069598 179795721397276110 252699342363503078 322264313674279370) (.seq (.w4 65098306277804045 54115675501692510 65796848192527534 53270756459874338) (.w4 122238933459740594 238909314855934738 252701889364437226 56227635458546726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 229335446210943850 121108283149421091 49469933940310658 51159642532937738) (.w4 85221881442272674 60871091930336630 247353680038006126 180503420383863818)) (.seq (.w4 348966189585602934 146719662947475239 72205127714170 15700783695069706) (.w4 154045743186641694 248760505324608374 41876989994277238 81844357810819802))) (.seq (.seq (.w4 9754634484647758 229191169463360906 72523111909491694 106477923877591646) (.w4 172898059826957278 251572737941249418 119417796893413342 67907957803261734)) (.seq (.w4 73256673850754570 276064604310013410 92683369406733342 169811017534999282) (.w4 117591675637275498 180503420383863818 91275848471743750 118158997906461222)))) (.seq (.seq (.seq (.w4 180219230917824326 280606016890280974 72692916444137501 48769184107669054) (.w4 230464674700665386 18090155325851582 36390920856994590 49329672966178226)) (.seq (.w4 70383776891014 243553664661521350 122238533999469354 41870603490368170) (.w4 229197998738180642 253401560893427070 56227635350672386 159817294536448922))) (.seq (.seq (.w4 117310204955528478 377393061955048454 166285012882624794 322219096069571130) (.w4 348970089502413530 101686234888571427 55524141280862194 179517953054935554)) (.seq (.w4 322219091777227298 253405576918673894 154042667983770626 91807545158867982) (.seq (.w4 90716811325539802 92683042867579830 56232338379180786 121247182376969159) (.w4 123224168665129614 65802882657226050 19492294702337026 37514965225375210)))))) (.seq (.seq (.seq (.seq (.w4 234405715228560786 123360027282188522 98589439064874014 91310444332910142) (.w4 280427552298827909 80862184765852994 285487680970236558 119979187876202178)) (.seq (.w4 107034147953253466 245523976808629078 113513080193359922 54960486820023298) (.w4 123360027310491114 159812917969099806 179795150084837190 229194708722457450))) (.seq (.seq (.w4 180497029559163254 80827066104093710 311530928134101726 52989272907123494) (.w4 344465884110456646 176563285957479746 496281349718162 61016794372316946)) (.seq (.w4 166289904732802450 324613802216859914 180218118488265738 179795150084837190) (.w4 246929105540417086 377395166611053430 322225478452186494 154040786778792942)))) (.seq (.seq (.seq (.w4 348969784674950158 251717710429069095 96901426490048930 123223464532584298) (.w4 265645297179888962 56086962259435270 53269734200116762 122231653502484490)) (.seq (.w4 368528266753153802 253260874944682822 159812600073362466 252699647249026886) (.w4 229335446210943850 44262632917148614 180355802427752802 94645975963083250))) (.seq (.seq (.w4 174727346305564674 121247947069267746 176557036775737138 367824476267020734) (.w4 278452077932642386 253546314179093258 56230113510494022 247353671534842138)) (.seq (.w4 121530426968712174 169811060471306614 315649651615666726 172896174118217137) (.seq (.w4 176560511617927262 7538588986704674 231021762060951330 2896343408377870) (.w4 142923396932632722 294530416779533694 0 0))))))))
def a1 : List (Nat × Nat) := [(2674,42207167473401530582099969400855838737),(2677,27118477298942854447610367284962629014062893284681653374033927),(2592,23478057609326864705733054084966102459004414853124),(2543,1940339077947834629014646602676836414294966279),(1890,1739632370828751945025991649197076882269503495),(2681,192333434926150560178743427333540133688143387165859844),(2289,180359078147221561846540924827851401698278518936444935),(648,2136243732545642145284100151453132026564148239879042850953544483983478247148045470258021628231688),(1993,12756615625498280721116182542887226275270960076795816743936004),(2028,57903029998214607613787776392003268695307732524266200902618984028194612559879),(2242,2201990512684163869316713028187518450134325209261535213905247436118197259875377890769389954285450199784603652),(2092,5020080721987386689621778474967337526919144531463740272967425437904784056731354018523778001900352578420117856531078745045366675439943687)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 163476224300097713 30048890530105394 271843308767091462 100700973661881970) (.w4 262828885198047510 121671323332452006 137576394808957982 247210885208672842)) (.seq (.w4 121534412781067114 41879236326922610 285497276015250338 159818655919449070) (.w4 348966314148958490 113930529523147531 28082517235146850 262975090357378834))) (.seq (.seq (.w4 240172254141811370 369652087766721290 366419884522020786 154042667993472034) (.w4 323633441690953954 118160608599675326 229338731742439910 115759875452282558)) (.seq (.w4 104085386454960690 285524944137947666 241163193314773609 276058209147887150) (.w4 253405559633415602 58478412054235722 258331337192442646 53552278683847474)))) (.seq (.seq (.seq (.w4 67768418606189010 243829307140540230 262977504128736010 285495626816620230) (.w4 20055708573307430 118575042904919386 180222087163743666 366412879297188570)) (.seq (.w4 154038897011788530 252699037578763114 348970119441885642 270006566042246951) (.w4 93944556352772806 91832828256127526 105485919666899510 238623239978290610))) (.seq (.seq (.w4 233422982732810754 4574112253026246 348966138007584846 295768716256256099) (.w4 119419540859851382 270154106579652682 53270816621005474 122233435713637194)) (.seq (.w4 118580239799753474 169805279642328094 98589438956999102 90149647755973622) (.seq (.w4 91523437251990510 243273529777523806 285487689591102794 291119164731232886) (.w4 280565661489498626 253268348378753510 159812600073362466 179795150339770954)))))) (.seq (.seq (.seq (.seq (.w4 252698861236063518 176531513123219914 241164778320757534 334183972910205550) (.w4 253260862047587210 179795150126650370 238628123263698494 20055094585895003)) (.seq (.w4 39481343034458894 312090454983385658 106338281655967730 329962823273090478) (.w4 91552547336948374 101684461033032354 243268478890608326 117310205178223946))) (.seq (.seq (.w4 253260823409528270 92680513185192994 154038897011788530 90149647915096346) (.w4 106370068652037102 120260796098351733 169805279516762214 252699638659092294)) (.seq (.w4 33285427769286759 282928646083379334 288722963851837738 305330000321119694) (.w4 250029556494835818 286196775926700990 8937859189900710 227227605090766110)))) (.seq (.seq (.seq (.w4 292005753550739842 33295524932297389 123787530918232198 123923118873846686) (.w4 329963519063689066 92120930577615510 53270747901528738 95914460277181250)) (.seq (.w4 291827233247530386 238627698002430926 56236143766475758 253405576690732466) (.w4 92680513175491586 154042667917453486 276173654904347662 230457639586824418))) (.seq (.seq (.w4 27514688225214954 159812492545164406 45215164380676170 265650644308394170) (.w4 118571477830403346 75367448383094967 194997723618808626 6122259166467522)) (.seq (.w4 197390325346140162 199219977297925622 201612591911736886 204005197935089262) (.seq (.w4 205975582903572146 246226586179802862 210760794950670122 213012672076257142) (.w4 215827507745331130 218642343414274066 222160879410157662 224975723669952706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176560511553439682 225391944473320598 250309270561691858 284788722403974094) (.w4 232006670831654858 224692277287917378 242708479658365954 146722076460652918)) (.seq (.w4 257525068847713702 287037889548325681 122939704628807618 48737191925975950) (.w4 223989100797297414 364721229205279270 70512671530366 63826403271581354))) (.seq (.seq (.w4 121671177431090958 81841085157938706 124343192361700222 253401436503348230) (.w4 53692994734857246 119427258742674434 142921623341963990 99572853396932458)) (.seq (.w4 286613924544318414 98590319383485170 377395230852974042 122938897048214566) (.w4 179803323430540298 348970089502413530 5565085943241879 82689272491611582)))) (.seq (.seq (.seq (.w4 176561185728828906 75367448581412315 195138461107163954 63402416927086022) (.w4 197812559463257562 200064419408320002 202034817262097994 204427427580679810)) (.seq (.w4 206538550037386942 208650840725853954 211183024596260666 213434897426618242) (.w4 216531208072402894 219346043741476894 222864588327426158 225116474043472086))) (.seq (.seq (.w4 225677950776967342 121246203090370562 223568378648533266 250309270469158818) (.w4 214281517097753550 209494831713681634 224691598638651146 119422757686678530)) (.seq (.w4 106327251971543006 154042667887562826 48456520364397274 67346584158405854) (.seq (.w4 163468845502629898 265653139679287718 276197323049207162 244818773197528010) (.w4 192750004198906666 106330838303972502 192605143542207886 192323625636795730)))))) (.seq (.seq (.seq (.seq (.w4 286899200432866286 190638800092729418 66501502162377386 252564922739787626) (.w4 122937415360258002 92679349191645938 193871956994231026 61433625287788578)) (.seq (.w4 88595870319446586 159818655858361818 124349072299725530 294639435981722634) (.w4 253403334945737998 53692994734857246 137578632602393562 121538308320203778))) (.seq (.seq (.w4 280958712302999926 74520953240620366 229336614368514678 82825349805151543) (.w4 113084073029995886 95356694469742018 119277957047591698 120120951723199890)) (.seq (.w4 43840468797129495 174728192719094451 258468058841809258 284783048729889070) (.seq (.w4 159812600138760734 174699099574701438 121246207419549278 159812600170751906) (.w4 922899616600346 284757718035923262 45678710355723978 211697047764994))))) (.seq (.seq (.seq (.w4 229195876835861074 9896398470191478 7811761964786526 142928508103755050) (.w4 27800131486557834 180500529824863234 5700012162226546 276197323090755878)) (.seq (.w4 27841487842512274 66788044976230365 163477181992471874 255519340615108658) (.w4 154040189742812458 108159682578548770 53272603303544654 368242028494521830))) (.seq (.seq (.w4 117310204955529946 366413639652676614 53692994734855158 2612364692757258) (.w4 70512912311274 376834613131681450 377395230971862050 159815146949254182)) (.seq (.w4 27841488044235790 280984240304630069 14849031371295726 118576408542254390) (.seq (.w4 229336438274854322 159811148463800322 62250744138367050 65100268911265330) (.w4 27691945615630954 0 0 0))))))))
def a2 : List (Nat × Nat) := [(2028,42540184507730709507389214892988940427),(2242,2854824818790839244557170752747884618171302034),(2072,12698211726816039901036560085845010210562181808135),(2582,104501643082743132128450444133453083265942288960457961209732513798),(2073,191583959097292255867851702385085338247221028250451985),(2586,702377368072239658894580507972738413232145),(2681,2832456005985179422578406420989847380024344593),(755,1226140119862203816835636400205912288507765324663285202955),(2677,12907278359289952357214041437716197082102318436291946542669828),(1357,3163394075396257581206863623095695904719577256599176183819),(172,113643749973274491781292073),(2023,183541264425889247569839121408109973475686053581559396382342723710872684607323640068704234409586617943282196428053738958324427538747137195591386203626233862),(2466,673462654964346545762172280846),(197,105736424055700586385936817141278205965841755384612104686415257604),(2232,33905990957751982104284726612566959125872087927728876011236247836963159943051683949266490344205303819),(196,13252943793021656749099403471794221948512933911598623849615592764796551196)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 27693740908282641 64818304366880173 346995658667008618 106610900445106726) (.w4 121668402911453826 73258563622472266 92115759229896446 53130027565254478)) (.seq (.w4 68188917327530634 117310204955527346 179795730093511686 53835441753758754) (.w4 137578632484554230 243553514419065858 71762747792146 309129899632959146))) (.seq (.seq (.w4 229198711549267346 163440401265400182 286893398219098162 66781967844052958) (.w4 27805242739068226 323485119134630022 154040799801581226 108158471413762634)) (.seq (.w4 53130027569186782 180501010842593506 121532308356795654 122239229794523910) (.w4 180222087278568534 137578632602393562 348970089502940174 96194414877377303)))) (.seq (.seq (.seq (.w4 174727342343393246 61154138830997302 265649102573608722 118578869691033534) (.w4 229195700777194202 377011196417087862 38352526843642953 299419489688035898)) (.seq (.w4 348959880347460586 376969007086871099 70512912702314 41870813719110442) (.w4 327292319991137046 121671177544081338 92681136023608350 65797848998677234))) (.seq (.seq (.w4 52709086393992682 253550102460564950 169804656979021638 366413630956441038) (.w4 348970089502413814 49754397998361047 37508595788875778 322084895530228134)) (.seq (.w4 246931514922835338 229338731742433726 146719911797396086 10028395700098058) (.seq (.w4 288125131206624006 294356152875548830 10068118518958090 316769379574025102) (.w4 7961703300005929 50885031132070746 10344207543108642 35396326878683946)))))) (.seq (.seq (.seq (.seq (.w4 142923397195432018 286615539377571682 154040799740889998 180499623568156898) (.w4 229194708658359558 20060166706502006 27841487712490022 310827498385507089)) (.seq (.w4 285777458274444786 92683369405946910 56085811175688946 70863333384850222) (.w4 52709086393992682 316772639532975574 166291008430211861 121538321081762362))) (.seq (.seq (.w4 169805279519640874 179795150339770954 73255466908324122 250866194393138746) (.w4 252698358908660198 351221123853822410 122941478465244562 146694370920308666)) (.seq (.w4 27092797739435566 327431154738472706 285770212531447190 179517948736643114) (.w4 117591679984413142 180225535902158086 154042667917447614 53130027584522914)))) (.seq (.seq (.seq (.w4 137578632602393562 12853797011659790 18798249394638154 74520953314804242) (.w4 120265060893135478 18507368575959407 353745663516411498 98591792730282722)) (.seq (.w4 27838550079509494 66788044976230365 73821801272773954 4715111752335726) (.w4 309139765154873350 154040799801581226 159818655976852042 229194730201092826))) (.seq (.seq (.w4 13345526505085302 19220526269932521 119846546236834166 74520592439903334) (.w4 159818655919837814 348962272640176858 265645653576286583 34128855963337262)) (.seq (.w4 118578869691029966 30234025209171346 180499528973099513 278449969056524102) (.seq (.w4 122238220393845750 82685611970635454 324329758975135022 24136528652079922) (.w4 320388894388850026 925387215536274 66781967729758282 250168506996952386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 30198063513403842 233695001062216230 107738307818226042 243553660561853786) (.w4 229198707395599110 108160472915185022 88596604779169614 159818655858361818)) (.seq (.w4 271843300062335706 250866194393140014 179795150084840486 252699660175741210) (.w4 23724111939086014 343751343387902082 163477182069410870 107736495163247962))) (.seq (.seq (.w4 118300319469215934 103944833865682910 327428827121650614 95921319356467050) (.w4 238772326898797050 271843299960886254 123360027396352470 169805279642193282)) (.seq (.w4 98597792626577854 100699384606168054 53272440110647850 52567060448478694) (.w4 53692994705491858 250866185802942954 252698358908660198 46519247186799050)))) (.seq (.seq (.seq (.w4 366273108157603786 4715721910586690 118435984487547678 122944394793524726) (.w4 285771200368282278 179517948736643114 68194316266314118 53130027588454970)) (.seq (.w4 137573903843400666 169805266670260506 252697873682469890 377433409118870566) (.w4 286621908800965169 252701567111334418 12183062419442250 83387410835378722))) (.seq (.seq (.w4 343192125704185706 108160223952445670 74099913282358450 276056594146600910) (.w4 243553660450317066 122231653280193286 368528266755246626 253405559633415602)) (.seq (.w4 236237037730729238 248761059303168874 66923684389914514 231594756893019518) (.seq (.w4 28077608077302182 245521614377780538 100699681119348486 252701889392739818) (.w4 300270430268759074 56226707741153850 41873111552297714 251685095681763594)))))) (.seq (.seq (.seq (.seq (.w4 100419808180374190 52989273137153590 279436286792764754 496281341855538) (.w4 61016794372316946 296334062577584654 229194708727041322 248616379024742774)) (.seq (.w4 348960318308288366 123781037215097063 220887907033749186 218360898504693902) (.w4 215686800323975214 212731231461644258 211042136785622926 209634791965660894))) (.seq (.seq (.w4 208368197518825218 207664527291390802 206397928514721590 205272071556372322) (.w4 204286943496574850 203161090833586082 201753758898526166 200909368326952950)) (.seq (.w4 199502040687253534 198376179433674818 197531810337200242 196265241660561582) (.w4 194717163646949594 193591289508731130 192465406780840202 191761723632983194)))) (.seq (.seq (.seq (.w4 222722244511204674 255373350381884986 289859446724821338 99856536112932378) (.w4 95076705583833586 65798239747901322 38215208196836354 74099913313550478)) (.seq (.w4 262827270241064878 243412918845382310 122231653280062086 368528266755250338) (.w4 209495488915377450 229194596908080142 198800865823889782 247353671524619654))) (.seq (.seq (.w4 219769317092038602 247070543001492382 66923684389914514 348958694907121022) (.w4 27095434853914227 12596531642436978 38500973752156506 123225315439869958)) (.seq (.w4 107735464355365298 245523976808764118 369094790212297362 65798240016081978) (.seq (.w4 163188607502715906 315612242284185066 253405559633415602 229338731739023946) (.w4 56226707729621334 39621311738612466 301180606 0))))))))
def a3 : List (Nat × Nat) := [(196,197484251752818476395300081079785698075428574604191982480366764062),(2190,1434537060735708107879129091169509182898644538346453385220),(71,5760590602511657768643484306210827),(2250,12153946460530151516166156122170982686198181948377676095684638),(2496,31583850600920767258772813031952770575375481045006245778504417839761383552162798399373316),(91,21695515072124924089282663776573994625497269710742320668827654),(2681,345758789793112718855458472294445287194641),(484,40047760296417569513057419728998457440),(2105,470633560570976681937045070974597086492192093045070594776741765102095315490709511),(1436,115258515468096251760488264280744967048868959095676218395334092695078728999912511524446215),(2297,2119545128015667317504329060900703136968902537910130037798737518764526061337310000209811959021576)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 349667514660758357 351494812867039958 252697233452377602 192776890605963118) (.w4 287457803925128417 171217825473561358 229201447613303470 262975433764706678)) (.seq (.w4 300271164730055338 271133117710175614 64812201185184138 101263322320283398) (.w4 305752565124374506 229335501882855966 56227635284875834 262975438249723590))) (.seq (.seq (.w4 300271164730055338 38324554790276478 351497054794482098 326582950308546374) (.w4 94086114347131542 192741616018589850 49759234333415842 70525526934606)) (.seq (.w4 33989132082937866 232435390391583690 323351708971900210 165718485068481638) (.w4 98588326495854822 121671323332446062 117870474969553934 236231583188326770)))) (.seq (.seq (.seq (.w4 348966189667130218 79165178782327015 82130308178186270 331094272183701742) (.w4 121535984721137858 77337313694257362 82122736160249459 155730779272974574)) (.seq (.w4 322362487792143194 108300188274722874 241577515866981882 100560012868000470) (.w4 123363815558291506 151507615198416150 108127746269187394 245665710821148138))) (.seq (.seq (.w4 253264920913581682 229334565746973710 122237717852397910 78465815467501802) (.w4 82124024595941806 12177553128620558 87893862445026294 243548484948791490)) (.seq (.w4 245666917645490950 253405576692303762 121535984617327178 122238220392012346) (.seq (.w4 37506551402277098 340062839483603462 62840996034578726 289996812542346722) (.w4 118578740798761210 236231583188323606 202208230815367254 243547849344748533)))))) (.seq (.seq (.seq (.seq (.w4 202176899144948486 153343361430002786 19499188291305890 119415902751235450) (.w4 267893811345687594 376693747023682054 296327422585405526 252701889250528554)) (.seq (.w4 117879133473938466 300270430406781102 247072196547906942 84064509279279990) (.w4 96196721447079282 340806271320000122 100840165153252866 84796696897194446))) (.seq (.seq (.w4 64811230525195762 108723015059179322 75790000169487358 52709455765636934) (.w4 243412918778403602 240170385991606934 98588326495855370 252701889250527086)) (.seq (.w4 117870474969553958 151471289379135830 120262750184211002 376410124561359078) (.w4 296365510327478758 169528971319254385 15697213434467030 265228337365189182)))) (.seq (.seq (.seq (.w4 340797612665938586 111536214272319006 36383348781550386 88455145779300714) (.w4 19633998512326114 108308224030869298 355604065356818 67768195269066766)) (.seq (.w4 326591969679050566 243829307072644038 368528206623611658 122232370749842070) (.w4 56226707803544234 121671323284343538 253405585402698782 229338731739023946))) (.seq (.seq (.w4 247212607511929174 73965137420819310 108441538785289918 104086636290444082) (.w4 163370203036064498 245658911670084205 355014074772299430 253405559633415602)) (.seq (.w4 121535984721136202 369058747712740254 53272212492329582 122943827799645282) (.seq (.w4 252701889250534374 121535984593869858 78605634700747751 87337075584731330) (.w4 82263744251497322 152919082955769314 315612242459955462 122937896218854178))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2885120908271394 67069520087285894 123360027354533186 117870474969553950) (.w4 246927632303331702 252698801123040110 87048836016940007 265644519780322626)) (.seq (.w4 243546380508014250 496281349724934 122935237868592434 240172254400682446) (.w4 92683369281037286 300270430268755222 247072196547906942 252698801123040154))) (.seq (.seq (.w4 105487731059304126 326552040474221582 121671323448711946 100708935700421178) (.w4 255798186943521858 253262992547061414 300266259878059022 5559428404845114)) (.seq (.w4 112950594132968202 310688951383953738 10627911711919274 107875295611127258) (.w4 107313406500211710 104077509728213510 253542349925452726 300270430165076554)))) (.seq (.seq (.seq (.w4 145172976463842686 79026437536848910 266068875410212730 104783808311920062) (.w4 107180782242040666 53272233967158746 315612242441739362 241442533587624574)) (.seq (.w4 357548019650599558 119417809778839502 253260874944681586 117870474969553958) (.w4 246931132535218518 252698766763301790 336859929975426146 86769409770326346))) (.seq (.seq (.w4 54115615409113510 69597765576367086 88455145748629006 348256025285561350) (.w4 243553664663881138 67773125789817606 52709941081998278 98033167892814286)) (.seq (.w4 150950437625073042 111539100534899262 246931510655125558 121671323332449566) (.seq (.w4 92683369406733326 377398757081950666 229198501124445486 245843857269268822) (.w4 65798939855619893 88884251603567010 252556431496905258 134056389824675850)))))) (.seq (.seq (.seq (.seq (.w4 37513801510361774 122944605149928410 121534558813756146 250835203164936566) (.w4 253405585403225174 374581761251513647 65655655449037974 14711231582635830)) (.seq (.w4 238064718121864530 355265649228320482 212246764658158 231029630449156646) (.w4 70512885964154 98587222628574174 190773756541996734 229198711510865190))) (.seq (.seq (.w4 248757219651950966 3029607903040807 128849794299265594 190491834831016162) (.w4 121535984721140750 57499671638611239 65094788557643538 252701889468901190)) (.seq (.w4 300270430291303462 98031011706244478 353409523191206 229194730182214598) (.seq (.w4 265265630774631322 152071479714193157 265645653808192882 107738217419443630) (.w4 5137517507061242 109847381562039050 88597635791522642 492592047392590))))) (.seq (.seq (.seq (.w4 52707832263417786 122935237639603690 53130006074426846 98031316705417678) (.w4 190495541549141394 118578869689588634 253546296999218610 300270425870109258)) (.seq (.w4 322329847342763390 318141102040878506 269583803553743402 136449141751490850) (.w4 121247925424954766 53272440086136630 98587222639577566 128849223126165730))) (.seq (.seq (.w4 237923980635737826 122937415474027482 92683373700913906 2610642296966422) (.w4 273386357249711923 84515475564600526 100848888039803674 97745645365167962)) (.seq (.w4 88455145724905014 108019340275811810 113687962787848534 84524293085537657) (.seq (.w4 374611469302041966 374576989254658337 65655655438820922 342065753305714094) (.w4 237920321186106802 265257990024010342 0 0))))))))
def a4 : List (Nat × Nat) := [(597,180358164708714569235798827433299626344954139683045398),(1160,191583959130756985459008119184061412122359492930322528),(1369,2854823456664268004942502591070442666813702240),(2320,329433379000634364050006106162321482170507),(1436,2854823455002591006108543596573454217111494752),(1746,1557183850404000455661007674924253798760663656815747276804),(1355,73148646144810090232955018),(2105,12756554357109162424141482694547020143166104723274092666773534),(1353,856077459631663590584221439666353340976403937692481951856586368622599),(1996,54510186654183247496310691665076845999755095374652298967371633212993986191364),(807,920836596672753707915030156640967057454739988652400476192699962656102142488346654),(2661,405595754403076221040043091078283024660821500979527818),(1884,10247008109765056900328637918435467128783774794221802732281517785531894983393112450647902580312939306989504337389998192074764)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132786432543100493 262975429659528930 253405559575222958 251541171115860310) (.w4 69033849124619778 352438870150806 271282815557370922 121247934062989078)) (.seq (.w4 66227495969171862 70722252263196566 108723177989933522 253542204029078526) (.w4 237923722823666250 128848179435608678 243409577190556218 262975438249728778))) (.seq (.seq (.w4 253405559575222958 38605351234249046 367537121236551042 113681983997936958) (.w4 52989822907525525 136447574148843338 265220722407967902 368242646924984742)) (.seq (.w4 238061552629386942 252699982391745126 280982475071496534 265265630726530026) (.w4 356986074542576577 46237699464603762 15833536858621246 348968474702325666)))) (.seq (.seq (.seq (.w4 304064900563249059 23856423811098194 349526777310155470 356985696695292626) (.w4 275503123240126606 85641383795301914 357828691297111414 253260823355262770)) (.seq (.w4 300271164730842126 99856978391534974 120263175330663702 51017864642398266) (.w4 30330339933758650 155726484329929202 152071479840804894 120262445214664298))) (.seq (.seq (.w4 109847381653916662 110981016573249654 108158767770175958 96201462871558958) (.w4 52707832263413142 243553660561851882 53692964825537286 250873293973947862)) (.seq (.w4 265227147865820562 253546297000795954 300270430165076554 190498062473694590) (.seq (.w4 366421538174606154 17390804953310910 4856669587046406 150951210818801994) (.w4 265258689950976406 78806214844073 16687161289283990 123078101250147086)))))) (.seq (.seq (.seq (.seq (.w4 122937415403381098 145170798805191242 20057143070099314 252696202740040102) (.w4 348960223776803842 211636676500851 155726179078963982 86347055771231882)) (.seq (.w4 243553660624898106 265225618899933866 20055545258640858 145175063940897754) (.w4 67066054033477842 2612218499106678 252697925058241514 117879133473938470))) (.seq (.seq (.w4 121535984859031726 311493060739406666 52573898002995918 253546297000795098) (.w4 108130151684573770 252556697848974430 265258745942576014 310820961461149657)) (.seq (.w4 108017639435994678 278315815890657902 84520672402414338 70582945192544058) (.w4 311525439148197702 237923980635737678 253405559512440626 120128609733773898)))) (.seq (.seq (.seq (.w4 104084556406425654 240176819866246242 108166266806143606 52707832263936814) (.w4 52567090480481770 66924607989155302 245803836719695466 252701889250528554)) (.seq (.w4 376405241078291494 300274948702145814 46521721253367166 249887040699044274) (.w4 299422294606679414 243410419199051570 311384993729809810 190778386622253738))) (.seq (.seq (.w4 341085749194327530 98594266633799142 149960640834504558 228353715452190758) (.w4 121535984736475434 253546296999218610 117879133473938466 245843857507559598)) (.seq (.w4 47219096048960213 70307706360103374 81623965444334 323063761379335258) (.seq (.w4 243549966827850742 70872589266000646 54961062352586574 121671323479115242) (.w4 117870474969553950 246932760324676154 68196476651248494 166985642058253886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47260323481850602 342353911297280809 268459694725469298 2744881401761886) (.w4 33144050269623106 4715721665618418 358106541484349906 122238533897233374)) (.seq (.w4 74103293447445162 166987596240060986 123360027333038826 92683369405943170) (.w4 247214235411352854 248761097958136682 93908531192728306 363175895686645218))) (.seq (.seq (.w4 98593819931387162 100662990205814334 243276102462934110 253405576592694502) (.w4 238768358207195722 361343598236303823 33576999981745070 633320894431382)) (.seq (.w4 351492480628229962 20063289281945350 240736694520717830 56226067574627070) (.w4 121671323332446962 92683369405946910 289434819243252282 145171558907183422)))) (.seq (.seq (.seq (.w4 96619238678532426 151506958078381462 234680103531873211 145180844971855822) (.w4 289574591445277342 331828436846189470 234684106202357181 145173380318701078)) (.seq (.w4 54679467090839790 363879922515256410 118156330690217930 90149647844711326) (.w4 103515912397457858 33573697171425834 108160047712904606 253400710428560818))) (.seq (.seq (.w4 53272212489833354 289572104722123378 33608787044928790 255826426317580525) (.w4 2754373354459165 255795064483941666 91553037157732546 92679349168834026)) (.seq (.w4 20057843286871318 103937854342893778 265467113069023534 53551626089860386) (.seq (.w4 73446092637106 98026587928464154 122935220652674450 253260823409528106) (.w4 118156330686679626 90149643553415206 252698783892967726 53272211349153470)))))) (.seq (.seq (.seq (.seq (.w4 98026587754400538 238762173589953282 47222068200149294 92683369405946910) (.w4 46523052508286230 147428139065082630 342204089892672622 100838412843680530)) (.seq (.w4 280280462612302482 121247933985261042 65094384852603818 348258675506480946) (.w4 57915475852856130 243412918665684034 61019208357053914 300268630652295850))) (.seq (.seq (.w4 253546297121770930 247214235411356706 56227635488429342 33603903649680662) (.w4 60871542906496125 240736694649822554 33568641914439210 253260118972374962)) (.seq (.w4 92683369406733326 73961155975777558 93951054762378171 331831095522691622) (.seq (.w4 255657690013043481 100560231917226934 55524141363299810 33570634908240386) (.w4 253260874878224438 117870474969553934 295303877153987130 53273818854394750))))) (.seq (.seq (.seq (.w4 103937506349754746 279441406551329718 19220526513199814 364026414950845842) (.w4 121671323363115578 247073497923001374 90149643553414046 91515577461838126)) (.seq (.w4 243273529777523806 108019297323523394 55524141363299810 238763899952629814) (.w4 152071600103428126 47221071685289842 253260875054257438 117870474969553934))) (.seq (.seq (.w4 77054408543733055 12738523219559130 57499538261345578 85925641967965042) (.w4 65094788557638018 342073261181174542 122657220251428310 76211121845377810)) (.seq (.w4 100700973661882514 285770405941152426 53270747857880546 341085749387137590) (.seq (.w4 53130006074426846 280990051299297338 170366966789378698 253546297121775958) (.w4 98590207714335778 85955762579476963 0 0))))))))
def a5 : List (Nat × Nat) := [(807,175115483802180032863507192871375054093346830310031364),(1996,42540184482967375102144482660022632586),(1884,42540184515162278899593715671480271021),(410,22016377527919258939911897593990776182970706886686),(1746,23203847563326365341623033614391698919977637781508),(116,348489357762556094599882867769496321482848),(115,329433378736896183185677268136890677157984),(1817,15347183444480960504806498020160407578029708296199),(2357,90060105641927842351403731712107184204),(335,12103631546725720647412001763460537887262569161635128810807300),(1144,812260963375393476251546499614565890649578825761378284856289635057681),(610,60451899452998596295893009)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 289436134612999613 139544967088900958 327434762568011158 100419331220642810) (.w4 52989272883137062 126876849415585870 136447574428550966 123360027175754854)) (.seq (.w4 117870474969550210 105486499398617842 237923976213760510 132786432417405542) (.w4 289437898995768334 139541303469867774 122374194738171686 342352184726980962))) (.seq (.seq (.w4 53552635195236046 322362535040977362 121671323451991130 105485756256684618) (.w4 130259802041682826 252698251422007866 4574692371899483 274649236453134102)) (.seq (.w4 310962850025377254 338827579905084182 52707823674264358 126876845121013590) (.w4 118573913407424310 98594343917653378 238064718121867874 122801170504027798)))) (.seq (.seq (.seq (.w4 117870474848439286 289434288033144447 126879104237512714 342352184728029882) (.w4 98590207714332034 252698212764946146 112949524818601995 103092823823295146)) (.seq (.w4 113366067717938894 55945309927443322 101262240009225978 274653372832090922) (.w4 92679400731249642 103937381880237478 20062443148614250 327435638654828614))) (.seq (.seq (.w4 132789911340919010 117872562314094762 252036306879061030 277474964224937765) (.w4 88455145728052018 2470596286417926 368240250619503594 237780077653987006)) (.seq (.w4 243127763128883818 161077652693916686 29071926335743678 37085227197628710) (.seq (.w4 231733987859825146 323072699424381446 70955034805282 281694915654394638) (.w4 2748077015895446 267340061417212258 114352282584033310 306456493176719638)))))) (.seq (.seq (.seq (.seq (.w4 167696845650602210 53135748546106110 253260823528286378 117875379822337038) (.w4 310959508554945007 122802291285633266 322362504900972182 121253156618702718)) (.seq (.w4 126878580316379802 102678445521569594 100700973661890334 101685929910273498) (.w4 243275986422800614 241017039886159550 161503528751405758 98591526405350490))) (.seq (.seq (.w4 253405559510863282 154715677499525706 252698904253376682 288307897240624166) (.w4 70375232570406 248621301119517222 40463510988626846 37506551430448278)) (.seq (.w4 327752427057125846 50039270249399245 327714249128749498 348959433684753310) (.w4 10908686803048891 492600537318210 25544655172469490 231734146812805342)))) (.seq (.seq (.seq (.w4 46517186708704594 96620157798908678 100848858166136214 52989298697112726) (.w4 136448291448750878 105485494481652714 117870474848439718 104922054686083826)) (.seq (.w4 240879476478777962 231770108555890294 65803960832034617 243267851785669634) (.w4 237923980536781242 253405585402701994 104922054666029642 161506260182964866))) (.seq (.seq (.w4 371729963966336278 264242702532282810 241020295509385730 57780021302729470) (.w4 118576262719277110 253405585402698782 377395076229172502 328104263384771018)) (.seq (.w4 105484476332443206 285769095841909242 238627697967964202 128849893248801754) (.seq (.w4 66925316569895078 118578835143730266 92687153272921102 333731271837952458) (.w4 30893053618888170 119986712510529538 123220170361864974 328135074154748638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 342206933199431170 93950294422129214 52989272880909126 351493880830691154) (.w4 253260823351331170 226238341003156518 300270640720189730 154742584377935726)) (.seq (.w4 47263261322058106 262830062054089837 108019314454496730 262977499833764854) (.w4 123366371023988226 253405559633415554 300270640618474058 98588652902221714))) (.seq (.seq (.w4 17382594070750267 27097311888081258 96899738736593258 229901625959450286) (.w4 229477480691861358 633651826566235 359234107638353210 327430265871336190)) (.seq (.w4 70871772960329110 54959700841006926 276066214922750010 253405576692305194) (.w4 227368342578466070 56227635502193210 177118577937944878 229480186535809674)))) (.seq (.seq (.seq (.w4 368951548749194331 17240344499782726 96057834952271842 14707924397787822) (.w4 113056204129374954 64813395186097686 108299518160341986 53553313795214486)) (.seq (.w4 100560012868257250 243412918820480514 240172254114290994 20056533217125466) (.w4 121671323332448906 226239109652618274 236234890245249314 98588653008527702))) (.seq (.seq (.w4 252701163430282814 51732075935466815 58622784036086994 99863691490690682) (.w4 100843755546943002 177120716923668630 64811599859353074 101404656848283578)) (.seq (.w4 57915475836078698 243694402167187114 262977504128736010 73963720074921670) (.seq (.w4 326303627233527102 66923684389914514 253260875113894190 92683369406733326) (.w4 47259821031623958 51722364896085357 300554151473258510 144185829560616338)))))) (.seq (.seq (.seq (.seq (.w4 11188632472322070 262546310676939262 173744163867401502 342349057989612722) (.w4 361211965944170782 110980376777533470 81701593323080486 65514917933680150)) (.seq (.w4 60871543168894794 240736694649953626 98588326447487742 253546297121769326) (.w4 90149570604899362 17100117271881406 46382367606250782 153298832315062582))) (.seq (.seq (.w4 17108665407570338 4296107921051034 41165867846402990 211117017334254) (.w4 305761464152293378 232013757753795250 108166597564246382 94084636717156922)) (.seq (.w4 121671323332451014 226379847140973598 229479413494520114 122938940091996550) (.seq (.w4 151504518344149942 27101026007096334 14707593704840478 290842753645084674) (.w4 151504518586240402 227086846151560626 122941405394704702 363922609982999478))))) (.seq (.seq (.seq (.w4 107322460362705917 103945739857233450 117870474848439222 155447307035023738) (.w4 339111656824216590 249887040729326054 269589790751794446 50884837891185102)) (.seq (.w4 30892907373331526 123357020915302402 229760952895084830 269628492801972614) (.w4 151505600676831217 91552787860626926 101684461075631282 263538370887617190))) (.seq (.seq (.w4 281127773846710374 121668999867075074 92683369405946910 161040313299569942) (.w4 118576056318232170 88455531289746446 84521243644464146 274691649466337134)) (.seq (.w4 136445851820173553 260153859367968382 237923980536778430 105485494250711210) (.seq (.w4 252697873456110334 161077652544101414 10879911388055406 16968112280503326) (.w4 281689778876517690 262383106 0 0))))))))
def a6 : List (Nat × Nat) := [(2243,10465970971300217095339596824395788),(1147,42539859919834273222278788549907644446),(1899,95044101718633050359849023584067185216828980318191623),(2328,12656083867877375829432617087533514822114534462130416647421956),(1746,2832500923257612956741092970484276786102411268),(2318,40047821143641846885515133773841260640),(121,34896696937190459237179198658792108092509797867525),(335,1557195827684451779685735033365416789118811337487858933765),(1144,1477494085293789751179331484451117479318341753731780165649),(1848,3658116702790198587308254708697574859457670415382941057775638952587182230684834004998),(2001,59682476851194668851032272492454375446849433622811880686397816075442338490251173425152005)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 84521093311962949 20063289281940270 167696845886391786 250873293973953210) (.w4 253405585402698782 238768087725971742 121248960776540831 53271147300194106)) (.seq (.w4 296330205601794890 237783337637318334 121671323378195050 238763977466780686) (.w4 260156255911743970 227086940619605310 260195331672709426 252703371024214185))) (.seq (.seq (.w4 102257211133107238 286334429459058554 119989964134744638 139542639296187250) (.w4 96620157925531166 64960798635526506 66220331997135646 136448149719549846)) (.seq (.w4 88455119946452262 108307451203880418 240875507808799738 300974379711535726) (.w4 122937415240198314 121671323332451070 253405585402698782 227086863306918474)))) (.seq (.seq (.seq (.w4 73960558969428354 66925793408781222 229473915874905366 87901905656587966) (.w4 240740826172693850 253264766340761062 264417842895592486 65798050957035321)) (.seq (.w4 243267851785669634 264382632739150530 260155504327854970 123358450892214942) (.w4 238764746116242466 245805026400735714 260199613894830566 53271396448543081))) (.seq (.seq (.w4 53131621028929746 285769516741102246 128850099334093786 238627698160767298) (.w4 245805026400735714 366413669529357590 377399062150978574 298434683731614539)) (.seq (.w4 117451097195611094 122238095846608334 82412177190790846 54959701020056562) (.seq (.w4 161112007957874430 273245207402713661 43982902516325922 268465866564113558) (.w4 11189470124245462 123364558276067574 122234153147896298 241299154856905058)))))) (.seq (.seq (.seq (.seq (.w4 348963706989648594 103234480612607907 185571391462247542 47224834017134498) (.w4 167271235982001858 229197998649578782 164277932558062690 79868896259279706)) (.seq (.w4 298435422630642914 27518566297968078 267050438576767294 111255082733081754) (.w4 47222342982895270 307026194793565594 242705017831235634 161361184959696170))) (.seq (.seq (.w4 229192715736125294 229478279643208054 119421361810112598 177402183256444306) (.w4 161119889401516342 122519785465383925 53272440086144774 245665710729272074)) (.seq (.w4 14712481396101602 121815342280548102 19492419195044814 351863308623226) (.seq (.w4 4715232034489722 119419489083524146 267905055674531842 20055184783254494) (.w4 253260874944680594 138983194103454754 229195730745494814 229478279643339126))))) (.seq (.seq (.seq (.w4 77593037244929122 79026339608331762 20200844227446650 161359222204997382) (.w4 301992763558006102 177399851057882081 185429790937522566 124345155221787802)) (.seq (.w4 352335512798598 161363121972380714 254956686044014270 52709494427421674) (.w4 371760762074236402 105485004579999154 358672934783388558 52709649091469510))) (.seq (.seq (.w4 34308059274479074 113515730187914097 161112991555193726 357412972793631557) (.w4 68611275935653402 76070977088325266 79591965304620710 20196171181920246)) (.seq (.w4 107597527389119018 278730842680265706 35123218269279154 118582249736306770) (.seq (.w4 118153852616904114 105485004759177586 376686024426195474 241583267003046614) (.w4 138989516236595250 5003909802826482 122941349381341194 229338740396333982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 348966314141095010 120403320097512139 82270044943354290 358673270897451214) (.w4 113367528023466182 52708420695296274 122513927135365586 285489291617438714)) (.seq (.w4 164314735163679690 35114619676598662 65383539377373266 4997244065746242) (.w4 359220552080082 234402017069834290 90708487438543082 118578740724960182))) (.seq (.seq (.w4 138983924311464990 229195730745494814 246928847842384246 183599056680852382) (.w4 241341103706151950 81842313475205165 253405576834516458 52989895668960403)) (.seq (.w4 262970000821000978 82264517468563386 56232359921911742 233141292796841302) (.w4 19360727160389638 41869881711198730 305516552244894066 120127372893816849)))) (.seq (.seq (.seq (.w4 93774279279713034 122237868131028186 316594277974875350 37513831354008966) (.w4 368528266755245026 267051379331768810 117449026945488022 185288636744273358)) (.seq (.w4 229195241217135346 248761097958136182 252699763340547358 243236787636340790) (.w4 52989895695867094 233169344587303358 243414950308547553 113791921457171890))) (.seq (.seq (.w4 212023502373982 15692790462882298 245664654165607590 185288636789628210) (.w4 161364036741038878 252699763340417394 30057097075861182 18366833073389574)) (.seq (.w4 123082430471143870 229199505995537162 39304417503025526 114352510076790298) (.seq (.w4 138985998801634794 161361133349440674 253405559570109170 15701569375077471) (.w4 39339858517623974 233137063293034226 170649859191282246 247353134647153130)))))) (.seq (.seq (.seq (.seq (.w4 229478279643339674 348960859617694818 36381192690244167 36663681479541826) (.w4 492591951447118 232429239803380678 118575064210548970 248620308913261954)) (.seq (.w4 51344648462734622 73263185157364549 276060038759781298 322084775325271474) (.w4 117448073462750630 185288636744273358 368246637144379246 248620321814680042))) (.seq (.seq (.w4 73964553252051870 2888762949970386 252699763271215086 104789992094803646) (.w4 262978298695850706 114352673421731886 276058209122322710 73965283454688286)) (.seq (.w4 114210702009927970 243555438693125118 82262627682950450 51336256118922254) (.seq (.w4 41869881959580169 28085635223464170 267050949835031646 376686144813079110) (.w4 190214264148794270 229479469331196130 185292420715844706 138983194089820470))))) (.seq (.seq (.seq (.w4 348970089502415690 351639690922994131 190216278488457502 49330046641545503) (.w4 35262749128466958 19080664154872258 229760965854830538 87470855287939358)) (.seq (.w4 103092201053037250 334888012551226998 94506831945468370 362199000881236594) (.w4 122515000965405382 292954451734629666 121669416335247306 121530426970151966))) (.seq (.seq (.w4 260015681684312722 138981020763622326 155024059435391614 117451097016438222) (.w4 348966314100462742 313352020273563723 27093386268312042 74666651404927394)) (.seq (.w4 161359325112374426 122941907847941502 33285427708069963 234689620930003078) (.seq (.w4 20058710832261498 17100616303946107 17382632447214518 14425598998937610) (.w4 312552314522903026 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1191,42539859919847269691366506374701318190),(1746,345764272858595331633434200498568943616017),(464,12756615662918203769782539484795065722030979549123136548069498),(2170,175115483423067367313400425701980503188738376068284430),(1845,15791444354775949615243),(1656,23386724906005983554504397557020625984285448429632),(2145,149916247450677024891986096),(808,12153921940601954013186616939643892866273252938422203466399758),(279,57903057605211103539012641423102657419638845464906042432801068456123167981582),(1681,7012986553005827159716869089173258747634276496838796530116628431721988110),(364,191585146645446975486654887329727400364462379740840075),(2676,2832472339538791627624652662971004104898494481),(2179,1557204050000427428638985573874332805658436681210968383493),(530,7095851321960833509432519836831979430259127709423744175614099350354255902),(2654,385394976359590168213666846028812609957504638158935884277397340493302487262003207),(2220,1735664672669465874781965113915280184365238598831246490328629537945543746134228651096997749653509)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 232013757753795249 226946138706749806 164316680917161246 107878761900615074) (.w4 98872593475765722 270430694018059674 84515003071406614 121671323332445890)) (.seq (.w4 121530426970151966 103938386960122426 90145185330830558 56230281144635246) (.w4 63094520438788406 97048520585053682 185566886074844846 121105435536072058))) (.seq (.seq (.w4 4715721926312878 303078771731267590 118578921230769926 161361184837143986) (.w4 90145185345772558 329290987229610554 41034574985240821 229905946485260778)) (.seq (.w4 329261158867081534 292950495844041122 155033860493084746 167267117056332266) (.w4 376410124449026802 366421546509864358 492738241529931 262555149713080838)))) (.seq (.seq (.seq (.w4 35260545713119238 185566160140839290 138980411067140978 232007302212026446) (.w4 20066201023619014 348962354181247634 28077578033209547 334184905143817138)) (.seq (.w4 94084636707064378 286196762937989830 66368701887479810 105485919425203522) (.w4 253260823409528230 138983194103458278 121534103456253502 376686638850837062))) (.seq (.seq (.w4 245803231216206394 74707071666560014 14998728340608153 30893053634092522) (.w4 357828708762189826 252699084635311538 92538607350254878 339152812049498682)) (.seq (.w4 286198635429954025 246935177480742590 50428219608864030 249887040584484270) (.seq (.w4 233422137716842890 123922809618636946 118297175464544918 70306628264071270) (.w4 339112392024588706 70864789585333678 114352132099737422 61012804365518362)))))) (.seq (.seq (.seq (.seq (.w4 260301408677989114 123361513130756170 377395308349296002 138983194089821330) (.w4 245802754371423518 92538607520259086 376413908170254510 328414663641827403)) (.seq (.w4 53270773668717962 61017060716120694 70024835660711442 56228232458865590) (.w4 90145185345772158 260049388542037334 232709447764613581 248479683130632278))) (.seq (.seq (.w4 49337288137835646 121676292499244174 13976995358514210 22175154672960062) (.w4 185431495825753326 51721810836005350 36804216905076174 775548711273510)) (.seq (.w4 38211733474705426 19774225068523926 18377170774721062 246931471955992350) (.seq (.w4 161359295281173790 177400461090686250 12744724080202482 72130018076983870) (.w4 175289175415916858 289148814166133098 260858474459758594 227089461784026050))))) (.seq (.seq (.seq (.w4 288307868316802846 119982469204345606 54686583890840246 108158767724439618) (.w4 177401023609768506 101694292334806506 122233525907955926 260020453505051102)) (.seq (.w4 120121703368297382 121529645219776586 118150837664553602 253260823635889586) (.w4 155027998099315746 245802264843064050 147680306561096718 74700117789580506))) (.seq (.seq (.w4 17672426784752089 49891441769915358 348965601239958906 74101408012606687) (.w4 12183242839788978 323062906708238834 229338731859221366 17241899267040223)) (.seq (.w4 309834034030125986 121672573358384106 252698401772475538 323108738476743034) (.seq (.w4 323065165894191525 48769334366901398 34975544578606438 123362071495247142) (.w4 232013461323321834 117447953343743271 14848331170489311 307871684951867394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 229477398986557514 252699265083442294 7960095934883518 230458163572834306) (.w4 323485570401894874 119426734907917070 323068567471457574 53271061422213474)) (.seq (.w4 229483712758875622 167266597270786538 242709506102072418 52567060448484366) (.w4 27102507475117758 296156629851374710 333485581117751326 345445463225474706))) (.seq (.seq (.w4 117455688379730242 4715232291525786 14715191463837730 118572749296304926) (.w4 161362533686516086 167266597411029562 80819919188857954 124344210264755650)) (.seq (.w4 51726684596833646 123921735806684238 86345092733667586 27522114006098310) (.w4 161361193351185390 243553651980178066 335837472031709966 308851057562552618)))) (.seq (.seq (.seq (.w4 66650176635864674 84514728253916970 81843090994961438 52709576059193166) (.w4 52848543986681302 243694393750656098 53130027599996410 308891314326014714)) (.seq (.w4 283098755680244285 301955977163376698 320113080287962442 14715191463838186) (.w4 243696386558198558 285773292254337802 343329714878481702 155027997858271890))) (.seq (.seq (.w4 53271301959255610 138986007368107494 183599056846657910 46415898549228274) (.w4 286895395145590209 120121578839148554 1065252830348979 4151887014068454)) (.seq (.w4 48774875041702674 4714879815714170 34980260424256810 280428698278012606) (.seq (.w4 51166905601270187 309141010695527374 303218921105728046 161359325112636566) (.w4 170645061690399090 318605138808603946 118012771614531105 4714832565436446)))))) (.seq (.seq (.seq (.seq (.w4 103093871927820290 107597527379152290 253401612433034218 242709510432822002) (.w4 76604155247660454 121818872591222982 27232706305925906 318568558512112378)) (.seq (.w4 161359243635920334 229334870525544094 104079124518733878 170645061701802710) (.w4 254848118826009898 2889626157259993 254848118890499362 10070854395560229))) (.seq (.seq (.w4 35403654092882362 119417784281530450 229335038053784650 161361133397944546) (.w4 112947042079149478 185286317398885674 46375259515324082 73255784739055790)) (.seq (.w4 240172142739788086 52708893297024010 53130027604968918 138986007485291482) (.seq (.w4 348970089502415690 67345299873500299 254844102883742534 72102501220031705) (.w4 343086478070187898 37226618567465477 185431302483017730 46518664197246226))))) (.seq (.seq (.seq (.w4 79647214113946 316594329483018910 185423618788755818 107322494853782606) (.w4 35405947465834446 123366130339487870 229335978699591042 185563798106867766)) (.seq (.w4 76604159679730610 241721934155155654 71873127881426 34974603995841906) (.w4 117735651587856814 46520738700922318 45360939865674906 304064694358967570))) (.seq (.seq (.w4 120824712194364278 86768409102715242 271415530105801130 254954715524302978) (.w4 183596784579317170 185570154478110774 252701537173312434 353180750696717391)) (.seq (.w4 9786914070398398 173607974735914230 286893458092140054 66641226148286454) (.seq (.w4 164318793930575170 185563797988377150 65798076545698242 105486499347237010) (.w4 177400461142858454 88601655825991346 105219546 0))))))))
def a8 : List (Nat × Nat) := [(2084,1550074673683923243277157715591789183402065954),(2098,47045340414113178294623399938819396321486028323397693145061147874276254253060),(2676,345755798786676342309117266148547281272849),(1847,34803925823553276944978740153388954255959433429004),(726,1228113899411116616040509350057),(2295,958242063857364059671267647675),(2274,742816011993504422031429836817),(329,12103625416744562178105651749257245589582139756520054735486993),(428,320305260881174827547456206885494655153073138374410378),(2154,46953572468141145469122181320445730449236334862370),(2263,124527218602572051840737420),(2437,1059748007372901239188033446028),(2035,105736424423549657209871648173099507390177378404651609767516004405),(544,593489670614647137855694125762638965702708),(1928,105736424423549657209871648173099507390176168777765642847138570293),(802,168710094823013241730619762605432328231233540388819422332191117192737756548891459334003734391993961288559714176843793)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73960726364227029 62981737924724006 250866194393139234 155033839032802342) (.w4 245803231170865638 335979017211812878 250868019814009162 46380714156301350)) (.seq (.w4 376413929790056914 278310600604756142 286895395167217226 243837184329452282) (.w4 112950555513920266 118572749242959926 155027998099318958 65798076540717090))) (.seq (.seq (.w4 250866194393139166 245802264928922066 1162500894956558 266213117790322690) (.w4 57492125244926194 360789019090160946 170651942250286466 122937904912077290)) (.seq (.w4 252698891305421154 361070202181946507 20058843857755430 262581808567618898) (.w4 16959578176561989 19643894085255182 266205537108557826 28218255453137138)))) (.seq (.seq (.seq (.w4 112947183897611598 262549429142625998 119978792600412194 122374190421053542) (.w4 84514728235961478 121531745519209858 167267117057640954 315858121812022002)) (.seq (.w4 35924260767204270 289427192444157974 78492888669662 118293499009237938) (.w4 103097595501420754 28077577776203730 121671177437647794 103515345560867126))) (.seq (.seq (.w4 53271301919803946 52848543986681318 122234217576995802 122941478465243642) (.w4 185285144922365882 252699368145617466 336998856047238439 123360027297911962)) (.seq (.w4 89863710369057970 334184780411505590 155029625810258682 92118340675379130) (.seq (.w4 253546241100809706 273636875305422702 346822641167043718 286305821785261614) (.w4 121678277101296006 238629252810476926 348965889055198630 359665236576478975)))))) (.seq (.seq (.seq (.seq (.w4 28078548740670214 185568037329769394 338694989992234446 105490759852696650) (.w4 289716840802617850 46380284752497222 103515723450223082 53270747857094398)) (.seq (.w4 250866194392483294 170649128940284370 377395076357755190 252701889476890034) (.w4 250840907000388646 252697379737642042 232403187636050982 33848545178361314))) (.seq (.seq (.w4 19351406796537990 91268718629953038 186551253924648122 20060759430074702) (.w4 161782972330088818 248620321814682638 348965605498362782 66931613181053475)) (.seq (.w4 316001784053304050 70375191027466 18796716101927462 358393453686627814) (.w4 247353723075889698 118581291998186926 229191611929267586 184302744288434550)))) (.seq (.seq (.seq (.w4 185713524888769286 348966314135981954 18647719372425763 345443865296175594) (.w4 40184313498768330 107744986587267854 108158767836370106 243547849333607082)) (.seq (.w4 190771287073561350 341080088549072826 184302743948306658 139687650407943602) (.w4 92680392820593142 167830067069521174 366239252130239238 117869688990663118))) (.seq (.seq (.w4 19636579756966351 34130840233903922 311529523627623898 123223219691659822) (.w4 240172254114288586 233133365603931422 73959313557755506 341082424991357298)) (.seq (.w4 92679233132237942 161783410136124146 180641795571912578 252701893782082742) (.seq (.w4 366413815582370250 2463036319573694 249042598584713786 4443936225929703) (.w4 249460816730982242 228632931295501190 96197704965199031 350792671534581430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120269948411776290 242709089642160938 377392653997383634 53270747866400342) (.w4 53130006028812614 287886188301844482 154189156361510830 169946034223517514)) (.seq (.w4 121393636636167466 249042551442578354 348967765903086874 316177614668342059) (.w4 4715562705949646 20055167604039594 161922747682462562 355478360797813626))) (.seq (.seq (.w4 118300564465324153 53271061491161990 247491140556490214 246649438579005794) (.w4 340094105639228431 79136162941254 27241429481751530 51731405897279654)) (.seq (.w4 20200857145906378 28077603689013162 187397409874191370 73968169783601474) (.w4 334472887051948710 88597635584559734 108158767764278214 62983515793721042)))) (.seq (.seq (.seq (.w4 53553313774373314 53974452478477794 53130006073640430 250872860458035426) (.w4 352628984951146350 118576095040836090 121393636636167602 247634596738570594)) (.seq (.w4 229056062882519938 376412078540005718 277433716679059630 2464905619115382) (.w4 134199004139160122 237923980533370562 66923684655210450 247916063025338734))) (.seq (.seq (.w4 4684756205242954 287886819921690626 128990488801519842 190073543821693158) (.w4 355478360864528750 190074686335557545 158232822138476910 285070742870753682)) (.seq (.w4 123219371182981678 107744986583465998 267474897362944970 122237937009362410) (.seq (.w4 53136848019327034 250873148161990586 228635662892469682 300270421642386350) (.w4 348960644720299286 55953629435560351 127017200372614906 277468126852745034)))))) (.seq (.seq (.seq (.seq (.w4 4718406000377858 20055167604039594 130397339735107810 118571778690062950) (.w4 247916063141992814 14612164119299950 349667536135725909 17243278023139262)) (.seq (.w4 78814909369746 250873148161982534 134198257031520246 66925909144179110) (.w4 228631754472236918 117876810023638298 286863420456634954 310820961702184674))) (.seq (.seq (.w4 53552845606816562 341784286959175138 262976490516585234 65093667730562418) (.w4 52708188762087118 237923980635742870 123358450892218162 117876809923369826)) (.seq (.w4 73961215971630114 4725411069986775 119417805421482018 150105106576121846) (.seq (.w4 73959704198581842 316733314729579274 246649438743235882 249042551442578354) (.w4 161964314375956938 120828165326054273 275918189137692538 121108283093750606))))) (.seq (.seq (.seq (.w4 26107446211314382 28085635124101354 37652726301392910 241724008617804842) (.w4 104083080223857158 246646067078696358 247634596738567546 228632995753827202)) (.seq (.w4 88596604922565914 278280576855640118 55804439277676474 243838129193164762) (.w4 241725108299832074 101967185950607414 56087189853243358 53562131342231294))) (.seq (.seq (.w4 4716331554113018 53130006074426862 368248423870955522 171637096078974894) (.w4 186833961576894806 118580497402893334 228635602762934446 348970089480394010)) (.seq (.w4 377387577176658427 166571525857681314 302520421836853070 229056062882126690) (.seq (.w4 80007949690558 33707240605026146 267476430880312610 122239285491605490) (.w4 103944833820069158 228631668569606654 92823660204596134 147557106))))))))
def a9 : List (Nat × Nat) := [(2394,1213254085062013096217177186477),(2464,1020128788623811607531686715549),(2495,3855450512807710847018165653314547189376889776001738986633840068330228995748805230622),(2423,40047760296413035930503861932087459936),(2546,2854839788555980097218185294242554018098405406),(115,40214035490343772361532869645549322336),(2674,5152162891426897584444705016627217),(2681,82209649170123468113559563),(1325,370264603885449476094539607066827997454350),(2250,2687546084452377479183526342066056715202445329),(1283,35394874069289610442705874739219537933),(2416,4995927752351364660171504690254174314965475392),(2525,34397912433348966611164968943505096721),(2025,411090012525550289024864937411747239968785),(501,2687546084951081413563464061766451621016444958),(1150,42207126908582323758455545410233810961),(1717,34231779260851902024858810091877957649),(1125,7012672817164214166731498401413600437804769438101900757958115977814408785541868961809)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 53271950483853717 229056062885266918 166813943457586018 158408763156700634) (.w4 158440319422110562 234402038776801433 37226240638000562 28077710895023038)) (.seq (.w4 2474423266640006 132650892061114938 229055354129550962 247916647241030498) (.w4 287605897718113982 246651659047866078 301857377743870590 128709005361487913))) (.seq (.seq (.w4 241725846963032470 348965889011293026 354450317306139031 331930987685808942) (.w4 302516861209741942 254109350191897214 52848544015781242 246649438579006426)) (.seq (.w4 4443936226054559 249460816730982242 247491759030082438 4303198737702871) (.w4 312797123192881938 286757475325778986 65797672849319130 53552536410852354)))) (.seq (.seq (.seq (.w4 53410020761863642 349240079550711254 137863607891336154 302520421831479750) (.w4 247494400317918506 249042551461973370 92823655900714266 25658954216311718)) (.seq (.w4 117309603587621638 26117019780851882 33988118470525074 228347431838352330) (.w4 159246166982728030 287741525389413030 105485494423725418 238627388791266046))) (.seq (.seq (.w4 91552895221308034 190073633852556778 334789950026357102 45530327723348845) (.w4 68611404662245018 72552385169262490 120263463314072918 11471499028405894)) (.seq (.w4 249460902633996422 120127055077907366 53272440093088802 52567060421477862) (.seq (.w4 274971453590015294 266208655155464201 15559882681950426 176985885184819998) (.w4 124345159645076570 277754893019588282 121389036548333054 92823655900584290)))))) (.seq (.seq (.seq (.seq (.w4 62982261667204438 70863333369383726 278169249953680010 183315477335972742) (.w4 53130027605762426 301814552714353410 53692994727516802 246649438579006426)) (.seq (.w4 348963436654042146 277923955991158487 173320740265592969 175016749886145182) (.w4 245383290861199066 301390407469800255 15551730859321510 51728515410887454))) (.seq (.seq (.w4 163893179903579218 4292628705116478 123360027057784082 120127046468836274) (.w4 183320485138213090 247634596738571138 348963501018130162 79536600683059)) (.seq (.w4 277749928279216690 247775905457707366 52708545272416846 247917574813713878) (.w4 301535663145691362 243266370021952690 238770359644005674 250866211573533522)))) (.seq (.seq (.seq (.w4 253405374927279386 277791267160269498 4714708287167913 66502958257864830) (.w4 368245232735292738 243269647291457914 53835579051812138 250866194393531882)) (.seq (.w4 228776400380824874 247916647258462570 238768139231108006 312792076775398434) (.w4 63095796133728662 55671699008849394 237923976234994366 67345234562620098))) (.seq (.seq (.w4 287319707906279634 138425436641109814 241020213857556834 228776348913831366) (.w4 77483544455747946 59148261627202590 59887132130478306 109180922891541090)) (.seq (.w4 67347047918935689 287319707906278150 107316559087085366 73256935838786182) (.seq (.w4 324612092882519530 228775764610846150 92823935090891114 122938166873361750) (.w4 100806558180380130 107320832564595722 109146150724111034 11192300392615570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 277756138479353978 228635662777650474 104922630331767686 229054233338514162) (.w4 126702930106452918 119417788245681906 71887019773586 234399431499251722)) (.seq (.w4 249460816734265278 249042551460403562 348965592557496546 68612048938110611) (.w4 120823853215452930 237637849817097018 317331668169333350 366026993878241057))) (.seq (.seq (.w4 45669450273203001 50876617072902290 135742658333181366 138565963968743798) (.w4 124345150946092238 329540108291476322 277756138740845914 277471756044012918)) (.seq (.w4 121389848355735354 228916506492214194 238768749170203518 98594343779240526) (.w4 368246993634663018 229056071256313458 77196331320548230 267439735803153430)))) (.seq (.seq (.seq (.w4 71397637686122 126744813474087046 65798098074535778 101402986054224898) (.w4 131245131971103562 241016919683049698 246649438512424234 247634596738571186)) (.seq (.w4 238768749170334594 158409588989828130 348970089417877678 149823833389704491) (.w4 312799283569299754 376409939877761430 348963543959280254 27243877621731735))) (.seq (.seq (.w4 166142183430095290 142646616698983110 4433361890119002 249460962759082118) (.w4 285352673133402466 324618007293793562 228776348861928138 247919791174523242)) (.seq (.w4 267162353930280786 350795604986765658 169241290336577762 228916506508992338) (.seq (.w4 190073543839521662 282154129402173806 51721029164008813 324611491744384222) (.w4 149538054722228374 247775905457707366 348965592613330862 179240098654097563)))))) (.seq (.seq (.seq (.seq (.w4 234407055038940606 190074686282997694 228776348913834350 287361416451529066) (.w4 172760736645195573 324619785082054822 247775905457707366 368245438900805082)) (.seq (.w4 49336055580137838 352549436892862 20759498963756306 15551730857739498) (.w4 176419769737223922 267160412605060074 179378697084674394 285356495561631474))) (.seq (.seq (.w4 247634596738571106 229056062882519938 51159624418436798 46515090716819462) (.w4 159671536151371222 149540554469610010 83114658887175542 275642748337982834)) (.seq (.w4 123223481712845234 371761350663675622 239753623857858614 342352146210950550) (.seq (.w4 302524437763001074 372048439126727422 102671384390994550 61435214410745822) (.w4 73256545002523438 53270747857094130 53130006073640430 190073505068948442))))) (.seq (.seq (.seq (.w4 92823656037947758 66931857770091002 374265055742464406 122941950677552554) (.w4 89723466732602218 38494402701236742 81572197762082 285204664146395678)) (.seq (.w4 2463359168348282 118575394956051002 228917137752529786 240596536928705410) (.w4 348966168175252770 312228731464355527 62842593589667226 52989298683223282))) (.seq (.seq (.w4 88878453435730762 53272208190540606 238768431440010750 237918766431406670) (.w4 241020299866479286 243240317866286114 234399904025480006 78836306872138)) (.seq (.w4 2471610091638134 247775334131368506 241020205377330086 229056071244651554) (.seq (.w4 121107255583153030 88321280140182230 354543231238886 37509858621852002) (.w4 234408124732866786 122937415253172158 247634596738567602 132546519895186306))))))))
def a10 : List (Nat × Nat) := [(1185,73449327865972299208712209),(2144,4198966401406862321755457663270958),(1127,172126987498420020852477757632678343940437033666289694),(2037,370264603926014295301842947914722500026382),(2222,180358164697565557599807137799942251423362396543238161),(1974,1084509830251805960672935927961),(1125,345764273223708425638687735308126204968977),(2069,2832500923257613035978928035192832761853624337),(945,1569455792011390058619884357656609813739291095972144463889),(2503,328069590448132531246158892974846509842462),(608,768443643512919771303984818980294800235126818885364628643112259125265),(941,260770572262811980901247075193275342171551598658470048214112667678123699318572746602493132806)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 240881001201602229 348965957732604542 239613384638500535 65805223603668794) (.w4 101402986054224686 79591093603208010 120260800243502726 377387710320279870)) (.seq (.w4 249324060798422314 237783247328315982 190347554024135714 190076730554263282) (.w4 247916372212259182 240598018684821498 30758293516032706 33707764728798642))) (.seq (.seq (.w4 350791992923586562 228776314254854530 238768710515366250 288026835681347438) (.w4 241020291277331134 348965592613332766 15130102508194179 355926111624946)) (.seq (.w4 7952812813781346 103943360594779734 228772551974914998 190355014521133418) (.w4 240881001201604974 348965957732604542 239613384638497199 65805223603668794)))) (.seq (.seq (.seq (.w4 101402986054224686 79587511600483146 120260808833568394 118581515163337022) (.w4 238768757761317810 237918766431406670 350791198586247782 229056062979771910)) (.seq (.w4 238627762611231622 260691195324340918 101544964824966426 65656050559288818) (.w4 253405134418020154 333618218298147399 132364232826233626 98597363123293702))) (.seq (.seq (.w4 117870479205535430 190354709569406830 240881001201604974 348965957732604542) (.w4 237926999892332231 278731070305373727 86768361812725106 87901764924418374)) (.seq (.w4 37508166374195210 234401016391074018 228772539220697022 66928237233510762) (.seq (.w4 288026835717395746 241020291277331134 263295305942634218 35264403483861797) (.w4 94655158717452198 59184419670919482 60024777504393634 88457684311673294)))))) (.seq (.seq (.seq (.seq (.w4 273245151617026402 263256896058763662 20199654369855702 49328624964010302) (.w4 249042598584713350 73964806699293314 101547906916745310 350791670902229614)) (.seq (.w4 292243011683552798 117870848458034610 121388916450727194 240881001201605498) (.w4 348965957732604542 267472535287926251 71397423521194 62843169380306410))) (.seq (.seq (.w4 134342851137832418 121393636636167602 247775905457707366 66924272834516250) (.w4 288026835717395746 241020291277331134 278980987237370790 126455281375709386)) (.seq (.w4 25263158715813234 126601876972830954 298824736872274614 124908358728221114) (.w4 353184847091443390 131106876793234966 228916506407145274 137335253864881022)))) (.seq (.seq (.seq (.w4 132085828714957217 278731070559945430 11192442397331262 7960371847430718) (.w4 121389702334326514 247634596738571186 229056071473503106 240598087448206214)) (.seq (.w4 117870693845768898 27243610110404286 134766850313625330 126597225633353430) (.w4 352640483655822 239755036857664554 121247934049880762 371760057936842150))) (.seq (.seq (.w4 66219893910478066 73116224106990030 108299114426992114 255934397587328018) (.w4 98597363062607142 73960752153959458 241018758020009670 237924066532727486)) (.seq (.w4 228772551922753622 247916647258462570 238631898609816858 117872587943910018) (.seq (.w4 291302066236101014 284934562130231429 351074249922912174 247494400484774106) (.w4 348965592613326202 151969508728147655 289716840801838361 238624472725917918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56657870772312706 190073633852556778 134372735746906478 145460704805723765) (.w4 244540094174789634 284926779739544222 332644472038301810 121393636516897174)) (.seq (.w4 52848544164551602 104923072593332258 123359241199487030 53130027599990038) (.w4 246649438579006426 316593675876804286 294926816571494794 11193249694295574))) (.seq (.seq (.w4 49328620669174334 249460962759082118 104931220103306150 151403178603776590) (.w4 151363171153419689 96764339856811762 228776314344902038 247916647258462570)) (.seq (.w4 190074686179838542 158125558366808290 300412321957127870 350788325021515778) (.w4 151366813068365870 301538777190437262 105490549556973754 107323757684926230)))) (.seq (.seq (.seq (.w4 101968409928600486 114352282438536038 52707832282286530 53130006074426858) (.w4 246646212991982554 247634596738571186 190073578199391106 238768431462422894)) (.seq (.w4 158403640329833038 134379766649923758 30754893170419857 38501351958321670) (.w4 19069931851023394 377396278780429086 246643060377846182 368245438865807722))) (.seq (.seq (.w4 328385931618752878 336716367486584306 237920570298009134 15560612092943042) (.w4 83672360400789234 273244481602128134 11192536712939734 88312904943600190)) (.seq (.w4 354543132147854 234401561803295762 118575085691543486 228916506511609266) (.seq (.w4 127867608346205054 229056071472057942 81321733337586566 129693785554882113) (.w4 124491308873755010 4433847221423670 118571477866709114 92823973747297714)))))) (.seq (.seq (.seq (.seq (.w4 129134378773712150 129833534974794618 267191060342017639 239750269225731006) (.w4 255652699285686970 100700973696224234 101402986054224322 243272245838809930)) (.seq (.w4 228776314366658822 238768710515366250 368246993522985550 350791391692659746) (.w4 190357638634875026 228635602653485422 81321733387787142 267198284256582149))) (.seq (.seq (.w4 4714708038779938 350790670180483198 368249823916009618 127863948980588094) (.w4 118576168196312810 247494400416360622 228916506492214194 249042551460404094)) (.seq (.w4 158445877038229962 368251155236585605 162345836306571182 190073530953572758) (.seq (.w4 289681825240914286 238768431341576174 268884126805239486 18789036681108955) (.w4 34132455141605934 158548943528854074 122233526063798614 268887812959182830))))) (.seq (.seq (.seq (.w4 238764853732122710 53130027585051262 246649438579006426 20205528939341502) (.w4 20904828028260950 19492784258613966 37647288872927974 121248982167520298)) (.seq (.w4 330953779663673862 264102661068754342 55673026418642258 247634596738565982) (.w4 61433835733195650 94225369853658958 120127102140220914 349245877988821926))) (.seq (.seq (.w4 268881228618603362 229057815149488354 238627698031535898 235242756098598590) (.w4 27384219751219466 188805098073170954 117449026934734906 334332372571327950)) (.seq (.w4 256785067331092930 293516194816662654 119420799343725970 350788320726286910) (.seq (.w4 4716211535155334 285356495687712770 302520778321233974 249464750924696874) (.w4 247775905457707366 9233337883526 0 0))))))))
def a11 : List (Nat × Nat) := [(145,22107899806633297207546006982972462610525749100574),(903,8356909891989410380303441253220380),(2249,940910596869560741763616301109),(945,280426735339810453739294184269080164548625),(1079,73448589933158954902470673),(2596,2687546084951101695972765076135581289220915228),(1125,42207552839184000443534448302510817297),(2069,304927232540372193935900186139562091077649),(2043,599225548489183843743517188130),(1910,22016366374819415708288309214442512596525887594513),(2149,33905957582954545718634914260075367183882628403573737966509080167049102508262936765144802316056141828)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 238764853685856025 53272440093088382 229056062885266918 348966808009775970) (.w4 120972364885565847 73261149441036434 250866194393139166 243131538277340442)) (.seq (.w4 303960326936632063 57355900745126750 266487810792948382 79592373389165790) (.w4 20196171183099926 4716099580788862 249183323310066986 144930211918453678))) (.seq (.seq (.w4 228776314531552681 285352819160979818 300450002851271962 124345163790356501) (.w4 144862193716104570 294921190110332350 249179427657293206 4714836875219554)) (.seq (.w4 119423358924561330 300404171046322302 299002586000729842 118582571989144650) (.w4 352203164784729010 114356491628121466 57070672927853570 52709086416406174)))) (.seq (.seq (.seq (.w4 229056062885266902 253265315928152930 8796351865915974 9078338969472314) (.w4 352700610183910 335026628413035022 89864105641977194 73966391587048850)) (.seq (.w4 226805431218278922 302518055232674142 53272298391674330 246646213115184614) (.w4 121396832075453722 268924805468592770 136876856409787937 285204664059625474))) (.seq (.seq (.w4 237635861123115494 247491166314109546 247916075974463102 316593112889927358) (.w4 141652293047485830 107456665134369630 105493083493177862 260719931742686630)) (.seq (.w4 102952778015115882 73397707669047794 62708500403914202 365293679538669314) (.seq (.w4 123358433698317870 237923976339331710 241020299866479286 104922621745892990) (.w4 48741504128452662 40466204790686470 228631801814917054 238064718121867626)))))) (.seq (.seq (.seq (.seq (.w4 133212016540979102 348962929602528398 94935748859954539 243267843195209374) (.w4 123360203256694122 241020205377064314 125475023699778594 27243611192855827)) (.seq (.w4 136867450124044650 351922815076867670 237920488718011318 247491166314371686) (.w4 73965115928941858 228916506510042122 351959923606621822 94936436253329041))) (.seq (.seq (.w4 53270747908474526 351921513578171202 123360736025316626 247634596738567546) (.w4 241020205377067906 247491166328655486 348962431414505162 108307833371004863)) (.seq (.w4 101544805912742386 87752510540940786 141796603746126242 11192648383006934) (.seq (.w4 4714836860535358 238628011683417386 241020299869100674 73960752115031074) (.w4 365288036150873802 247491166435606598 249323450857754450 121393061094038402))))) (.seq (.seq (.seq (.w4 234367121620933510 37233219914498922 228916506508985278 30796975179897726) (.w4 4718723913023613 127307763452018690 190358690784815246 268883182849298046)) (.seq (.w4 228635662893255978 249042551460403562 352202554845502382 352238031320714618) (.w4 158410791640043881 376409965647565306 70512977023483 285356495690470066))) (.seq (.seq (.w4 172056362111535062 181626017422578898 247498055330636118 376409402842618210) (.w4 372291385125966330 141232111969311478 365854653909374018 160942093796215374)) (.seq (.w4 48594530564243918 323207982113293622 40465762508538078 121107162354096646) (.seq (.w4 122944643875934018 274230073483135394 52707823878605262 107878589875816914) (.w4 107316370109959186 120260800137857958 377387706025447122 70512663790970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127727081407185770 66931428506534470 134900870642994454 237923980636262246) (.w4 182473882538152414 228635662777650474 247916647241029990 376409402842618790)) (.seq (.w4 366412883614836894 287567442905863210 247491681629179502 141942532845054110) (.w4 157561186814857746 247491814801877150 43419037000378826 40190944644105094))) (.seq (.seq (.w4 35402670463320846 72413133623698895 273664052648674686 50746221913376706) (.w4 242149644231445878 273531175076567770 73256862960524346 104077380632382254)) (.seq (.w4 61153477468528223 176844112556664298 308426513135635802 118571477830402942) (.w4 254531506767206858 147142124351324234 338026912140039198 50032303812444309)))) (.seq (.seq (.seq (.w4 121107887982841178 112803229443368410 121246203228784330 118575128635704738) (.w4 235531370311781810 183172841370622506 50703720054328206 121106079831362934)) (.seq (.w4 50320607803901275 321094050754535054 914800162833282 4156753265623178) (.w4 73824275373565770 279303447917825370 50886074683565546 337981080450696078))) (.seq (.seq (.w4 273526952960528358 286903916621664898 100700595744213842 53270782243702330) (.w4 53130040554750958 349243077705011286 29917572135590874 248339585519517770)) (.seq (.w4 254390777864324002 42158636842818586 180079146290577506 366413815582364390) (.seq (.w4 235531370313619966 376410326198589994 115759257045935806 79316907040639246) (.w4 189084120661428170 51722661372302166 60175045470129522 49198204324751138)))))) (.seq (.seq (.seq (.seq (.w4 184722499865484750 315886291408460198 235672107602477142 17242384690253238) (.w4 248337102072677754 123502259347466018 347693582124487355 352485713601170218)) (.seq (.w4 315886291365466250 29071295747138350 168674491889028534 115759647832509718) (.w4 368391708358674702 119979157703037918 108305076019466378 366843020193633566))) (.seq (.seq (.w4 123504905127142918 14858672501263638 42151876643586898 353327101663452050) (.w4 70955145958506 232292372067459266 117879133629127170 348969423609473198)) (.seq (.w4 368417701526413507 100385560891302633 371346263364799706 254390769126025446) (.seq (.w4 342486312248608430 775629512871190 343618194962580890 316875907519161934) (.w4 148700351607932078 229478086312399534 123504338173892918 316907681770839242))))) (.seq (.seq (.seq (.w4 366419721394921665 316916460924770818 353045764148495717 266632632796784870) (.w4 49336592339376550 235387067788624362 366832347168709162 187114259711993634)) (.seq (.w4 12179106965855122 80853693579076022 52995857091986814 100558161668670446) (.w4 353050389907707138 178949574095874278 19219194929807778 74103332332961794))) (.seq (.seq (.w4 108305076077270214 366843020193633566 123364167638787590 168674491941722658) (.w4 13449068544888086 4302185006039302 17381223711712078 211108380606514)) (.seq (.w4 164593474061403038 367961902143054454 256642646441789794 100700973698585530) (.seq (.w4 14858605021563330 240035077146608466 32732282967237610 352625433084757166) (.w4 183884311393670274 5045515391578 0 0))))))))
def a12 : List (Nat × Nat) := [(2159,131781880324908648381095988),(1239,1079557164765403823303459340340),(218,10425440808670546019659806486396939),(1119,628935503382685147293861617694),(2674,628926134207384959038123130897),(2419,41874819788303764327721266601433210897),(342,2709737985791253569231271323450210950963665269235250602042),(2519,190085919595638686293903153057061599652305704470167569),(1198,23386535311554022843589577542024755170036572061700),(2617,1483636042636528378556357563773508773283822640985449168926),(1058,90674048422854384939278341),(2251,12756450126458651390926781681966555349159859357027306467196945),(1174,645636972996704594640136523021632714998867841133724776475508326961741044717995128631236602835493662473192857191462322180)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 368244785818702425 123504295115298074 366413648318766282 316874095347042158) (.w4 100708089444804286 59885418399992430 347274164839876258 312648719086326658)) (.seq (.w4 226946327475593714 229477510783768894 347272258700481107 81702525144467698) (.w4 304487173122361454 340799270644026154 84515003141662514 343616030549411522))) (.seq (.seq (.w4 165014707252429346 108307919096587750 352477144831297010 254250036186261690) (.w4 229478086312399534 123366078819408158 259312591348111818 66931857770097098)) (.seq (.w4 190181202657748830 171777683335747962 172372007857492730 342635837189065733) (.w4 73961147401446918 260857765880571403 28077603634881986 347978862612780206)))) (.seq (.seq (.seq (.w4 106048401503889730 114352282438535134 88455747043657470 52567099070285274) (.w4 323496324935517670 229480053272417562 342631027104879746 66925935195523126)) (.seq (.w4 234268731645037846 123504342468991526 354633936005307594 18788736028312033) (.w4 19783321845825658 633372400877702 32584755086295042 310398791897908110))) (.seq (.seq (.w4 325176666346039574 353888595698854082 133349382263351178 117874855816531242) (.w4 3452288332409006 32729379645228206 248341170213158986 376406710023821826)) (.seq (.w4 43418504104224446 122520021933688246 84797384140984094 88323977459083590) (.seq (.w4 370072530690049522 32582985904367082 254390588711314410 325036826454072378) (.w4 134619657613152146 366413669773283162 259316014436784642 100391836138285514)))))) (.seq (.seq (.seq (.seq (.w4 96196072916977114 98594339720734282 36919357466412910 261561229880131606) (.w4 177681935908284622 190210475986462678 234264638427178042 121671327736470054)) (.seq (.w4 229476724792691442 276736037806871658 358817882518784686 117870474969681334) (.w4 252698410529785710 356562088459937751 262828765124034562 35397095421838902))) (.seq (.seq (.w4 186268069477942030 232149066503759622 123504338173762038 98594343917391234) (.w4 167550022315216758 233872237349245038 25685182229054177 28077577776081102)) (.seq (.w4 326303627213476794 170932876044737026 229476724951158038 167558930043966570) (.w4 51017924935916558 177689216206438890 357826290471341430 186276504856626994)))) (.seq (.seq (.seq (.w4 96060725394474830 276767699223512554 250873294102136294 3036806156589558) (.w4 123360027209433658 98589439065001398 139270153643166998 170931291196041442)) (.seq (.w4 175405046173867022 23153294745862786 363315434654861126 240170385772847766) (.w4 123221093681535862 326301432444560138 358811989714863678 117869689072195962))) (.seq (.seq (.w4 170931175147902058 121675270383274738 366413815582369630 235672112095107526) (.w4 376410326198589998 340662553170057671 145603731542051066 120262818842347378)) (.seq (.w4 336581569863951966 108159871592638742 53553313782369070 53411524000417274) (.seq (.w4 355721657646777846 248332584722834410 254530750781139170 254249984563420222) (.w4 155308592376909078 123363493233889574 259312591346673838 356108115858368970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 182613980123432798 172474245117186434 187824570060154763 107742009916952811) (.w4 152351915391519018 179091033116970118 123357020907972426 172475078469030982)) (.seq (.w4 229480053410300834 356177130316955722 165439135975019353 25693935438988026) (.w4 211121289101870 244532934400738742 179098128372138426 371057564353760718))) (.seq (.seq (.w4 168816874611746274 108159871826732938 53270782235707670 355721657646777846) (.w4 248332584722834410 254530750810368226 141519303635049498 182612541345436034)) (.seq (.w4 234268731531006758 123504342468991526 232192321136172234 372332005754087793) (.w4 66926476243445446 16260817088879506 170931329752043382 363008148239620722)))) (.seq (.seq (.seq (.w4 117875057560463730 96764223843403630 100568288433899046 62840897065263246) (.w4 17637995178297078 177685625291998418 83248739239009554 348122365914843470)) (.seq (.w4 147987159131301770 123501395917085230 17356520336987278 343621540741580162) (.w4 100389203017007522 294222794273785306 117874928836487538 78466502706693998))) (.seq (.seq (.w4 82129595223441770 21885210111574022 372744077575528970 291400725762090362) (.w4 53272431511153038 330529943871751642 234123939492208782 139267026959669806)) (.seq (.w4 226942032566226198 84514719486777662 242847275821241274 238203222244793470) (.seq (.w4 87189268643751291 261851367848477034 352374169731078 374295106535891466) (.w4 53832929062881738 100841492219102706 164602794457114666 371061799362299962)))))) (.seq (.seq (.seq (.seq (.w4 268321444002335074 233557626684253862 259316018730572286 184720786059627798) (.w4 185143934894932430 227368338240508222 348156631207182906 65664168047479405)) (.seq (.w4 66923255176043874 775630338435063 343621106950413238 251297770002776862) (.w4 123360924791677038 117874928834124326 184719239895517038 372324197518868942))) (.seq (.seq (.w4 139264484396436918 305725924580070398 164594045274095618 185989944607318846) (.w4 144055529167333762 233557626748076350 180081529942907434 144086942434794098)) (.seq (.w4 144050503810885609 274516560722070842 61433921666615474 107878761649997306) (.seq (.w4 94367159614901094 251435191659989618 354456308916886494 3450110831434366) (.w4 118581992059901058 123508508464585462 180076195589590902 358923870544662846))))) (.seq (.seq (.seq (.w4 84522635202333418 349248991808263098 259313935471945382 184719995833094906) (.w4 185143934894932430 155314798695749942 376409497376723966 48594732197423278)) (.seq (.w4 353108635092094 261842769267851278 122374942021719214 73124204328459430) (.w4 242844672952707442 235948093939589234 235390594169900466 117871355421465130))) (.seq (.seq (.w4 139260240882763630 120126715715849654 300943315134253990 72975680151034662) (.w4 371936254454073934 293095949236635449 371900421505223274 238201152141204454)) (.seq (.w4 372323067810749054 246784764404737243 261843331965590718 211769851053202) (.seq (.w4 122512814736475566 28088603187680430 177688533021558606 94094356401948138) (.w4 241156360014466214 293093565707519450 233596173910878042 0))))))))
def a13 : List (Nat × Nat) := [(2425,8296139426341961344943047140589664),(1224,23386535311555850958044094946152045613158062686254),(2434,345767098827163820837318597178263654776928),(1082,41875225632090364158529150138108321809),(1649,5152237171457803053536162605154321),(2556,2832522706480483251547889963019709035808620548),(2530,329433378939764845366282562438724439859296),(1906,314460648440351473372219285521),(2636,181107915305152478095344577742013085838354439054557214),(2557,1569456540300362184685796112766632341136150664670004117534),(1190,5152162894450983020912354070347793),(2649,328066267094110096973663800088576614006789),(2642,1337048088879825615571373105309),(2358,181107915249374753472735090650528217389502870586474526),(1659,107275456219625862021354655905750554267810597266715763925311231029333006051039028568524453624211189687691774335310220048060024741052998432128422502312681477)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 235672112096811501 117871355424086574 184719239895517038 104923463564989178) (.w4 331933882790905910 180078355976758982 185956535283289526 261843675562974398)) (.seq (.w4 71942869812642 320530439354646550 119145758071390982 175438464083106590) (.w4 114071039371446106 88458933940455786 264658463957255674 100982238357956570))) (.seq (.seq (.w4 95915598442466098 147992596850354546 349251439915902170 167551181854026086) (.w4 16260817088882674 139263341825034830 170931175190630718 366413669659253362)) (.seq (.w4 123504342468991526 25656493225614538 75821318079198 342073385731425038) (.w4 65799313614372998 96064852771146754 276765405533768366 70588580197369318)))) (.seq (.seq (.seq (.w4 368247294170695534 181204290199954910 118577044258361234 123504342468995246) (.w4 190072955428739938 376409561792717802 187156324728118150 296463684603675933)) (.seq (.w4 166707349670013414 98589443175685630 1444259219444790 31173415975066810) (.w4 7811701574795278 28077603572617302 338552809464073506 53272212480789034))) (.seq (.seq (.w4 89863813431887334 368248479738043354 170227547834749222 123504342468995246) (.w4 228635602762931402 234264539727992090 238627496285907402 170267826083535490)) (.seq (.w4 140812699901307221 92823926500036022 275357033225619310 331087602397023602) (.seq (.w4 322362586582421158 107885625051122678 67626723320859430 65656037674386906) (.w4 257905628640517838 70375210680814 377388028148252810 323492725634174670)))))) (.seq (.seq (.seq (.seq (.w4 237642982286363214 255938271890184814 240875220166181446 272117976227846762) (.w4 229056062979771946 348962371225983878 29351662620805875 26247556639686714)) (.seq (.w4 28077603528049358 137050325723189046 243275750530026225 81700785703029754) (.w4 52708420719150978 277465961955788258 272120114998348130 134626160405450282))) (.seq (.seq (.w4 253398344074074726 123500764604075938 190072955427953866 376409561792717802) (.w4 187117777396636550 348969784482925846 92123718063264487 53131393348470346)) (.seq (.w4 157141061797748666 238627698077011554 123508328089588934 190073530953574858) (.w4 25655118701730158 315886119394804446 28077603539457294 179093605855601886)))) (.seq (.seq (.seq (.w4 259037932349754006 149113394079401654 182614087578229194 157699373139042234) (.w4 141518826928146938 18897026274889142 75370295897162090 275358215360678142)) (.seq (.w4 84516656661205598 49469757630909806 211945964241442 4861230912700418) (.w4 96342196200996998 20066609059270038 234120430546264274 368249510483532322))) (.seq (.seq (.w4 289710862202245926 285770642037086846 238764918059111662 103514920421758170) (.w4 53130027565255682 190073505085856730 247919791054985582 46063489141119490)) (.seq (.w4 25263768606409526 28077603528054022 107317800312311246 234119069198263370) (.seq (.w4 103515216662301434 103936260854188706 285769091539340214 238768804860207146) (.w4 141517297992931966 172479364874441090 249322261276071110 228635615650061226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 232153477331098490 235672120583724234 376409561798613542 366455885017845170) (.w4 100567546195937901 147009702090182034 300271010044253170 100560420883311051)) (.seq (.w4 66509151536096922 179516183419493434 300274918473275770 324480507958307275) (.w4 53272212492323550 122231580554758770 180782786604898934 122937763328367506))) (.seq (.seq (.w4 119418805166247230 4997806485998382 37517151363730034 371483753895759194) (.w4 254390584718458978 179515852738599994 350795115574139270 122945683059578142)) (.seq (.w4 116885497278303530 111396794226810918 147010853141416778 66509150419522546) (.w4 264943800196471866 235391027921230202 5559966170261219 166570700943725370)))) (.seq (.seq (.seq (.w4 120260800146117162 5137242728242886 122376810366306154 319688252078882826) (.w4 68329092157744134 88460604663596978 102108778030499290 345591556417588034)) (.seq (.w4 254672244274306114 179656594567004242 118578912640701458 348962242453774678) (.w4 290702608727188351 324473326796475714 354916779884802 232431065164350954))) (.seq (.seq (.w4 254250036189141898 179516183396550342 190213718670384490 234268237504652158) (.w4 116885497218403614 37619244134770862 232435115318641874 248057397614549366)) (.seq (.w4 147004788521373074 250875781025179518 337886174654964054 253122173374108653) (.seq (.w4 14849362292287203 166571246643128546 370678009495622086 232436128946652093) (.w4 118578328296293282 304600866589973386 297589872272015362 181486070334301938)))))) (.seq (.seq (.seq (.seq (.w4 370632281108189634 308994671779620542 119419416317860218 120263231192762438) (.w4 254394501718543070 335176750516476986 122937411203442050 123359421742648618)) (.seq (.w4 75086750813719802 350232895600920042 61856009542600775 313781662956196470) (.w4 122382561451515786 314908585002606310 88464169454610142 56085811175687678))) (.seq (.seq (.w4 70863333341334318 52708893120464362 94234509807125974 323494280347190770) (.w4 248336175305529722 53835201321571314 348969290636789238 100706127830492895)) (.seq (.w4 289047272538441194 107596414842905969 256642646290795730 120265258592967426) (.seq (.w4 289008076957099270 286901524007813254 2604556541169738 229197998466343914) (.w4 248198139187632506 179521427749280650 345586385340404158 116041170935941190))))) (.seq (.seq (.seq (.w4 56087189857963162 53270782216833058 250866194393531870 124204452201703110) (.w4 116886248709890390 234303383437125806 120261818135553513 66507051365370674)) (.seq (.w4 281443544113679890 108722314734545089 123075408401469218 641906764096438) (.w4 122937411079701554 366413617995386154 248198130715662906 32728464816537698))) (.seq (.seq (.w4 248337107174096970 348962805130926458 276341728712761151 136313326302858666) (.w4 119418363885194646 354880780573156358 53271838823222274 245660389133189570)) (.seq (.w4 2604556477212254 229479473443050786 248331403651783702 137715603177675662) (.seq (.w4 237923980540317510 118582022183655994 366413617995391318 116186242284689923) (.w4 345336254977215086 0 0 0))))))))
def a14 : List (Nat × Nat) := [(973,2074169412426856542037981193694676786910158852),(2603,76773209742102524005171217),(2674,12856883766197642718405977948840261835143723411395131883388956),(695,190835670258978833573711163057132206169486071834058759),(1672,2854813927096398346990473855880880058714816540),(2400,21468314412559040857589637531443388524076040978460),(2488,918839886160134208),(2633,84753730164344364260067428965285094447014040097639084767028756484),(2271,2241380076167061027259945673007547995968815108),(1664,180358164697564196470339426810500839281855100052815889),(2453,228340977882104713312706760355065182123900016470278531988086308976)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100982452921640533 342487725241862954 254249546477935682 116886248709885386) (.w4 89554679940843374 277049500484832266 334472963193281190 52991205661280746)) (.seq (.w4 89159906899592698 300271186204756446 277050594616642810 183452924826815270) (.w4 190067951775057734 235954145435130854 242709209953798622 85079378773090646))) (.seq (.seq (.w4 82412430783776622 114915674772284786 336434982450695398 256079683682241686) (.w4 242570632789034466 362893222271982602 124209288460576822 85079378773090646)) (.seq (.w4 238912208468936558 89582957171647778 53552257193282374 100841492139148770) (.w4 85078824735935274 116891647733466990 184868460013456535 62146083141650758)))) (.seq (.seq (.seq (.w4 64810152626169390 34130771575635982 96205388598675922 113371385045519762) (.w4 248338885400135342 98734351238894878 251157242864666994 348965802998571350)) (.seq (.w4 184164119736526171 343475245660309830 64816827105478374 370775612517975898) (.w4 240457328330607278 248333134478642326 183455815280434062 66923272112645466))) (.seq (.seq (.w4 116891647625734330 355548348475710002 20065977722152030 190214307080511526) (.w4 362199270401743226 256080837964170946 252556388754465526 184861394727535598)) (.seq (.w4 362199001133024730 183454956118286678 88883465844990227 114210702044930390) (.seq (.w4 88883126577079478 371767166009154134 121809505360480310 98731138647927038) (.w4 235948441563893170 183462515511725374 234266712914077882 330918111208738042)))))) (.seq (.seq (.seq (.seq (.w4 238910865450277454 334466148232273026 101544831703254874 53552257226573274) (.w4 100982238217438690 124209923865512754 366834305734347510 116889633331813346)) (.seq (.w4 164144187386177710 121817850573554238 190210334366566822 58197646697765242) (.w4 240175862175304146 111959138524568114 16683033974738290 231021044845714842))) (.seq (.seq (.w4 120262440808944270 5137457564160570 66217003364058930 232430661437557018) (.w4 122232370850244842 248621863701912234 2890923502541674 118576932642953586)) (.seq (.w4 235948441563892470 366843462838722598 234261116617432034 28332511228537006) (.seq (.w4 17381653202151394 211692522119010 4856725409955842 20055223392469126) (.w4 226939305430813994 97149062704470334 73116108297275722 73964665052005858))))) (.seq (.seq (.seq (.w4 314903864822010506 121815698821684334 124209288460569054 235948441563892470) (.w4 336441803135323454 300271096116881598 229483656928890106 242605336082060574)) (.seq (.w4 294222794200655037 114922482435168902 89582956895348002 53834788731947846) (.w4 101263687380174322 242564130028456758 66923272112639434 234266712914077882))) (.seq (.seq (.w4 242603446406417658 121819259419693993 289567994476822954 229479413624799330) (.w4 34128855975012530 190213727160179150 369552109651434386 313070673861743157)) (.seq (.w4 73968835238235526 64950507986424458 88314794779279374 370780006292980682) (.seq (.w4 240457328330606278 226946203131124462 248331403606828786 366983268283259786) (.w4 124204452203274278 366834305734347510 116889633331813346 241128770442832046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65797651544745150 53411502525844270 52989667171730918 253827729159292718) (.w4 164002432048241626 69070592478742442 96058432045651057 4296210935522986)) (.seq (.w4 492737992001450 69316505323897802 52713759272149582 243553664800592618) (.w4 229479486358493958 262974922838186302 251294535903938350 122241269910936554))) (.seq (.seq (.w4 336443624121113258 300267050149947578 366412647349684982 251191881931753326) (.w4 367123661979199785 251153390436555438 118578482991662958 234303915795745526)) (.seq (.w4 367265237229051229 190070245153113966 247490577895072554 118578483125754722) (.seq (.w4 366413617995391318 91833975268874755 107876901928639790 311389121232440318) (.w4 326449059142638898 121671323501660050 92683369405946910 285491068848932414))))) (.seq (.seq (.seq (.w4 252703993781617210 322260667082933822 262830062054089837 108019314454496730) (.w4 262975425364691958 56234460229606958 253260823409533270 179514864814070818)) (.seq (.w4 243549510622747662 88602544884226822 53270747901529090 326479553200588246) (.w4 169803978331331545 252696988881984550 242710116178502599 107884031611184634))) (.seq (.seq (.w4 52989272880908826 277465961955788626 326307522752617062 326448341703001966) (.w4 116890195779193786 316739549882321654 116889633150536218 305864896956271350)) (.seq (.w4 279158200814994742 182326629605509498 34833020159853958 71715251355658) (.seq (.w4 229339328848004130 82827445798740779 25130159742487918 305901480104896366) (.w4 316732245296481590 34833647248022886 71887033270730 37507676730753034)))))) (.seq (.seq (.seq (.seq (.w4 299146063670088318 190216016479984542 229332744788051050 180782868092230010) (.w4 289570988031806762 348960438590046786 3458073768137343 118578908345467814)) (.seq (.w4 94057493510037542 166573428261456990 368522180694707602 316735234598971294) (.w4 146970206662233510 100703190117722014 101686565565441838 376548233510332098))) (.seq (.seq (.w4 116464066309595478 234268688706374902 248338301324268159 166603085101732846) (.w4 81061326691765 2886332182504430 229473482219921066 180782189487526970)) (.seq (.w4 337182487117630762 42862732119973125 181349335780884482 41738095227244994) (.seq (.w4 248198139215020130 364158872056175498 345584632950105474 300267050266732414) (.w4 250866211573533522 122379154477000382 323625933957832594 347833916111129170))))) (.seq (.seq (.seq (.w4 248332301081057658 159812896426370854 261425375903027930 53553687455533686) (.w4 250866194393269738 234266712790602366 116745300791994082 232397862139275438)) (.seq (.w4 79046756991970 39764149443559498 32869206688605854 133915948796418962) (.w4 138138051869478514 366413845645169278 235353349394733570 180788194032553382))) (.seq (.seq (.w4 122234260537256395 248342068128453918 376548331249576394 376554637324626383) (.w4 4151762353433035 33003029409112658 160095896161818998 348959223110243346)) (.seq (.w4 308426212177651847 41739452256690774 248057397431697506 119426872116324486) (.seq (.w4 99856978281702786 254250036198581854 53272212671237418 53692994727511526) (.w4 4690636114435034 365046461433315330 0 0))))))))
def a15 : List (Nat × Nat) := [(2433,42374051305526408782447260054582345824),(1805,42539961376466268737769896305977507936),(281,18636086230019218032757710901741630283985786740753),(2641,1569456539660865989508281192856426728595971257734019940382),(631,104913019179177029246969407415625328279937094274885209055873253472),(1166,1164826824826538713192182236230976552948683313848277630981),(2116,4315542685273113583239545672902270503290519648),(1879,1569456541122512621160381481737203071596799117993930653726),(490,4728073798024365522381415397776171076631781393),(2212,23386713761077071980669881201699675930099293708384),(2319,7849926414759872864160804031267016),(646,42374030983494260618108067971085369374),(1664,328069590387208540783592892429758684708881),(588,8965456465265476378700606749253786),(2250,42014378598222206909931537),(2395,103679242144007982789162277175377789599906647448390922452645158929),(1183,192330786110578953176264012960112629778876499444875281),(2675,62266764043593107401867310),(2674,105324345083301254845498662682567004872523720350808042652880601105),(2587,7068197150084332582455911588441658340349535175771801764951722969807577105),(2593,50890717509800272175097567399813571311893744626612838430006244191388905357323)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 257201460423625493 335739644482226770 3449342136228214 20344141473448870) (.w4 179521427779822882 364163742402417086 106049238759443062 52989298694621798)) (.seq (.w4 53130014664099306 124204452334083034 376553838212751702 85361445640185534) (.w4 119415804269494714 5005653390858726 37506551385883542 98730966920403462))) (.seq (.seq (.w4 248198130715662906 29906795945984098 1942143640343842 126742541439536929) (.w4 367122356337969530 53271838823229286 15843513826872150 2604556216896934)) (.seq (.w4 3449342136227106 137712253209740198 237780202215116614 376554637204724330) (.w4 98730966917386878 59009276378687662 315184042852681854 144328044609480302)))) (.seq (.seq (.seq (.w4 252842669652910422 254390730628078198 72836775328058810 77757546149120430) (.w4 118993887907880886 4715326620897286 186973367605725870 64953260823609346)) (.seq (.w4 286200929283802930 61012473708095670 58202310975235890 109849017826084698) (.w4 93945192008976842 101262239976982994 99856999735692086 238346700001061050))) (.seq (.seq (.w4 300267221950209082 85079387489241846 289574582866094254 88742692994787006) (.w4 242852107728389602 52709038127684338 277053014012136018 236378461230571862)) (.seq (.w4 62841309670737714 100417815079093722 300266839556295486 62111191792032306) (.seq (.w4 167127698087544354 96205388688984530 353047327714643346 356845706510665390) (.w4 184582814681596842 366980201461517610 293797213245777598 93521678135396826)))))) (.seq (.seq (.seq (.seq (.w4 111678034056125014 235955562798459134 334473007086996583 53834823141493990) (.w4 111678274448066034 166992149058889798 32018098728797066 353039991687024734)) (.seq (.w4 122234260294926474 41738331125262790 183733411999318950 227086940619479430) (.w4 248331403606825266 289578577465116422 98731138500336178 366412647349950978))) (.seq (.seq (.w4 297846905793087342 367017348804978470 241164052425804997 92965565816310554) (.w4 100419438602560614 248190666028812894 53832709949293730 170364346758399474)) (.seq (.w4 65937529952736350 226383253024868166 253827729089955630 366843020469020862) (.w4 98736511509663018 366412647349950978 370748924761147246 240320465091758546)))) (.seq (.seq (.seq (.w4 66931870769289782 118576417142278514 297840794240748278 117166555425875654) (.w4 180781571076073254 247490577895068954 118576417246485346 166609183879930198)) (.seq (.w4 44828521716580549 11330663030129918 42856070636053702 4714879812829510) (.w4 231449892738893110 367685229131928474 159811036650342778 33009939881984578))) (.seq (.seq (.w4 247210889579922538 229478279643208554 118297960687183550 241157438251409878) (.w4 93944191290514734 282530518650889175 368528206435648454 65655655673564562)) (.seq (.w4 66500299688838962 356845706509884314 253260123494614590 180359968378526754) (.seq (.w4 229477656660348150 39759347843799410 179521848453043210 166570529300485114) (.w4 121113157130888894 118289861352162682 229335356032229154 11197196972106711))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2894531233523430 368240851720415142 33003561925941626 280113686077446518) (.w4 259871783098320262 265508425160524842 280180153703013278 354728919182812905)) (.seq (.w4 342912278675137518 255238333748553554 241438913020764630 300272272773948742) (.w4 116747250707139318 39759347843793474 229483712653759498 62987737801626606))) (.seq (.seq (.w4 53130027560536878 250866202983336566 11304881455307814 2612695182016542) (.w4 12040148624417774 70388102922390 41596549995758806 229191620519864146)) (.seq (.w4 348965605664162730 367817909331984727 2896017029537630 98738044811149654) (.w4 116747250707139970 180497042174706242 179517669684350190 253546241286672830)))) (.seq (.seq (.seq (.w4 219221874616043 4855531428062938 119417788581220426 39769578584745706) (.w4 20343570224972714 169804656803255306 166570529300485114 367722522413042926)) (.seq (.w4 289713400519924953 146859914957497118 166425690226892734 377397339636966254) (.w4 62980376118760630 53269141765693058 53137187552690754 181063965111034862))) (.seq (.seq (.w4 249324116549637158 228917086330756006 229057789460814178 234266712790608082) (.w4 116464066372770854 367722522413042934 137751015271239497 260436700113602145)) (.seq (.w4 262828876612831050 11334442427295470 315895400929230934 351845873025358) (.seq (.w4 300267049950970914 137719365680438302 229478279641892414 252698637901435886) (.w4 47499819556972271 277047134092591550 52989668061685266 122935465277725998)))))) (.seq (.seq (.seq (.seq (.w4 98736511720561158 20340769928846366 368240645665134962 248761097780138430) (.w4 66503941692396830 350693286216142922 19642910633427477 166281357637125666)) (.seq (.w4 329397360690274066 122233272791275982 248614802607777518 356845706509884278) (.w4 366413063962691134 20340770035276838 229338731847422970 169805258145212642))) (.seq (.seq (.w4 348963685706174910 85501651329263343 180357069402344066 276769880851291222) (.w4 354167734224225370 253546314157723722 33003561877443006 53130027560536878)) (.seq (.w4 122232121446172274 111959603614358763 14857531143032178 310823817635628146) (.seq (.w4 1064570032949310 4715232280641658 307863258226163746 33003561752534698) (.w4 169806782987834362 348958690537705918 314907919447656511 318737234743724822))))) (.seq (.seq (.seq (.w4 265925084155676105 4855608704696342 94650322468667510 42576790509790050) (.w4 30339793191771998 41589124299948482 2893873871264242 289715827340807486)) (.seq (.w4 300267221825167042 367680401668770550 179933886245569090 179517669684353538) (.w4 114351444968018650 75085612647384634 52708893120464362 253549286416778710))) (.seq (.seq (.w4 348963685706174282 39762122223426795 264806735067677114 234405367116800930) (.w4 300269253348761258 36521964704828802 229199110877021218 35397068577679038)) (.seq (.w4 39204012693462406 47924845221315742 502457527240146 349943766943203350) (.seq (.w4 4855608709283922 66509593792282758 368250339435285826 20343570224972714) (.w4 179938060889166830 179553000083623370 0 0))))))))
def a16 : List (Nat × Nat) := [(774,191583410922670444739684390047267212981116152503336990),(2607,1569443819115923183400497025993725465131588307607878680672),(1183,306288361987778489946738771012357353357329),(2293,93183956757504135306880738054318148466514253156773601148077907761790533640199),(2537,717035507882365816404840493514415400055500431929190939187069959177637211935055889),(1990,11374994721375016516953215094521258357729094931931107870997987413672992775),(85,8136104755468516709988804222074336378718660041290423132717073),(2612,23477879161164779227675146229181749367722725326865),(978,918844288032464960),(2264,6110752670930158400433169737620919841263976478),(340,8014468981517152400556862986502835698803368444204425494455283616935719596711756283915),(1275,105323591720739859754176420012136969592410518863129637738556571665)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 252698363309921261 300092989175173758 11331212590648630 118300564438454350) (.w4 186557305427140290 100699414531866950 53270747807811326 52574237599269442)) (.seq (.w4 159953681149527526 228635615650061274 179517656686205874 300267050044303570) (.w4 252701309656304374 367722522226924582 93945338258463429 65656037674386906))) (.seq (.seq (.w4 14717900681616414 159990931547692518 231030600966283053 367789292821613958) (.w4 30054504284887578 100567490540668230 15700250852395574 300267221863697830)) (.seq (.w4 118156854798781826 247071659670446118 2892121632611226 52708990996686526) (.w4 242705026603623534 313073194133986318 86875741290564030 53836480982091990)))) (.seq (.seq (.seq (.w4 121818125298237758 252560597769594470 88743007564012710 167412767923439646) (.w4 120260800146117186 237218454726842790 64673387983477314 179520731949639430)) (.seq (.w4 253264259360432470 85079387507072014 289578602955483310 190214251187471934) (.w4 177512208775715194 18792116169680682 344604237945576158 98731065590751766))) (.seq (.seq (.w4 85079387507203086 190214264147348766 52709253932587386 56226488762828614) (.w4 119002704563767150 2889630384982702 265649064001735970 247072196563242282)) (.seq (.w4 57217118591849758 318420571055523578 66922391893640902 79594727159536043) (.seq (.w4 120260800208376386 54256417095752106 5137517483854266 52707823850822418) (.w4 65943538441322506 122935237639604038 61020947790373722 118578384351858066)))))) (.seq (.seq (.seq (.seq (.w4 253546297104081238 366412647349951522 166564533650392942 190214302801926514) (.w4 315012734898870650 115617463788184646 148129717707672798 355014096138735022)) (.seq (.w4 3032919105540150 36671756031040870 351845873026014 368528266561389602) (.w4 300274613469121834 229340574405561730 190214307098467182 279584664029206906))) (.seq (.seq (.w4 70959306571782 39195869647929878 146441812776780958 329828021651574074) (.w4 98736511504421870 85079387506412930 56235847262349486 247353675813032574)) (.seq (.w4 229478279643339674 231031477055586882 119980376480392894 315886965520796962) (.w4 492583406076462 41588969369962314 61020947790373722 356844370752244238)))) (.seq (.seq (.seq (.w4 366417101140853674 56228232565426030 247353675813032574 348965605498362778) (.w4 234398310513416615 356707266728886426 248760509586935082 2886125894833438)) (.seq (.w4 100982233911034935 357264543316117926 37932423180522014 349672969265418202) (.w4 98736511561180318 66923272129813518 229478279464034342 96197704965203675))) (.seq (.seq (.w4 265652680227094850 246927542161579386 492738199231342 33988114186175434) (.w4 248619767647771086 356744998193796382 163187546786307245 356702834305337766)) (.seq (.w4 87610742275639182 243412927194662650 262969614096205298 39197394170218322) (.seq (.w4 61020947870453158 33013620679183762 190214251247506166 234266712790604154) (.w4 117171692380560398 367678730926492018 354982181421909566 74355258984432034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 86908060081915926 275636159852256798 109286036680443694 57499778839285182) (.w4 243412923073496702 111122802031667450 74945390549863210 52989436103034806)) (.seq (.w4 253260729024322862 117171692380560398 300268909697109298 366413063914981746) (.w4 265501368422795147 3209317905141034 123920434411537765 116189093928572018))) (.seq (.seq (.w4 52989307285342830 290000149731937078 234402030138497550 212242520147326) (.w4 3166737373921282 253266273723816862 348962178173312014 109425834845308855)) (.seq (.w4 253405576834123390 74346363971504498 86908060081915926 251570015001708714) (.w4 109847385737332350 54256417135724430 88456193708330210 53270747857618426)))) (.seq (.seq (.seq (.w4 93804411557317246 243412923073497714 300267221984811718 118860546535005214) (.w4 34518754242660142 34692905637977446 35264376592204654 72834301508557250)) (.seq (.w4 275637710574520542 363736380259766254 70512641647814 123638714812407750) (.w4 115056403742789058 88175388784797046 52989307285342830 94515778406386486))) (.seq (.seq (.w4 190217420929571206 121671349102249910 85079387507072030 329822803208637726) (.w4 98738074927041850 237355846670552454 366419214413013850 170368336752871278)) (.seq (.w4 367678404403075494 69499784401984002 246966033556247837 255089766720277117) (.seq (.w4 237361795025929698 179512786260135334 253260123494616362 66931857769438242) (.w4 183733411723028690 252701210689477122 300089630415721086 4014628348693814)))))) (.seq (.seq (.seq (.seq (.w4 118571477831459602 39055132168980939 30900685775373470 112665764726898690) (.w4 307305925902011842 147425454959306306 66928413209856758 62841034568696386)) (.seq (.w4 88742693952883358 348966142415805454 119978792903285615 349951983546078122) (.w4 307027328554703582 70512628534662 66928413206978502 170364445763243294))) (.seq (.seq (.w4 61012465127332878 281239452840299838 72840336950755330 78745276958313842) (.w4 94651576690607554 123643503695438166 72841161498206107 109285311931424286)) (.seq (.w4 284649247712545850 96056851404751958 124208699965512414 253405585403218678) (.seq (.w4 183734833384066306 232576029104214762 122234221867509698 15701199250627482) (.w4 112660361612301226 115053040783396290 121816080802719094 247075426182047682))))) (.seq (.seq (.seq (.w4 98736511509663018 117171692380294530 20345404072593778 231025786411357286) (.w4 101544861773667178 69314868806486638 52709253936646222 65937147592902470)) (.seq (.w4 66077893716020274 122660162359204594 65655655455595530 56235808602137434) (.w4 166570529424738158 300089587300768426 11334463902123554 11470631438061706))) (.seq (.seq (.w4 227087473091870854 15693399307030622 288590442626221142 54254303937233990) (.w4 121812077995168682 318851296382620786 121670571740039854 20345404072598566)) (.seq (.w4 62841034539208082 65514909388180126 52990372577876722 56226488762828618) (.seq (.w4 348965931974068078 86907621786161247 143484757845674174 361911856806691134) (.w4 184158776980476554 122378631410683082 300267221954797290 337087222))))))))
def a17 : List (Nat × Nat) := [(2612,306288029437390628473950499973225267838993),(1275,8417831408083792873295073378566290),(1136,1940336353528863198583367558438084039458177031),(1670,347127064895825283707257693995604296974432),(1286,740496970056740771271328141913419087437888),(269,505121550407033358420753489937),(1641,168383624706781346856568563357589660100361164362596369),(2486,28913021375395585392704135210039787527),(482,808890970594409129398679270679254517933163366388211388574243490086929),(22,10035389090458411081735),(671,6283794040366623183900722809699680813353402438089460334388414207823067989062185107464),(1648,734741650988084543650933979193439585651551156412660599090361015566346),(1754,1138697),(493,168384903855241523426917730834008227509594800032825361),(626,1739086067289561914475929135488168012460929687119245199907133728079880),(2022,2302923479365264373833969231913429409307501259619200478243849518484294918122799521982840681642699835899658247),(483,168383624706781346856568563357589660077838765897424903),(1047,472482615330343167135833280038048133607751051854818504040988559277499659455700997),(2571,10536845558024024424957679010269518849341569473892271558504599749208240908431298169157295139537826590864265602305103616942085)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 253405559633422381 52990157673532674 52709253929830218 53835634893719366) (.w4 56226488762828630 17240658114709358 86907621786167343 94651056999565502)) (.seq (.w4 123642262578078454 114912500863539934 255086816069881030 4715232330452358) (.w4 98736511509663018 117171692379773982 93945372526053746 100418871619814882))) (.seq (.seq (.w4 116182148920313306 61019418627081722 361948565669873214 72832193552650889) (.w4 86908059792248178 279012412216910962 348965541108191214 46796080331395055)) (.seq (.w4 297458776973574250 87190569923318410 109427080204061094 184156195500001922) (.w4 122378631410683082 124204551007837930 253405576669372758 20338609403530498)))) (.seq (.seq (.seq (.w4 28499927766080170 252699359438641650 229754978601212866 166959942280875410) (.w4 121106831391531418 42997954916057094 184017605624793278 184156195500001922)) (.seq (.w4 278456505996741834 98736511509666974 117171692379773982 240169144563468658) (.w4 250021417437829430 38351444630608835 184158785336575062 250027933005712582))) (.seq (.seq (.w4 269449014633505978 30892907374518282 229758449055367170 242705541796140318) (.w4 100419550271708170 88737853380299402 52989272881171270 318420571067189078)) (.seq (.w4 69461279978882758 231026194373739074 124204439368304190 121674707748200790) (.seq (.w4 166570550792494110 66931857739549954 115024763945953490 124208218999299178) (.w4 318425965592225607 353752123272010834 65798317328769066 250866194393140014)))))) (.seq (.seq (.seq (.seq (.w4 98736511509666214 85079387426200614 231066992171755694 132789430261062861) (.w4 138841151051081618 356463523121532534 296604383411372353 265923490694365514)) (.seq (.w4 39769217642332234 118575205942628222 229473481952136822 348962336980408690) (.w4 258467818565183379 136420044499658042 190355895007125634 132796327938040118))) (.seq (.seq (.w4 119275109682586938 98730966705186706 20343832224533890 368246787384345514) (.w4 130256636558514554 70722295206578206 242705279830788370 252560864111434506)) (.seq (.w4 277465961944123866 66931857739553382 166570529303898322 356463523218528942) (.w4 62419625258851317 236235126374860522 41599151886932586 4714708042062342)))) (.seq (.seq (.seq (.w4 20343480048877658 226552260140401578 296191924864360233 4864494995701790) (.w4 265934176568672294 130256164019831790 2892112896262722 348962839575991586)) (.seq (.w4 276485833435555559 136446216885970522 335310487060811454 368240645671561158) (.w4 119278996498225530 112143243347820626 356278122150167621 350367246438171486))) (.seq (.seq (.w4 190350874071991402 323911111423105318 356426187090369618 242709231336626962) (.w4 88738467572554762 73115042955593690 65524538660685274 277464579129018186)) (.seq (.w4 139123244345790178 231027847998937774 252697873559391530 366412647349949054) (.seq (.w4 115024763963377518 255235220057168618 345869737389137594 100699680923519606) (.w4 53130031843837426 253260123330649050 66923272129813542 132929107056303191))))))) (.seq (.seq (.seq (.seq (.seq (.w4 5005821242182946 37507676665872386 247916075974466470 273069969664708122) (.w4 264806636027582786 33707743010037170 42855894496641042 96902044998894782)) (.seq (.w4 247634596757835158 240879820086647682 247916075974463098 228632325511905858) (.w4 118297543863674558 140387545215600966 118575210271152646 237642810591091554))) (.seq (.seq (.w4 140104790401948266 70511670172002 127015654136283258 65655655431472694) (.w4 190355920871555650 237779965988507534 247916685920246378 229057789460814178)) (.seq (.w4 367679284698356134 118578483067555202 234301897393507786 345582051674757637) (.w4 53833130920443918 250868303222479310 190070679042729854 229339307386018706)))) (.seq (.seq (.seq (.w4 154325659138726258 300268136662634658 340662981647902398 108159343300642490) (.w4 159949781304019222 347695716733880946 157001505271260866 101552643384122258)) (.seq (.w4 307866324645905890 254390769174518942 340658760931649747 108167413698728302) (.w4 340700885740488170 355151766996058765 84662118456037646 247209004034099566))) (.seq (.seq (.w4 16115037315996534 44122347208508382 493292060999682 248760509535552558) (.w4 248336102160932902 22836005245359390 78883574966714970 304208880949994362)) (.seq (.w4 120823561385739322 44130937223975114 151785727013883190 20345696280714622) (.seq (.w4 118575773052773842 349392052854001098 229198492587465586 87897835240496026) (.w4 37506551395057806 37788034957902802 37225067830772070 37647293208920726)))))) (.seq (.seq (.seq (.seq (.w4 229342391055882758 99856987026824094 53272212484459926 300274652331969138) (.w4 254253454816382210 190214294126271550 44589249026136442 356849400357261677)) (.seq (.w4 108159802826886462 347694836217088814 254250036209723074 190214294126271506) (.w4 117174621591771514 44589781602079358 121107200798951673 148979988152914186))) (.seq (.seq (.w4 156574211971554070 258605669861097834 74996712152974 81841922628452362) (.w4 37507676734425146 94090164579534314 263119345311484850 246932760323760470)) (.seq (.w4 229901625979244846 284259311898137886 122935813228144221 122238375210584874) (.seq (.w4 311213638668983354 120263227096113038 156292053968431422 122937067558995434) (.w4 254390876679906970 154745629653408826 117174621591766258 44589781602079358))))) (.seq (.seq (.seq (.w4 238346699989650197 53130027593047098 99749324861803126 33706673775516109) (.w4 15832969850322990 229201825545913514 32721571500465034 248341174508126282)) (.seq (.w4 12290172722813306 12596664505273670 155726664413676282 262691188639203330) (.w4 84938761525469078 87054058757758694 330383803299205446 20196441752408274))) (.seq (.seq (.w4 366414481522232666 349380920282387070 154889184706232394 330427087871348902) (.w4 153338117164312161 151471379367920038 78753587719768118 13021917929603878)) (.seq (.w4 42010713669566846 11192974959520182 124204452270768250 17240486206047138) (.seq (.w4 229191079492386818 28781420042721654 87893218214739986 190073633852556778) (.w4 29914286158588078 229477051282301934 26846910 0))))))))
def a18 : List (Nat × Nat) := [(2513,5687253575765398404465521291603975859338469406),(2382,1712132703746489373979172136407449722496267927498964572134127092973580),(1942,560851141934133193916158164518266785562652),(1609,2274831197786367167451532546539171291672461319),(1813,42374051265903863863810509058138521630),(1664,37388675423862004899770865534128865297),(1183,510092958486656413659520565278),(2612,42539859949556621265665128083235643399),(1831,42539859949556621265665141828339105871),(316,168383807729013525249749360479987341967754005334704145),(708,7849926418991260806753047725359200),(2520,1262897563081854473611364886238613007294057992647465992209),(2347,284482035227304926755212040748451973332850663915620114310557077527119811829193626923137025746457921290257),(618,40924900687778754939155359159668671881768503328779),(204,474338906736348977788126127526652720052792758014326013865924618340032082172157969)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122511990085722361 252553661482344258 151514457091150086 234401956924032170) (.w4 321655548998648626 330384894166108586 73260861551611178 100699384569203138)) (.seq (.w4 88595870319445982 309412972368563282 3455642870556870 353613185167730378) (.w4 2605273524537974 149963372613796690 190073633895944498 166566393070295418))) (.seq (.seq (.w4 348965751691354454 353614207369939538 100700531311841586 190073633852556778) (.w4 117173122478971258 44554597229990526 253119416024999747 300264791092564270)) (.seq (.w4 366417200061287682 33710358856631539 4718457513912002 248616391947787710) (.w4 114211337875465918 122240922108627966 229340574513437510 238486677139430302)))) (.seq (.seq (.seq (.w4 71285205690850326 298021903231944702 100700973688365314 101826568614381042) (.w4 122944742695701322 68329770971506146 88455192963909562 20066385847980250)) (.seq (.w4 157001127310459454 254672252959653970 368247216895758374 229479469331191070) (.w4 117174621591768362 151266452615141938 234402017149394229 348959631056378318))) (.seq (.seq (.w4 122372081764700379 152639485107048802 258325285584046894 69596773289757514) (.w4 122936895710373470 371487894271103190 120260800146116954 10353291688608678)) (.seq (.w4 229899319350722694 248331403606825346 254390777881631630 156011940632796218) (.seq (.w4 235955236263760174 117174621591768362 20337574241013963 84657110479606126) (.w4 4715021549375758 276207197177315330 150241707814627554 307870258837130538)))))) (.seq (.seq (.seq (.seq (.w4 4121376854052262 346284678285296194 333484632065380378 34128855963337774) (.w4 248190665971800526 297311678771305354 122240256294456742 254393866053952650)) (.seq (.w4 117167577802545782 108159833063758194 101965931713203426 53553489849812474) (.w4 229478275350332910 99300620061484734 256777649990601102 155170505002130558))) (.seq (.seq (.w4 20341173529682562 317574277906369882 70512936165950 323625942547766698) (.w4 248198139187626914 149967001694968714 286898174077510234 70864866651999058)) (.seq (.w4 53834324878625794 52567090480350682 229337537861977574 300267050129758578) (.w4 67066028252800714 4121376854052162 105346779614086054 10067414158085318)))) (.seq (.seq (.seq (.w4 323625856624951590 122374998022103306 246510784294621538 100701214213743478) (.w4 53130040433772026 350795845618698982 248057397632368738 254249997449504638)) (.seq (.w4 154745449174601762 119417805562253690 300267221825160434 234262632570365642) (.w4 155973682225686702 47609217711675746 321515266741962070 375702511282357290))) (.seq (.seq (.w4 122937930642954758 324762300950187418 53272238252428078 59322674611160546) (.w4 4722873063509458 354732479633227778 236235126372371754 254671836239305318)) (.seq (.w4 368244399372966974 32729040448458290 29906795945990514 129136560729298210) (.seq (.w4 370322851290353234 298583676253048234 101684461075631106 234399246895490654) (.w4 15560175003566082 88456206845283910 20059041432414486 117171292824470082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156011438104449662 248198130713569506 29906795945990514 129136560729298210) (.w4 288132158090841682 299989015245947658 300270928489810830 129802208813193590)) (.seq (.w4 123078131514803182 101684461082583318 5566189683287646 68335934071705154) (.w4 129419414241609658 120260804541746742 41025104867697474 70512635216766))) (.seq (.seq (.w4 67065212217269674 29914050043381622 229197998613135434 248057397632369570) (.w4 238487394458872034 129130582206127174 236235079132057138 166566393174099186)) (.seq (.w4 234268731425236682 114210964280551102 123922869707934942 315885556969046998) (.w4 119982409013987002 269301748898922582 327571385475737450 118153822457631034)))) (.seq (.seq (.seq (.w4 368524843572730742 9078162886557698 118571486671078366 37506551418264934) (.w4 252698736843233798 229478279643208606 279620854477032834 121248303617215685)) (.seq (.w4 69742664907426250 113506526241426770 53270747875968766 241161093055580778) (.w4 100560472657567794 83531459887433186 118289951445559146 5004712819891578))) (.seq (.seq (.w4 37225076407468586 368528266640294954 253266273723813162 117168535485090542) (.w4 248761046401749274 145175441768781086 243556657408613390 100560232161024774)) (.seq (.w4 117173122613315042 107736190262094075 100001413849221942 369091392663133490) (.seq (.w4 300268166693850042 98453606428515358 83820106182266114 35012184735027530) (.w4 69743996131545349 151506455551216978 34982412267752738 245523981103727446)))))) (.seq (.seq (.seq (.seq (.w4 73257352671993906 276058200513776426 253266273718574382 229194575486589986) (.w4 122941199199706010 154742064633807786 293763173748513806 63124425036859430)) (.seq (.w4 55240063385272854 34133464458922310 96202098653734034 289996924231681726) (.w4 279578772372915358 253407011437744158 149967031837987098 190214302802317538))) (.seq (.seq (.w4 252701309459175802 115589195663091402 112528368748135898 153344757193710322) (.w4 124212079994408338 229335312974942434 155167803442009374 115060282019848147)) (.seq (.w4 52707823731804978 107738247550798854 232435390391590674 369091392687381810) (.w4 92678859721870758 124209365758447930 253405576690737494 117168535485090542)))) (.seq (.seq (.seq (.w4 229338731970498842 154747871568010138 348969264868694530 52989895905812235) (.w4 326584638336080466 240176617989152446 151506734548850290 120260804441084218)) (.seq (.w4 152074589536198410 349388526599343362 326413953235622402 98453584804645818) (.w4 87190234955030207 151512446834773366 124208420840085966 229338731768910106))) (.seq (.seq (.w4 123920528062391998 74068894354630 15833893299627906 155593834220683338) (.w4 100003595476999250 96201205122794586 98449663548401490 229477115615193314)) (.seq (.w4 289711850066610626 345870085178073430 88595870319446830 155164088130536922) (.seq (.w4 253547117458300606 154752050537499906 348969264868694530 39762100967352147) (.w4 94650713605869894 276763318219512538 96091331324484622 0))))))))
def a19 : List (Nat × Nat) := [(1969,22107453710049593453589964686828178790499162882055),(2424,2854824818790169845797276325759185986916270157),(1078,5731569219833835930255414235588475500552798238),(1108,927853684028153886),(2482,37388716062961241448373838252360318993),(2622,12806765044004344020016926512739101985638244539747197391093856),(1986,20554641687839519900234626810388689476417803763729),(1967,116973018929231523175063756),(2516,168383624706781347022722000928261128253781941019705361),(682,8317768262690592389967095500268818211665946681690236156543982615599668280401213128734)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 96090141574367913 242008670478474857 110975085244123914 357089580033967578) (.w4 111961424700605890 314903018705462890 142358901024164946 4716013681312062)) (.seq (.w4 124204452240752642 98453606429040982 122237511720446178 345870085178989318) (.w4 88595870319446830 155164088130536922 154740956602638014 308398459493227534))) (.seq (.seq (.w4 265923825697489034 276763202279903182 229195576353951018 252698882661221290) (.w4 27941069989455550 115056231877513466 121253792508873922 356004099273068870)) (.seq (.w4 41589123972137822 226526864012155378 98449586219460434 229477115615193314) (.w4 118573063000362210 53272212713709610 155164088361223654 253547117458300606)))) (.seq (.seq (.seq (.w4 154752050537499906 348969264868694530 250873023486034498 117168600004108042) (.w4 234268211859099930 318282581483563182 151507443436552618 302236013297733894)) (.seq (.w4 30048525652139310 232436043112713618 34692905684763118 122934198226060222) (.w4 285634908091777162 253260823574285770 229194575438617634 2889695141894518))) (.seq (.seq (.w4 154747871568010138 108272684514614286 271843643639794698 300273063203244942) (.w4 92683373700914206 327006253649012659 310122269209332754 240176617989153858)) (.seq (.w4 20059698584168370 105633855321211454 246934813353511498 98453606472813866) (.seq (.w4 117171670813708514 31315171391867467 41589124220519610 52426176962567850) (.w4 493545676932314 5136920472649750 323625998359003290 20337574448144958)))))) (.seq (.seq (.seq (.seq (.w4 92683292119077178 67204197376786514 229202237828959554 154745444843460986) (.w4 124204452125151514 252697873559398574 154786702515575846 243838193587390469)) (.seq (.w4 96196622579997450 345866812456770570 296607901098780402 156289124718945158) (.w4 62983099154106838 52714639737292834 117172744754365930 323629520277145046))) (.seq (.seq (.w4 250869278271803562 228635615650064246 154747858735668146 234266713021418794) (.w4 348969264869481486 128852147883778391 234268211859104086 116886059806923267)) (.seq (.w4 293229729168664267 104922367380130382 95359378694016130 121115979769514502) (.seq (.w4 300124598793602642 62841863468681886 100417815045801562 55382038017936170) (.w4 238627680875252414 92825614284426622 122380263573195103 115486205358967934))))) (.seq (.seq (.seq (.w4 75227492611464698 100981937526081018 292251021788384050 103937394765013598) (.w4 238768431227542262 190212206714365642 330247785825246098 93916107744680498)) (.seq (.w4 100705032659864750 260582956604922922 37506551416561870 366560793766075318) (.w4 302803992830741802 376269249460378162 3455080228788534 190213731610989274))) (.seq (.seq (.w4 56970767811287954 315464697291152069 260577085428802962 302803988366560678) (.w4 238203690482473522 180504494067058259 108308920026336166 100838425488851446)) (.seq (.w4 100001817588466634 95922045436107214 84373861807230354 190213645653711234) (.seq (.w4 179940448973425230 238768431270007794 349388015636777718 241121078156401266) (.w4 338412917968931438 116189316401175166 52989307285342830 98737675423779638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 311665436832408746 294219598605261962 83253927440877190 62426703548058242) (.w4 102677156830848354 67485741007440678 227363020956436214 60171081257527370)) (.seq (.w4 147852310077179430 238624030069429374 235955639941798530 366412647462676170) (.w4 114913802175284819 322507790973340470 98731138476353906 270121818089785714))) (.seq (.seq (.w4 315886901192231718 33710135301967062 309559199015181446 3453873324497282) (.w4 170789454213356434 240453729381848190 238768431227536978 349388015636777718)) (.seq (.w4 234260124279577202 116145350978250926 256778427386889722 238201989624044230) (.w4 362860942596577918 320251219432375770 98734630336013062 121811346972449330)))) (.seq (.seq (.seq (.w4 5138526794222374 34132347767426262 309559199015181446 3453873439709570) (.w4 184582428151847826 240453729123510642 84374720629777358 238768431227538730)) (.seq (.w4 289574583085763318 234264818924985194 107279726730487982 53558038271036338) (.w4 338410650270768170 93945372518455934 238201031844496866 90286025884993107))) (.seq (.seq (.w4 292243011710158418 92821448171914794 121532003240444474 238208861517455774) (.w4 58625677871123802 362331316206372662 87611983550154586 115619396523461074)) (.seq (.w4 309559942044650690 184582428152108318 240452925932120434 120269102378460110) (.seq (.w4 238201989675419998 98734497276697214 84414509435791534 4293822721753237) (.w4 190207907577143134 3457734319211682 180501332835244946 116463834447549426)))))) (.seq (.seq (.seq (.seq (.w4 282573227875962114 176555181307142893 4296193588658310 190210445902816206) (.w4 3458838390178726 169805262245403538 282538043675446570 52997041393736306)) (.seq (.w4 238207160782752890 64924545862670978 66226147347072634 52990363806009082) (.w4 256919791941389546 124205337032989826 307344731040324210 112380501595982485))) (.seq (.seq (.w4 238768418500453074 293904632580217522 286190951748011094 293976078443285790) (.w4 4714802823364729 177264508296822786 238201817880011294 242850071946923390)) (.seq (.w4 95353065112145346 122234045591521950 88455532273798438 256924121267506410) (.seq (.w4 302803906793251538 33680823280668106 4299586537719210 248337103062768002) (.w4 118580712159255434 118434326860077682 116322233574295346 313641333501791426))))) (.seq (.seq (.seq (.w4 124210074315459078 163159312835741382 20337196360999618 121815604344589658) (.w4 58198003302467382 88456185141987162 114915687666091482 61019272775801990)) (.seq (.w4 322507292601944742 84380746456435058 98734497276169674 84414509435791534) (.w4 174725980509773381 294354933096056926 85362361352390590 119139672222008074))) (.seq (.seq (.w4 239614445464523786 246927632137652922 294391337308459082 85366179731410129) (.w4 294216231508974722 113508325833254054 73256360306215938 313918719673173482)) (.seq (.w4 7529896077629958 37225385661236030 211121265247166 4855600119218178) (.seq (.w4 124204451987783814 248057358838340222 146729536819633038 190213731555287078) (.w4 831 0 0 0))))))))
def a20 : List (Nat × Nat) := [(2537,87528748520796608447856505555958877683023976308015532511136718762635478409233),(2540,7068200525425706536111646046510745301178926608283470347698871890734284808),(1664,4564047292951904692319679750062097),(2482,77682892763137391184117824),(2647,402602781737536727296282109880235120972334234801889376),(2099,2887179729544993078292910276753859733451661751643405098515420389509506102424259015369806603223069),(2404,359202029260314441815820227316797599753915950716469344),(2652,42540468476321348202388306391421149318),(1050,348491517778299466135444661612540748513414),(2291,191585237989277527938128063493904779698047812641751070),(404,105325098439733418254548489030476893289017292491726321005735313504),(2076,104912215673360787729986897728493876389520757639943077950822686737),(2007,2865992883414160483977792725675472866008104977),(2228,12806771167999100539325088652492496294323045916197418630692894),(2088,5731610043415680175831679206071157638606315567),(599,168383807394486013385850526954872706000496145549475857),(207,78813595575063515762754385589018507274228758322216835068442747828911023569439462578393786897599358210783073167089670)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 349386297599132477 330247785825503822 29248862859237938 33715092044192205) (.w4 176564505672876034 146722540427610490 348965614142167666 52708678639591115)) (.seq (.w4 69744185133836766 27377077339362098 313923839316135282 104927066937694850) (.w4 43840472819337487 287036317422390642 294920795053033406 249609444314390926))) (.seq (.seq (.w4 307448196584377766 34692926903222894 10625682518769674 118573822882545970) (.w4 248198096347929218 227229511981541106 190213731555285310 104922630425222034)) (.seq (.w4 238203273596965882 119134538445596350 10625957666955758 81564467672055818) (.w4 122374194788114122 238202676814482718 190213727049554826 93909579437382546)))) (.seq (.seq (.seq (.w4 238205558739373230 90426616470542974 52989272916172942 305621529903041318) (.w4 166284544441649422 120260800146117158 235955639963026238 179935711718609906)) (.seq (.w4 104931210397981298 5146017231868534 232435373016678414 29210366899200606) (.w4 238624030341796858 246931124114102914 289571860121197450 179658982532520322))) (.seq (.seq (.w4 290658990430296690 10485915909822942 4855445495939982 41728805234212998) (.w4 29203649785168806 350793994587937158 142923397159518306 66781967754793970)) (.seq (.w4 246926498263533422 238209381099184166 65803152144701954 251289656693688018) (.seq (.w4 315473407648930502 238629355824941862 100530129551690486 311811870561207778) (.w4 179935711648877222 302799719338415090 64642070156486346 94090679679256398)))))) (.seq (.seq (.seq (.seq (.w4 29245495547465834 85078644523346289 334472804324444838 100560472395684838) (.w4 260999289271290346 29212256742875806 124209210886529934 349390055556192898)) (.seq (.w4 53834478627166834 53699179465090602 294215372389028710 14144540922944474) (.w4 229901857853350490 352979753179654 4574112257605634 122797128791818266))) (.seq (.seq (.w4 107878572721775562 122937368009835994 118579393718459126 179937756079659646) (.w4 163509046496271246 292382370428955041 27519567288147086 256781055954724266)) (.seq (.w4 93248737502102610 302800415134392470 92816479028190090 122235385803253490) (.w4 52991201354517158 238203681857543418 5815573948603010 6272402457952426)))) (.seq (.seq (.seq (.w4 33847368097136846 227227686700254142 332640722568943922 52990733213306254) (.w4 122233435947212026 3450901322338854 142923397159263122 169804656803386362)) (.seq (.w4 119417801188640610 238768418552356474 349251259393055234 274554304890997086) (.w4 37367137009867269 19352012386926614 342910590656522446 53272934007375662))) (.seq (.seq (.w4 294213340995855110 100421998528505690 242846287860147302 98734630444277898) (.w4 84382782512375982 20341444117597482 41729668175436686 238203381175096306)) (.seq (.w4 360086464301341186 122231782325692382 64817011575662559 339253104051424630) (.seq (.w4 339288382727196106 121247951408796569 308013422926571514 339680281403531866) (.w4 65656763573144798 122240024379721186 3449071378432566 169805262245403538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234264836001304010 84382782571612918 19957916422966570 256917910745844929) (.w4 250873530197154946 314483017245887946 86908059904444438 143625495334029502)) (.seq (.w4 17244845600342334 20344802667200646 118576537442390958 123644813661249950) (.w4 95351493336966846 122937625903041738 87612151062662374 52707832303131898))) (.seq (.seq (.w4 65656037686576610 264658820503116426 339255384581149978 29206759102162906) (.w4 19917930241794958 234264836001304010 349249318317132534 19957916418509150)) (.seq (.w4 123363570619843773 31880771325303311 234402038802881874 36522514287761934) (.w4 5418395449885582 32863477276016774 20344137178349666 169804656803385418)))) (.seq (.seq (.seq (.w4 19917998944356194 124204452062109306 366413064070830706 333022658052432286) (.w4 89723239163831586 85077854309648850 84379329204784386 234264818715266346)) (.seq (.w4 45073756893678326 23996538504807774 182190015173166390 85499169081988158) (.w4 124345125156097398 315473180030343686 60454811022200230 96767488014226334))) (.seq (.seq (.w4 227653592757633346 286762397408368962 4715055939650834 284928596420657730) (.w4 160098438834759906 98734630423433954 228917137869973678 249183323308628866)) (.seq (.w4 234264818851584942 100699595026540230 57070672927852366 190073633852032474) (.seq (.w4 348961177439639918 85077854277901015 89308143576354050 53270756491463906) (.w4 124208489302263262 366413064070830706 84379114505313122 116329741222451927)))))) (.seq (.seq (.seq (.seq (.w4 64953050516490742 117166555425876162 241723897113939790 84379114558788890) (.w4 366413841352166134 98769681648786034 154358550015840537 150940958420443633)) (.seq (.w4 322363883594517850 105344602265028178 293236880056716170 52709288308837606) (.w4 100417815046587898 338406359598435126 149959369625248938 246931124063248798))) (.seq (.seq (.w4 248337103065389374 238202934329282866 120268849037216567 291407172432236874) (.w4 53551153438468494 256776589127778318 366557881653075070 240453729123508830)) (.seq (.w4 117171245690063670 227087138205016478 248337103065258302 238202934329282866) (.seq (.w4 49610494094059198 153333882396418490 227364004529639674 282926807867529606) (.w4 328552721115185422 119136132886103006 119979853482622986 248195137352571398))))) (.seq (.seq (.seq (.w4 229901621664615710 238202822804968734 51017864701250926 120965153553590654) (.w4 303785388456093042 56375567131543610 56650139853455930 53273763019818522)) (.seq (.w4 104927118563543966 242850368269127082 245526626884455026 98174442182877678) (.w4 92819455447993754 238624201925529914 248059063988063490 246931124159053922))) (.seq (.seq (.w4 229901698974292278 238202925884183838 314623333819328190 122516495589378406) (.w4 32020851679634182 260575461886984738 376265405411557510 20347336992817274)) (.seq (.w4 229904773989729442 246929728179214722 149959369513310770 154881711393022366) (.seq (.w4 338237456916227834 53559885114182478 155729387523212778 73964475853113974) (.w4 96620033210256730 322362492167461574 94873078 0))))))))
def a21 : List (Nat × Nat) := [(1970,12806544330221244192183182644230055017675132113250561747582981),(2171,2854824818790879792042799285514794879660638320),(207,191585237989273444549887273989587089769620788133085214),(2148,2854842513473736576810721328812213227739676702),(2551,748228621733600410635918931951694291986336828631874375091183052636174),(2410,348491517372643842794881501092758445703302),(1667,13577312605488041033776),(701,37388715988681212203111713428631437329),(1096,7600959383857529356318),(717,104912215673360787729998031767207181932279843059390492830681391134),(2158,1563295127082362770150819509728070793979695262140544909317),(2348,12806666940341836392749602823781203898366392908936844507594769),(723,18640272534903441979339571602711048975854382421248994270562020496280372758428836592149289607365552497853349617694)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 315466127522597657 100419331220645266 242845708088575450 238768431357829258) (.w4 155165913724685570 114211539575609970 95922113907334394 154885181717678926)) (.seq (.w4 101866026573826638 152913873212614185 14285278411296106 350930063365439490) (.w4 102391129242933766 226946138706742690 190076412947139562 78328072578079718))) (.seq (.seq (.w4 294213538421083130 103937849982518778 293088699501710758 256215593597082958) (.w4 238625146794347342 302801282593266306 101866026573568910 100421998588666025)) (.seq (.w4 242846287860147302 238201817797304458 359096380125583998 154885396356598118) (.w4 51018367406280870 229754080953041030 348962221098342710 190076022120815951)))) (.seq (.seq (.seq (.w4 315466810573392614 330525098841932354 248059063988063490 351074391317093262) (.w4 15696908552608370 101862457390334482 119143876972843217 239183672990049650)) (.seq (.w4 340242952058768058 116039779378204778 54961062304615578 122935478368798186) (.w4 37225385661241862 4855445495939618 124204452274700422 351069770160213250))) (.seq (.seq (.w4 227225251372541682 154889184581982598 235956477454916210 114210702014652830) (.w4 70026085504060414 104921492019940274 10627082698000327 20762514015591682)) (.seq (.w4 155595083779605174 52716658646520046 70025849372355042 84656217170710790) (.seq (.w4 121534107829078382 67206495160306946 92823307857498142 155167704541759018) (.w4 45951113224231538 234401982967514154 248194312433772722 45993552967047558)))))) (.seq (.seq (.seq (.seq (.w4 337279901316876297 116047849843788474 53270748082408602 260584408605469154) (.w4 55524141134185754 20196441752408274 238624201867595098 117174672964917890)) (.seq (.w4 145181424507096386 190211292107704178 155165913586932626 302803907016727154) (.w4 35255580776105539 104642946269512250 245525875071978406 351076946871917682))) (.seq (.seq (.w4 119423329031359746 235956486020861982 154889184581982594 348965871753693774) (.w4 151507108463937091 298156039148997606 256776589034324114 309559199002205310)) (.seq (.w4 92818093928680850 238768431222296890 302800282083724670 145181424555727754) (.w4 235950975823185778 248337103065258858 56411198051651890 31887407130152129)))) (.seq (.seq (.seq (.w4 32021014966766414 260575461886984738 122234260294935722 352908918162139590) (.w4 123357411457172034 190213727260444226 124204452203273066 351069770211069186)) (.seq (.w4 67065843786779970 149960520685397170 323451654145776242 234405302935421350) (.w4 70375221297646 914933265137802 120262440945520850 52709481761809354))) (.seq (.seq (.w4 293089571250703282 117171241283296594 348961435129811110 256778178483101835) (.w4 238207156511644798 7107425703469419 211327429190366 232428990695015850)) (.seq (.w4 190072903870257538 100279186617605094 260999289303796734 122233504465625758) (.seq (.w4 238765884282708106 248198130876484866 67206495160303714 248333344890103538) (.w4 348965871748845874 122233504410017931 122943802018694026 37226399475898886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70392396317710 20345979492565146 56374308386309282 330525635744698398) (.w4 302804276307492962 124204452127772838 154927439900387066 104923072579575629)) (.seq (.w4 117168750178273334 157029474032225282 336723398283568369 350791834140877574) (.w4 20345618714663234 89300812153557358 4716627914984674 71994438649330))) (.seq (.seq (.w4 368241259681089006 150244924864274338 249039046713351690 247494486333135750) (.w4 118576060764199778 238208913059548618 129102176388582658 154329369897540474)) (.seq (.w4 234264818940840694 101686234889095927 291822405704295586 121534107932234746) (.w4 238203698838707234 328131079831327739 274093618096966258 271667443822172798)))) (.seq (.seq (.seq (.w4 271732618739780730 42298785810292977 190216029363045054 227227780978249066) (.w4 120692504476844226 14285617451828602 72123242709198 320820074855861694)) (.seq (.w4 180503815332761566 119417796968123790 100278877206418330 112663853477469694) (.w4 58203810110574018 100700595729270606 102106673496000978 271701145215634242))) (.seq (.seq (.w4 291822912373196486 90149896979284546 238768431222294078 253546314179087742) (.w4 98730352496942114 137576076913223854 345410473203669618 315711147950670958)) (.seq (.w4 232604771004258770 232575865878545677 15551536593339666 30891928354888082) (.seq (.w4 1664314966212610 2753162180891253 90005332729335074 120542417028944503) (.w4 220895182462452794 220611959585707414 218641681991275962 217515820737828322)))))) (.seq (.seq (.seq (.seq (.w4 215826996645795326 214560402199221786 213012324185871942 211886450047391326) (.w4 210760601679107706 209212515075692198 205412637248657086 206820089439132502)) (.seq (.w4 208227421374322434 208790328414377690 210056935710332602 211464280530556578) (.w4 212590133193807478 214138219796960858 215545560322348606 216671417280566806))) (.seq (.seq (.w4 197531707269387770 31038627192315370 216946849219942474 249880555365800034) (.w4 262412200487753858 206116243072424038 71007966493483938 192891334324455406)) (.seq (.w4 192464474861013874 58200816511421338 24986743196942886 76194867511786) (.seq (.w4 191902074683332686 229760965820486954 226101679414384958 120683227495727150) (.w4 180362970612957762 122093402658245670 337703398021080778 100145359558222362))))) (.seq (.seq (.seq (.w4 63544936781654186 60448707770649894 290279924113542458 102671109561322102) (.w4 92116227382250122 100700595739888170 53270747857880562 53130006074426862)) (.seq (.w4 105767652144253606 289715775673141758 222583100427542458 257345350286776526) (.w4 137577751967765894 209493251280671166 238768431333707210 253546314179087742))) (.seq (.seq (.w4 98453022163672098 348964935647562486 43286516725880587 11892319913968674) (.w4 309977949508010310 119426464212650686 118579719866744954 53272212613831282)) (.seq (.w4 52567060454376934 51018646361051602 123219371209203530 124342818757479626) (.seq (.w4 183316160156600970 166853597804964066 245101820100812514 229053266713972170) (.w4 247916647241030578 228301734 0 0))))))))
def a22 : List (Nat × Nat) := [(2241,862817857674658020368783277280543181081999045992962965176131524894734),(1875,282277532961208326871083761669),(497,347128062019653645163703842755098849665068),(2138,3040662738315901618055077115066349016911918523211379163248),(701,4564052244712061833840779346558993),(2073,347128227909464463177377195016340857045134),(1930,42373909281612928034756891130595631243),(1652,10465970966464366188868252289040388),(813,47136193270570915739837360080049915878231328784388),(11,252617578347875807179483492373926760946867821743376578194717966097587356922991938477532217348),(1181,5129491298475928746431970212359229244308594701),(1474,306286035230283866765113574749393572315153),(1741,115350461151526036545276699993258557163001347822930255407313850652041941336081)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 53272680775228213 246650185959933414 348677958500129591 123642786375078350) (.w4 43277574428232954 366272816276645246 492591946731570 119136128640419618)) (.seq (.w4 159245509635277758 338552190912898158 228494281027816570 285771200368282278) (.w4 94231228409257966 95774671989967698 53411502526105074 124208489302263286))) (.seq (.seq (.w4 253546314288142974 246645452758391842 348966211143670694 325775054263851947) (.w4 119426464199020050 274790068424354278 116464487253475906 121530439820578042)) (.seq (.w4 249042547147873202 368247204043889582 269973255295012466 75227492809120418) (.w4 100842458463142458 118574286980981802 241015953224174974 48597863246793658)))) (.seq (.seq (.seq (.w4 46936783743681758 40466187707023586 96620510122547718 310963232254528918) (.w4 100845834515974938 88455145760950106 108019340275811810 11191832338828266)) (.seq (.w4 4292628809846106 4715957888821734 126744813498597378 118571959095074302) (.w4 253405576690604674 228776400242805314 237924324240071018 190354808356412006))) (.seq (.seq (.w4 229054233338518406 249179938741882106 98734497247601026 4683738396960942) (.w4 350789128180137986 118574978281049618 247914894913117106 66540637800442082)) (.seq (.w4 41587929991158277 228921042059460742 123364017309948802 51017482631217730) (.seq (.w4 126744813746193258 138143502178264106 130117617270720354 247916685963631530) (.w4 118577667081968562 98734497167517870 53131801428793099 124208622630411590)))))) (.seq (.seq (.seq (.seq (.w4 101514518868859942 100001409421085870 238768495625709650 177793979866225698) (.w4 66222209089349382 291827228834335186 249177439056501434 98448692972424650)) (.seq (.w4 249212949841382658 322362964539280221 48593864633158646 272961606567401942) (.w4 29098362674159678 17952359855097233 39908872943376902 130256597777056162))) (.seq (.seq (.w4 19211287913235206 15561367790519330 320997676169503650 139439920801449229) (.w4 110129736848181677 49469233642016634 234405453227171406 19211803303027618)) (.seq (.w4 130256254204182530 139542050895629710 87155665748957810 109425800311408662) (.seq (.w4 325596520876542594 241013092705968822 8099485063548346 229904623635342370) (.w4 20340542270282038 139545383700467570 239609188255337598 122938068105366202))))) (.seq (.seq (.seq (.w4 99863261811379398 325885078458141466 107878100277726438 101544771559033702) (.w4 52989272880907770 65515313083129402 241017039825340234 249182983996775102)) (.seq (.w4 121534107828686282 92401894429756802 117166972067060226 207519469178128754) (.w4 53131801428791011 124208622630412642 73967885175856166 125576914270359042))) (.seq (.seq (.w4 86915735020964054 4436900951556414 377391464444395642 190355053177539882) (.w4 241021738672397190 338800655980239486 110024823932652598 34526206247112429)) (.seq (.w4 124735543155169610 86909395536906454 296607926777613830 338691708545728638) (.seq (.w4 34833647453539382 234399431464910990 239609188255342526 114915670492384662) (.w4 344035841951868014 92256969415924482 87612151060826610 53552257238763994))))))) (.seq (.seq (.seq (.seq (.seq (.w4 66084559446410714 288021273582438226 240879566628914998 249325637040675430) (.w4 247635172282014630 229057789460814186 117166555425869538 238201989460465418)) (.seq (.w4 253260823517010558 234260369249475622 348969784416340718 100841719984723723) (.w4 121529774305379878 270292150051113474 142359669868659006 153333577328692418))) (.seq (.seq (.w4 112524245574814338 120262440919305054 107315622968626034 102812031738907518) (.w4 237073916239349210 331791500070686118 335734031098388582 96619212999432858)) (.seq (.w4 238764939396582166 98448692986584094 105631020614749774 161501003179298846) (.w4 238202942941891966 112386115299478207 92260847692489838 53553713225599646)))) (.seq (.seq (.seq (.w4 96760092092335586 238768431256374202 98448692986584094 90149630668508750) (.w4 96795783289836014 280427526536502801 248612775361191878 27236309798945594)) (.seq (.w4 73686543375771326 275784443684262126 142358857981822402 290985857528041682) (.w4 20337003022583162 227084367865119494 286189929747219835 227086953336340482))) (.seq (.seq (.w4 121247938373297478 20340172832050634 348963032780833542 234398534068637047) (.w4 36522514513599846 29069878636773378 348959433563247902 86907621786164755)) (.seq (.w4 152915904762939582 290976262899433790 27233324762989034 49370604105568586) (.seq (.w4 79102567717313 270856226483668346 112524301332319606 73257021733408194) (.w4 237073916239350206 331792380550122098 155734073416032358 96619212999432858)))))) (.seq (.seq (.seq (.seq (.w4 99997032890961302 121674840915912242 98448692986584094 118153865385676966) (.w4 117167667910478338 348965871752645310 328136684948196031 243272108147149946)) (.seq (.w4 101544964828105278 100560012823299570 238625340065385150 253405576690604674) (.w4 155448488022706754 161538721635437826 14711734032999249 114915494427033602))) (.seq (.seq (.w4 102389956943876306 73960180912558274 107744385054608730 108019559314689002) (.w4 237073916239350634 291829307577797926 124203760717077190 121671267609811582)) (.seq (.w4 98448692986584094 117168702967189730 90005375555538242 239788765162048394) (.seq (.w4 94230961901347957 121534103536476262 120263457944345630 71986138385406) (.w4 122233938436760710 121530427043161206 149958798258277762 119419334574542414))))) (.seq (.seq (.seq (.w4 103937381896489914 239792145378644282 108159016901617273 53270748083070570) (.w4 53130006113750138 103941951860842538 238624201925528062 253546314178960002)) (.seq (.w4 128848175004982306 105625531671712066 5249789213610298 266627311292187678) (.w4 112664983103537230 95350264803167142 236375842410799090 320821174352022822))) (.seq (.seq (.w4 95774654787816450 101685929910273498 122233272537389930 239754676128258818) (.w4 238624030160915386 92401894307076738 155448488072645358 145172770196622594)) (.seq (.w4 286159234695497586 304494435909173250 153341759253059894 103515568864300158) (.seq (.w4 94086625401308650 239610326530859110 124204568037624486 253260823407827582) (.w4 128849746968644162 3479 0 0))))))))
def a23 : List (Nat × Nat) := [(2314,347125402955061027856652253984847462760462),(2248,2312474491329799328862701055229963),(1710,348486532767659649662773908058788578025568),(1770,2843651301340816057963817335503526528270532638),(988,371195842458227674362425125132880967975954331521122376),(206,85740317204869080251464238620366831620),(2280,747746915745156762060965658628),(990,511825889973806694326145231224762006175816),(2136,5172571584517886717170325969256478),(905,371192738952733625316027390619590413023515440469868572),(781,49328535102432444471513616960193705641699572195432),(1616,856720398144081090453960761355),(1474,4563973012922659430194856021180433),(1924,6957695033299179604468890410109457591745735387480002556136468689583316996),(1147,190834208445103837331867487171025827881706773580857361),(1102,1563313835582290677619998183340060172442429043365432770577),(869,2127889847509280102155238056713171145470773890283502405931525792310975079702254893862211809329169)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 238202629444930965 348961830128782758 211636909280663 4576551798903046) (.w4 123082378895101126 116049155281850578 118437809898195498 118578693637606002)) (.seq (.w4 253260819221908938 90008893180153422 103629073153330110 287740941091408698) (.w4 91981962576599634 92397870115915234 273779639866822054 2755481672942350))) (.seq (.seq (.w4 104500765668217162 286189684734108806 122382342286806138 149958798258277758) (.w4 145174294943567438 105767974171908722 361494251597178558 53130027552016954)) (.seq (.w4 90004851585129434 98448692986711338 122413699849195746 247206285215858889) (.w4 7257290283098038 293931075506339974 112663776217731402 118437827117256130)))) (.seq (.seq (.seq (.w4 246927653517463502 151505124086025511 39941531663140394 79305778704355565) (.w4 71567184224390506 287739463651888042 70589951050862 114635363777323170)) (.seq (.w4 123922796722461418 154040894117321346 122234273397280718 114673404267661838) (.w4 19644095947538965 232857267654164494 247212946932695242 348966138074310882))) (.seq (.seq (.w4 290701917262872779 7114173303298434 7283386222838778 248894791504307313) (.w4 26959812527723806 155735288808276046 233695078338594098 38500437132122602)) (.seq (.w4 7247982826554186 236514028815977898 114639542746416846 122093385668824494) (.seq (.w4 92115896915397410 54961062341052970 101402986054224322 90567500886903626) (.w4 274094979729657234 145175454458908054 119417809778839502 128849914489803246)))))) (.seq (.seq (.seq (.seq (.w4 238202839897018534 121671267609811582 98453022163672098 348964935647562486) (.w4 154604703218831587 70511671742026 157847798425133294 116048558509592622)) (.seq (.w4 53277847731637038 250875750695243962 246649438488042534 117171559231331250) (.w4 56789300248159934 121670876849179090 5007697021475878 37508797652340282))) (.seq (.seq (.w4 122937368130030570 190351355209128298 247807482057399174 100005017322726509) (.w4 53272212444351034 326166690779958090 253542203902593978 246645452758391842)) (.seq (.w4 127871246177209602 238631155580479658 114210388654004866 126040924478311210) (.seq (.w4 70511872416362 344184233007587566 368246993707929146 229061440069768482) (.w4 352062427296373682 328105448676858494 4682269276965822 350789128452243458))))) (.seq (.seq (.seq (.w4 336156308008282338 90010344874643502 56649650227193890 118578989768050154) (.w4 229053266713975846 249042551461976930 348965889011296022 4433233035037423)) (.seq (.w4 126041658930824042 67064417650021666 352058755209563458 229057875358718886) (.w4 238764162107642082 366413669661219454 37651030007257603 34131952630441566))) (.seq (.seq (.w4 122232147383092730 229337542254599130 248198139398134130 160233842034154378) (.w4 302802253314200598 81850180844627646 53272431601454418 94084619579760102)) (.seq (.w4 168543753360179770 117033635020737938 188384401904314602 248338889729447102) (.seq (.w4 289569978880822730 115029045759380902 107878826343340822 362894484958938602) (.w4 254534934046779034 186832587155118710 190213718631191650 302800496561170746))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115029045817837938 53274596206513278 347692577102303682 341221255414354614) (.w4 188384127156030718 124208412115145918 160268566788252062 116043507419778245)) (.seq (.w4 41307352677558618 636189893132786 37507694169227274 73964703512597162) (.w4 105349584550169946 186833549238675774 229479490767230050 124212165894018334))) (.seq (.seq (.w4 122943033052832158 120684705101293883 60871422608869626 178815077228026646) (.w4 341922322827248430 76209360830799334 37507152755756034 234403430128748026)) (.seq (.w4 105344881307493470 347698963740042722 184442180234189890 368247216981875614) (.w4 85085052448609566 118160303639827478 178492646519676966 243974172131535202)))) (.seq (.seq (.seq (.w4 341931956440206762 37509038270906378 94090164390135274 347699539268667446) (.w4 117034558231747650 229900414738306238 371338884606007674 180927282244160934)) (.seq (.w4 279973382325475842 279303980371348590 117030989237915082 20055549522124547) (.w4 15692846296899351 233137175102558806 123224216049485878 64950365926661890))) (.seq (.seq (.w4 65797986402239434 53270756614147074 101685934269466310 229197998544853830) (.w4 238487394543675074 184442180234189842 248338846839544734 85085052510087394)) (.seq (.w4 289578564456616982 115165999650515258 111962030039566498 16964603287768434) (.seq (.w4 14997087640027666 227083727926526522 38325375301654846 15693658047064518) (.w4 187958671813710414 347419584815502362 19634063181809718 34130823054033398)))))) (.seq (.seq (.seq (.seq (.w4 87893862221548770 42011765968542158 101685934269466310 349110659482714210) (.w4 117030937711814238 229900414738306238 247353065927940482 234263070627144094)) (.seq (.w4 371343398815344814 229478278568322750 252875710928067474 371343411522774721) (.w4 252842656970778798 76357785433774594 62568007760022830 83531257823431574))) (.seq (.seq (.w4 11334511126711606 299563353887152562 4996539760576970 57070965026917542) (.w4 37226674135564290 234409340292105258 148833624346527406 356851148273952994)) (.seq (.w4 186836018949456810 85082960798360362 20344102857156782 307166953589614667) (.seq (.w4 12038198653421894 41589124264175030 368528326833148038 186830993837860766) (.w4 62982034034986210 99010684975916846 345591556417588626 238350268915853386))))) (.seq (.seq (.seq (.w4 302800496774814738 366417200074656114 116041569433003710 354026777711938482) (.w4 122233530250757606 124208558303550426 190034224336150942 112384487578605946)) (.seq (.w4 102107747238972539 54015735976893402 299989110040241065 73961332179800722) (.w4 123078204291747162 277613593044655234 101967186102258262 108158767785512162))) (.seq (.seq (.w4 53270782216832498 53130040433378798 250875334036357970 229337537929749082) (.w4 3449067153594746 183599623670537106 53978455511208426 302800496615558266)) (.seq (.w4 352663610986269042 318141510057792389 267612478007092874 2885593105235974) (.seq (.w4 323634283689353810 307868210160669658 229197998466606934 348959223217982762) (.w4 347269784863544283 323461694 0 0))))))))
def a24 : List (Nat × Nat) := [(2337,22838661797452410603865170547807714374979440230539),(50,115194057731270944293057489130539190159484690513693366368763781124),(914,4198966401406419581883290124550174),(2317,5542059167538464720886958276489490597879562254),(639,1143933673991661434740546314382),(1664,557125611928832903093973925905),(1285,4543769844176460831353653344927808),(541,6488376310106392710132285032567753950454837647320000065876915963119673348),(1984,3126662099574235749518739978063961964402087143575893033072),(1989,6125718536685883634695734980386830),(1796,67707446875821886594089032),(1693,1262928992492145241577064902177625008127228123381569404945),(798,23295302987449325127232135282691057979600866639944),(383,1053952824596119690),(2505,859440458616550928509376844538487778701871337349322626879923803111441),(1270,421694051667720102284031262476726912247039249464357114766076213932773835690790608092862226436),(2467,6192761071806543757431149604510267516646123348226310710670463607126994854966284369929)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4720064155033837 350799148334777114 3449071616728614 162063751345413010) (.w4 234261339842614462 52708008421556802 64811479607215574 250866194393139022)) (.seq (.w4 366412647333043226 61196272544327366 61157441922340029 234265274197413266) (.w4 367261478984386251 302800457907377250 118581992229114902 61196805228010102))) (.seq (.seq (.w4 167270063368644549 123076146932290714 53270099374187430 241442533634408450) (.w4 35124820453432746 2890918978454350 229342550156578110 3458894143494514)) (.seq (.w4 183599623670537106 61152085982122474 238349594819494466 180927282244160810) (.w4 170616295184603650 76179404518532822 171636370336714130 122941345286921274)))) (.seq (.seq (.seq (.w4 4716262820194539 120267199912811014 248331403775644958 187679142399908750) (.w4 302807888258345194 171636640687658006 368563446839058470 174022074028065045)) (.seq (.w4 104786106037114102 165160586094910638 20055248866844950 492592058663486) (.w4 2886160072515270 248617315242416590 229197998613011346 254673322293926266))) (.seq (.seq (.w4 175539251123788866 78602143040340558 87336246581726570 67345080933880654) (.w4 164879098187287458 120260800146120982 10625957416345526 492591946727570)) (.seq (.w4 232429003580048318 350793994585577858 148555989070184546 68331621996631230) (.seq (.w4 354027834265634738 61011326896245202 101685929955757458 302807952890209986) (.w4 66642845357246834 180923279215363934 254673322184219186 348965751585578050)))))) (.seq (.seq (.seq (.seq (.w4 186839905819861031 122234260615636895 289578272509338410 238340961888836626) (.w4 289609715804738318 293656601565400037 167276012109896358 93107261278457178)) (.seq (.w4 70864183692042202 72604326890498 52573605945738714 271560639588664806) (.w4 229332735857595674 3451639943731570 359662221603052434 184442124374447202))) (.seq (.seq (.w4 302800324811097598 348960627565335310 308426212177642967 162345235088745042) (.w4 353436452926721322 248057397404304546 229197998466605650 4680529750333818)) (.seq (.w4 32871616228951466 186833961584885858 348959223110239146 162102127043183531) (.seq (.w4 183603261490402585 122935203362050558 267155945673925022 190074265163334482) (.w4 229197998438547590 3449071626819962 359662221603052434 53978455489188962))))) (.seq (.seq (.seq (.w4 289568986480313258 118578607577696094 234262787248564398 88323405282780862) (.w4 370073290899261766 119285846958211642 117027205280635450 80574911546697571)) (.seq (.w4 258609311809866878 321659285696741818 238064722415264078 37788035048869770) (.w4 66368550186100414 122935349495375715 37827471554055806 107030866451308873))) (.seq (.seq (.w4 271984260887151506 65233795206417818 56650139806672130 245660389077222890) (.w4 70512660784734 117034047151087018 366412647351259058 237783191605549626)) (.seq (.w4 248050822019750258 238487432879741838 29906795969453078 248335281998865386) (.seq (.w4 348965751480455070 59322477042637891 1059175559276390 310405582215122330) (.w4 237638867627999374 237783191605549626 20336646527452066 127269127102334114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119417784203935970 56648847270676286 15843513826870762 37513634003488166) (.w4 20343819119952838 323485196469476418 248331403666857022 229332736085924750)) (.seq (.w4 138982253546772850 236094393193664414 85083085457922666 180927282244160810) (.w4 238384770491421454 234399328425804845 53976557077862862 248198139361568638))) (.seq (.seq (.w4 229479469331192714 156855875839532058 234264823038939478 64640966453043614) (.w4 107279133760494158 305048641413647750 107877305666964802 116319686646106578)) (.seq (.w4 37510047487823062 234406106082516090 122937368009843294 238201989460466422) (.w4 235953973624904318 190213731552795498 315326849442880402 185572405110440718)))) (.seq (.seq (.seq (.w4 337281147015600802 115337659854422434 113508325672561090 107876901883548306) (.w4 120262440854554358 260575612210317934 360792509851986 256642646423047570)) (.seq (.w4 245665255270980650 302800496615561734 138983194153261694 85075917168647050) (.w4 246931124004392190 248337103065389366 337249704632456314 104641842375756070))) (.seq (.seq (.w4 260303311473810074 65798239805319206 260577068204754678 85079602327003278) (.w4 300089424138407166 57211706729893174 5137277004095414 114912174274841822)) (.seq (.w4 256783387998880710 99011767531542990 238201989573971346 119282222116182654) (.seq (.w4 96521382067111462 147845708736430985 65804416197001218 260577373147434374) (.w4 235953969457990326 229901698974030698 117032668579304734 60166966452619634)))))) (.seq (.seq (.seq (.seq (.w4 52989582391674407 83538331612162102 55383871736058514 245658568194197166) (.w4 85081457554301534 302801630505926754 238203827740414966 373729957269243567)) (.seq (.w4 185566160129163742 104922990984499858 260303311473806762 42015786158853578) (.w4 53272680850592890 238202440603606254 256220425189232043 164172537327553439))) (.seq (.seq (.w4 256642646297224478 65797969356721578 260577068204755962 227087138089672846) (.w4 245664864571169086 85081457554301534 184441402799095906 147708725102846366)) (.seq (.w4 238209381147674286 107140170251311734 359235731275188278 496109541328346) (.seq (.w4 34132558234979522 177407436183903366 375285474365218126 123082271632198398) (.w4 235953969329933770 248337103065258302 185002999996685126 161359771682802034))))) (.seq (.seq (.seq (.w4 155027830526121082 366415258636980326 348965751572077170 260301820988393135) (.w4 116048661373199730 53271813020912794 293234509466502618 85083093943526570)) (.seq (.w4 115759875433404978 256919792144813270 99017784746253442 20060196901690034) (.w4 238764939359489370 185002999996684850 170644310024980850 184441209546411886))) (.seq (.seq (.w4 302803979941780082 13019082091112622 14999505677131542 37232218964558370) (.w4 299279100101296675 167277961833288626 293228165521539618 234407866894189738)) (.seq (.w4 10485473349278158 212134911870022 305048649896099842 248053532046207430) (.seq (.w4 227368342597737358 248337103065389442 85081457554301534 138983477401949174) (.w4 350458346 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1219,554659404806615814032849436718),(1151,8929206026905981173898),(1693,34231758933872828041336279144671199249),(461,1025081454921766890906921820190),(2199,862823206418296161591145149889426549964098914245311479779584295182350),(743,125131755285837715491348510),(1849,105325098439728178588279072854410830721422930213140428065331478558),(427,2297213618896143601111669624077269291990499345),(2673,472486460127584310202820264597170743373409651715904632465994540809367494775160849)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 234264818950017333 87303911146203310 337279944268777370 305614722524849606) (.seq (.w4 330243718432886218 10494523023461347 4855445495940030 107034577192550534) (.w4 343053041834066678 107878748823562670 52707815102155194 302800324979530990))) (.seq (.w4 235953969237005302 190213727257828202 104921492105272210 348965871781483154) (.seq (.w4 115619379394939815 256783388074124574 240453020638059646 20196441764858790) (.w4 119426735008845146 124208034274543278 138983194153263518 85081019530412130)))) (.seq (.seq (.w4 179797787217432886 366417200128137842 330945829573927519 60208116697204198) (.seq (.w4 175292229077771817 122793847297477470 322369651853959666 117026840382737798) (.w4 14291793799091338 229901840531128322 83536629684343274 20065724437956898))) (.seq (.w4 78328592069627226 53270782224697166 190073337537956474 60173022479588326) (.seq (.w4 52708863101832186 311807077382693414 238629652354764198 3455642768972418) (.w4 185004915343037562 65656010869152370 261008025222978534 302799577628084990))))) (.seq (.seq (.seq (.w4 155024939860564610 238203686034410750 53272680650017395 294221797597060210) (.seq (.w4 238627680854285274 297733874009802543 352979744394586 234399929715722418) (.w4 190073337664440954 64676622106958822 307583389361441786 122943711675222962))) (.seq (.w4 238629652239031030 248194802145106562 185002999880155234 119142269407566450) (.seq (.w4 251292585872927142 99016788390774242 119418930948803986 117032668673280626) (.w4 238770389727384714 248054064665398654 155027830323352698 366417200128137842)))) (.seq (.seq (.w4 185563570289549919 122515490765737422 339670905291342730 106049238676340758) (.seq (.w4 4294119044350106 122941126250800298 316735522305803106 118578534682011438) (.w4 248335539765185994 41729286035013730 238203827626644210 43707646924725139))) (.seq (.seq (.w4 5421908733136334 374722975274962046 256497717142291946 294213555554819186) (.w4 327853779765238746 118578745019933342 85083386167627210 248236394488729010)) (.seq (.w4 27232869379941069 64813258002342462 185567792318192362 334607173455783550) (.w4 105908497208911286 52993465007277898 122233530389175630 248341956395474258)))))) (.seq (.seq (.seq (.seq (.w4 123357029205083046 248049928532206174 179797349172055918 238764857870848310) (.seq (.w4 302803979945450110 348965751691349290 330954789039022495 319977385093042310) (.w4 344742226559049966 101967035557946658 4716627919047906 53270782216832498))) (.seq (.w4 53692964617519106 349251315357910502 85084700410977830 162345479732927450) (.seq (.w4 270573368473751454 228635615650059546 246650001155759026 366413669725051246) (.w4 306992888495938050 3027713576996230 118582013706179506 5003716409103090)))) (.seq (.seq (.w4 229338890577969162 161362533520710558 123641222114155534 115626006685754766) (.seq (.w4 101545402886720554 87610703606253018 79589701888969158 2885253813178358) (.w4 104084085117488518 20060106620741558 118582168106369598 138983924311333918))) (.seq (.seq (.w4 170655442492001026 117030757231953470 242712980714492918 5005576191412754) (.w4 122941349381341194 229478279643339126 302804417960547426 121817007725713922)) (.seq (.w4 120260795836600978 119426734905819218 37506551388774958 118575085811606622) (.w4 229334763192782282 56229834396084450 190214307096891702 185002999879375226))))) (.seq (.seq (.seq (.w4 302804418028442614 73968151415466158 328133171431543442 115057404519720306) (.seq (.w4 116048124701386502 87893372595276954 121671349248919018 170649859191282718) (.w4 183594649959599982 179795712783615550 234265261153520570 253299886363451806))) (.seq (.w4 112665464295199665 310118566899550262 93945565677823470 52707832230513478) (.seq (.w4 65515317317010914 232437679414118218 240172254114290994 185288636624083998) (.w4 85078837644694258 248617504138533234 117028824566011166 252699806174876662)))) (.seq (.seq (.w4 248764692897405442 120684149920474814 302237391959295786 264798501348778926) (.seq (.w4 34692905684769230 70383803106238 265650184745320594 247212397158796586) (.w4 349004436123229082 87330122010797425 262977821831530682 20064556204102290))) (.seq (.seq (.w4 123648533003567678 111115758299319746 113508325613177902 52990346673588046) (.w4 124209258296706538 155024939860563090 161361133397944546 179832812739038462)) (.seq (.w4 328138961118366257 265642144674155910 232429003548852370 179799470849460750) (.w4 119417792871465042 117026445172087822 121706456164930698 0)))))))
def a26 : List (Nat × Nat) := [(427,181106910388954647225223265575255250392604160837107846),(459,23386869871740139723546549971562153538928570876038),(2151,510083890435988452647807205393),(864,78504827883695934687700264379692334598430785919530029554804834440856488245913982385404961313373461082094944030621703)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 37).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x28045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa10a1208e411481b90131fe03f287b50f2f1de63a446e38d5f18ba2a385438a8314fa29a452e0a3d145227884ca8970127223c444b889110ae1fcc39286520ca217e02c185670a7414e0225038906da07e40f681ea03c6071800c8014 else (if page < 2 then 0x28845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a021403 else 0x29045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a221443)) else (if page < 4 then 0x29845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a421483 else (if page < 5 then 0x2a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c3 else 0x2a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a821503))) else (if page < 9 then (if page < 7 then 0x2b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa21543 else (if page < 8 then 0x2b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac29584 else 0x2c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c5)) else (if page < 10 then 0x2c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb031605 else (if page < 11 then 0x2d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b239646 else 0x2d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b439686)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c6 else (if page < 14 then 0x2e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b839706 else 0x2f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba39746)) else (if page < 16 then 0x2f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc39786 else (if page < 17 then 0x300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c6 else 0x308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806))) else (if page < 21 then (if page < 19 then 0x310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846 else (if page < 20 then 0x318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886 else 0x320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6)) else (if page < 22 then 0x328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246440c87990e321a6430c85990a32126420c839906 else (if page < 23 then 0x33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65accb5196832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa195332a46544ca8194f329c6534ca6194b32946524ca41947 else 0x33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb else (if page < 26 then 0x34946924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b else 0x35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b)) else (if page < 28 then 0x35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b else (if page < 29 then 0x36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b34d661acb else 0x36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c))) else (if page < 33 then (if page < 31 then 0x37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c else (if page < 32 then 0x37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c else 0x3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd)) else (if page < 34 then 0x3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d else (if page < 35 then 0x3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d else 0x399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce else (if page < 38 then 0x3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e else 0x3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e)) else (if page < 40 then 0x3ba27740ee79dce3b9a7730ee59dca3b927720ee39dc53b887708ee09dc03b7e76f8ede9dbc3b7676e8edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e else (if page < 41 then 0x3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e083c0e7814f019e023c027800eff9dfe3bf877ecefd1df93bf077dcefb1df53be677c8ef89df03bde77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eed9dda3bb27760eeb9dd63baa7750ee99dd2 else 0x3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca27940f279e4e3c9a7930f259e4a3c927920f239e463c88790cf209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5c78b4f161e2b3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a))) else (if page < 45 then (if page < 43 then 0x3d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a1e933d247a44f481e8f3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f1e7d3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f else (if page < 44 then 0x3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b78f6e9edc3db67b64f6c1ed73dac7b54f6a1ed33da47b44f681ece3d9a7b30f659ec93d907b1cf631ec53d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb73d6c7ad4f5a1eb23d627ac0f579eae3d587aa8f549ea83d4e7a98f529ea4 else 0x3e747ce4f9c1f343e667cc8f989f303e5e7cb4f961f2b3e547ca4f939f263e4a7c90f919f213e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f113e207c3cf871f0d3e187c24f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f791ef13de07bbcf771eed)) else (if page < 47 then (if page < 46 then 0x4e56870d3cb292850f4a0350a7a885513489e536d27d54f8ea09931a20ba4596a01136c281d42e6912900e28b151769c3943328d84d78805d09ea6ff4ede8b2950424ee4a7ea2cd27e242b43f0861cfff1fea5062819d4a2a04f49e08a594dea9b94f76a1953c7a7055324a70d11ca0b74eeca78d3be1f3c else 0x3ff09da544c29d24552a85947f286d43de88a54592847431a9be93f3a21a53e89ac1492288253d8a56d481a25a539c8dc146ca9f55340a7bd38aa98547baa495235a91c478aa77107ca916480481f523d28124f3ca71d1ed286c465480d14b52759500691110cc278c494ca87100b29955234a5894a1a8fd) else (if page < 48 then 0x4ca2a1ad456a4403f5c8b4130ba72d4f789ff50ca26f650c889c11f5a626521aa01d039281e4eaa9f2d42ba77a4f7e84dd44b23bd520e9f594fd2955531ea6313a929e147ee8f6548da75444ce9b294eba4424d7097b139ca8f152e89e2510aa67d4c268908fdca18552b282c1254a6294826927943da375 else 0x8c0d405216e429c9b7114521704844919909122c14d4e9da13b1a4a84c46888945823353faaa311393a5f345608cb13fda381511681c51bfa68d))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8099 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-8099)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 31, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3103) : wantedMask i=outRhs i := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := outPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
        · by_cases he6_7 : i<448
          · have h := outPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
          · by_cases he10_11 : i<704
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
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
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
      · by_cases he30_33 : i<2112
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
    · by_cases he36_42 : i<2688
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1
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
