import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x33c0ce03340cc03180c503100b202c40af02b80a702880a1026809502500930248091024008d022808902200870218085020406f01b406c01a80690194064018c062018005f017805d017005b0168058012804901200470114043010803f00f403c00ec02b006c01a00640180058014 else (if page < 2 then 0x51814505101430508141050013f04f813d04f013a04e413804dc13604d413404cc13204c413004bc12e04b412c04a8129049c1250490123048811b045010e042c10a04241080414104040c10104000ff03e40ef03a80e803980e403740dc036c0da03640d8035c0d603540d403440d0 else 0x7cc1f207c41f007bc1ee07b41ec07ac1ea07941e307881e007781dd07681d9072c1ca07241c8071c1c607081c106fc1be06981a5068c19a0664198065c1960654194064c192064418f063818d063018b0620184060816f05b816c05ac164058415e0570157054414f053414b0524147)) else (if page < 4 then 0xa7c29e0a7429c0a5c2960a542940a4c27809c026f09b826a09a4268099c2660994262098425b0968259093824d0920247090423f08f023a08e423808dc23408b8227088021c0860211083820d083020b0828208081c203080420007fc1fe07f41fc07ec1fa07e41f807dc1f607d41f4 else (if page < 5 then 0xd7c3510d4034e0d3433d0cdc3350cd03330cc83310ca03270c943240c5c3140c4c3050c103030c083010c002fe0bf42fc0bec2f90bb42ec0b982d70b582d50b502d30b482d10b402cf0b342cc0b2c2c70b182c50ad82b20ac42b00ab42ac0aac2aa0aa02a70a982a50a902a30a842a0 else 0x10bc42c10ac41b105c416103040b102840910203fb0fe83f70f703d80f543d30f3c3ce0f343cc0f2c3c90f1c3c60f143c30f083c10f003be0ee83b90edc3b60ed43b40ecc3b00eb43ac0eac3aa0e7839d0e5838b0e283890e203870e183790de03760dd43700db836c0dac36a0da4368))) else (if page < 9 then (if page < 7 then 0x138c4e2132c4c213044c012fc4be12f44bc12ec4ba12e04b612d44b312c84b012b84ad12b049612504921238488121c48311f847d11f047b11e847911e047611d447411ac45b1168456114c451114044f113444c112c44a1120444110c442110043c10ec43a10e443810dc43610d4434 else (if page < 8 then 0x15a856915a0566158c5621584560157c55e1574552154054f153854d1518541150053f14f853d14f053b14e853914e053714b05241484520147851d147051a1464518145c5161454514144c5121444510143c50e143050b14285091420507141450313b04eb13a84e913a04e713984e4 else 0x17e85f917e05f717d45f317c85f117b85ed17a85e917905df17785d917545d317485d117405c817105c317085c016ec5b616d45b416cc5b216c45ae16b45ac16a85a916a059f167859c164c591164058e16345861614584160c582160458015fc57e15f457c15e457815dc56d15b056b)) else (if page < 10 then 0x1a506921a386891a1868319dc67019a866919a06661994664198c662198065f197865d197065a1964657195865519506531948651194064d193064a1910643190464018dc63618cc63118c062f18b862a18a4628189c6251860614184c60f183460c182c60118005ff17f85fd17f05fb else (if page < 11 then 0x1ca47281c9c7261c947241c8c7221c847201c7c71e1c7471c1c6c71a1c647181c5c7161c547141c4c7121c447101c3070b1c287091c207071c186f11bc06ef1bb86ed1bb06e91ba06e71b986e51b006bf1af86bd1af06bb1ae46b81adc6b61ad46b41acc6b21ac46ac1aa86a61a64696 else 0x1f447cf1f387cd1f307cb1f287c91f207c71f187c51f107c31ef87bd1eec7b91ed07ae1e5c7961e547941e4478f1e3878d1e3078b1e287881e1c7861e147831e087811e0077f1df877b1de47781dd87741dc876e1d907621d847601d7c75c1d647561d547441d0c7401cf07381cc472a)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x20d082b20a882920a0827209882520908222084820207c81e20708102034809201c806201480320088011ffc7fe1ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47f01fbc7ee1fb07eb1fa47e61f947e41f8c7e21f847df1f787dc1f6c7da1f647d81f5c7d61f547d41f4c7d2 else (if page < 14 then 0x23608d623548d4234c8d223448cf23388cd23308cb22f88bd22ec8b922d88ad22b08ab22a88a922a089a2260892224488f223488b2228889221c8862214884220c882220487421cc87221c487021bc862218085f215c85621508532144850213c84a2124848211c846211483720d8835 else 0x25ac96a259c9662594964257495c256c95a2564958255c9562554954254c952254094f253894d250894024fc93e24f493824bc92e24b492c24ac92a247891d247091b246891924609172458914244c912243490a241c90123e88f423c48f023bc8ee23b08eb23a88e823908db23688d9)) else (if page < 16 then 0x283ca0e2834a0c2828a08281ca0627b89ed27b09eb279c9e527909e327889e1277c9dd27709db27649d8275c9d427409cc27049b926e09b726d49b026b09ab26a89a5268099e267499c266c99a2660997265899526509932628988261098025f497c25cc97225c497025bc96e25b496c else (if page < 17 then 0x29f8a7d29f0a7b29e8a7929e0a7729d0a7329c8a7129c0a6f29b8a6d29b0a6b29a8a6929a0a64298ca622984a602978a5c296ca5a2964a51293ca4b2928a48291ca462914a44290ca422904a4028fca3e28f4a3c28eca3828dca3628d0a3328c8a3128c0a2f28b8a2a28a4a282848a10 else 0x34dcd3534ccd2b34a4d273494d233484d1d346cd19344cd1233c0cef33a4ce43384cde333ccce3308cc032f8cbc32e8cb532cccab32a4ca32c88b212c80b1f2c74b1c2c6cb1a2c4cb0e2c24b032bf4af62bc4acc2b0cabb2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a00a7f))) else (if page < 21 then (if page < 19 then 0x38e4e3738d4e2d38ace29389ce25388ce21387ce1d386ce133844e0f3834e0b3824e073814e0137dcdf537ccdf137bcdea37a0dcd3730dcb3720dc63714db636c4dab3698da13680d9e3670d923640d8e3630d883618d843608d6e3594d64358cd60357cd5e355cd52351cd4234f4d38 else (if page < 20 then 0x4061014404d0123fd8ff03fbcfca3f24fa23e78f9d3e58f8c3dbcf6b3da8f613cbcf023be4ef43bccef23bb0eda3b50ed23b40eb63ad0eb23aa8ea83a98e9e3a70e9a3a60e903a38e8c3a28e883a00e7e39e8e7839d8e6e39b0e6a39a0e623968e583958e543948e443908e4038f8e3c else 0x508d4225085420507541b505d41650554135049411504140f503940d503140a5025407500d4004ffd3fe4ff53fc4fed3fa4fe53f84fdd3f64fd53f34fc93f14fc13ee4fb53ec4fad3ea4fa53e84f9d3e64f953e442850a041e5078412904941210474115043410903f40f90374089019)) else (if page < 22 then 0x51d947551d147351c947151c146e51b146b51a546751914635189461518145e517545c516d45a51654575155454514d4525145450513d44e513544c512d44a5115444510d44050fd43e50f543c50ed43a50e543750d943550d143350c943150c142f50b942d50a942950a14265095424 else (if page < 23 then 0x53954e4538d4e253854e0537d4de53754dc536d4da53654d853494d053394cd53314c953214c752f94bd52f14bb52e94b952e14b752d94b452c94af52b94ac52ad4a952a14a752994a552914a352894a1528149f527949d527149b526949952614975259494524947f51f947c51e9478 else 0x57bd5eb579d5e357855de57755dc57695d757595cd57315cb57255c356fd5bc56e55b756d95b356c15a956995a4568159c5661597563558855e557655b956c559d566558955855515525531549551954554f553c54e153354b952c549d5245481517545951254254fc53e94f353a14e6))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x5b656d85b596cf5b356c55b096c15af56bc5ac56af5aad6aa5aa16a75a956a05a7169b5a696995a616975a596915a4168e5a296895a1d6855a096815a0167f59f967359b166a59a56685991663598165f5965655594964958dd63158b16255879616583960b58055f957dd5f657c55f0 else (if page < 26 then 0x5e8d79d5e7179a5e657975e5178b5e217855e117815e0177e5df577b5dd57725d957625d8575c5d697585d597505d3d74b5d257365cd57345cb17275c8571e5c617155c417095c217075c197045c097005bf96fd5bf16f85bdd6f65bd56f45bbd6ed5bb16e95b896e15b7d6de5b716da else 0x610584060f583c60e983960dd83660d583360c582f60b582c60ad82960a1823608581e6069819605d8166055814604d812604580f603580c602d809601980460017ff5fe97f85fdd7f45fbd7e85f8d7e05f717db5f697cf5f357ca5f257c75f197c05ef97bc5ee97b55ec97b15eb97aa)) else (if page < 28 then 0x63298c963218c463058c062f98bd62ed8b962dd8b662c18ac62a98a962a18a5628d8a1628189f627989c626d8976259894624188a62218876219883620988161f987c61e587761d987561d187361c586d6185860617d85e6169859616185761598556151853614985061398496121847 else (if page < 29 then 0x66999a566919a066719996661997665598d660d98265fd97865c196d65b196165799556545947650d93b64e993464c592d64b1925648591b64659176455913644590e6429909641990364098fe63f18fb63e98f863dd8f563cd8ef63b98ea63a18e763998e163798da63658d363358cc else 0x69ada61696da57693da4e6931a496915a44690da4268eda3968dda3668cda3268b9a2c68ada26688da206845a10683da0c6825a086811a036809a0067f99fd67e99f767d59f367c99ed67b19ea679d9e267819dd67619cf67359cc672d9bc66dd9b666d19b366c99b166c19aa66a59a7))) else (if page < 33 then (if page < 31 then 0x6d5db556d45b506d3db4a6d21b456d11b436cedb366cd5b2a6c9db196c5db0c6c25b006bf5af16bbdaee6bb1aea6ba5ae66b75adb6b65ad46b49ad16b2dac86b15ab56ad1ab16ac1aae6a91aa06a75a9c6a6da9a6a5da926a35a846a09a816a01a7f69f5a7c69e5a7569d1a7169c1a6d else (if page < 32 then 0x7009bfb6fe9bed6fadbe66f95be46f7dbde6f71bdb6f65bd86f59bd16f3dbcd6f2dbc86f1dbc56f0dbc26efdbbe6ee5bb86ed1bb36ec1bab6e9dba66e95ba46e8dba26e85b9f6e79b9a6e5db956e4db906e31b876e15b816e01b7f6df1b7b6dd9b716db9b686d95b616d7db5e6d6db59 else 0x7321cc77319cc57301cbe72edcba72ddcad72a5ca7728dca07269c96723dc8e7235c897221c87720dc7f71e1c7571c1c6f71b5c6c71a5c677191c63717dc59715dc527139c4a7119c4070fdc3e70f5c3970e1c3470b5c2b70a9c267095c1c705dc167055c137049c10703dc077011c03)) else (if page < 34 then 0x7725dc376f5db176b9daa7699da4768dd9d7665d987659d94764dd917609d8075f5d7675bdd6b75a1d677589d617575d5a74e9d3674d1d267495d20747dd1c7455d14744dd107439d087419d0173fdcfd73e9cf973ddcf673cdcf273b5cec73a9ce97391ce27375cdc736dcd77345ccd else (if page < 35 then 0x7a3de8c7a11e8079d5e5a7961e547945e507935e4c791de44790de4278f9e3c78e1e3378c9e3178b9e2d78b1e2a78a5e28789de257889e20787de1d786de197861e177859e117841e087819e057809e0177fddfe77f1df777d9df577d1df377b5de97795de17769dd77759dcf7735dcc else 0x7ecdfac7e9dfa37e79f9d7e51f8f7e1df847e09f777dd5f747dc5f707db9f6a7da5f687d99f637d89f5b7d59f557d49f507d2df467d11f437d09f3e7ce1f2f7cb5f247c51f057bf9ef97bd1eef7bb9eea7b79eda7b45ed07b25ec67b01eb57ac1eae7aa9ea67a79e9d7a6de9a7a4de90)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x82ca0ae82a60a782960a2825208e821e08581fa07881d206e81a6067818605f81720598162055814e04e8122047811604380f603780c603080be02d80b2023808201c806a019805a014804e011803a00c802a0078011ffd7fe1ff57fc1fef7fa9fe57f7dfd17f3dfca7f1dfbf7ee5fb8 else (if page < 38 then 0x8586160857a157855a155855214e853614a851e146850e13c84ee13a84e613884da13184c212f84a61278496124847611c8466118845210d8416102840610083fe0fa83e60f883de0f583d20f383c20ed83b20e9839a0e183720d983560d4834e0d283360c983120c3830a0bb82e20b4 else 0x8872217885a215884a20e8836206880a20087fa1fc87ee1f587b61e687921e1877a1dd87621d587421c5870e1c286fa1ba86e61b386ca1b086be1ab86a61a8869e1a5868a1a1868219d867219b865e192863a184860e182860618085f617c85ee17a85e217485ce17185be16e85b2165)) else (if page < 40 then 0x8b822db8b422cc8b1a2c58b122bd8aee2b98ace2b28ac62a78a922a38a6a2998a562948a4e2918a3228b8a2a2898a1e2858a122818a0227c89e227589ce26c899e266898e262898225f896a252894624e8936242890624088f623c88ee23a88e623888d622e88a22278892222888621e else (if page < 41 then 0x918245f9176458910243290c642f908e422907241a903a40d902e408901e3f18fb63e18f7a3dc8f623d78f563d28f3e3ce8f1a3c58f123c28ef63af8eb23998e3e38e8e2a3778dae3618d4234a8d1e3458d0233f8ce23358cd23308c9e31f8c663118c3e30a8bf22fb8bb22eb8ba62e7 else 0x946e518945a515944e50d943250b942a50093fe4fc93ee4fa93e64f593d24f293c64ee93b64ec93ae4e993764d793264c893164c293064c092fe4be92f64b992e24b392c64b092ba4ad92a64a8929e4a692964a2928249e927649b9236487921a483920648091ee47991da47291c246b))) else (if page < 45 then (if page < 43 then 0x96f65b896da5b596c25ac96aa5a8969a5a596925a3968a59f9652592963e57b95da57495ce57295c656d95a6567959a561957a55d955e555954e552954654e953254b952a5499522544950e53e94f253b94e253794d253394c652f94b652b94aa52994a2527949a524948a520947651c else (if page < 44 then 0x9ae66b79ad26af9ab66ac9aae69d9a6a6999a626959a4e68b9a266889a1e67f99f267b99e667699ca670998e661996e657994a6499922647990e63a98c2628988a61c985660f983660c982660097fe5fe97ea5f797d65f397ca5f097a25e7979a5e4978a5e0976e5d4973a5cc970e5c2 else 0x9f1a7c59f027bb9eea7a39e5a7959e4e7909e3e78c9e227859dee7789dda76e9db67699da27669d967609d727589d527529d467509d3a74d9d1a7449d0272b9caa7299ca27259c8e7229c8271c9c5a7139c3e7099c227079c0a7019bfa6fc9bee6f59bbe6e99b766d49b3e6c89b0e6bc)) else (if page < 47 then (if page < 46 then 0xa222887a21a885a212883a20a881a20287fa1fa87da1f287ba1e6878a1d6873a1ca86fa1b2868a192863a18a85fa17a85da17285ba166857a15a855a152850a13a84da13284ba10e841a102839a0d6833a0c2828a09681da04e80da0228019ffe7fd9fea7f89fca7ed9fa27e69f627cc else 0xa6ae9a7a69a9a1a65298ba612964a58294ea4fa93ca4e2937a4c2929a48e921a48291fa47691ca44290da40e8fba3ea8f5a39a8dfa37a8d5a3528d1a3428cfa3368cca32e8caa3228c7a3168c4a30a8bea2f28baa2de8b2a2c28ada29e8a5a28a8a0a27e89ea27689ba25a894a24688e) else (if page < 48 then 0xa9cea71a9c2a6fa9b6a69a996a64a98ea62a986a5ea976a5ba966a58a952a52a942a4fa93aa4da932a4ba926a48a91ea46a916a44a90aa41a902a3fa8faa3da8e6a38a8daa35a8c2a2da8a2a25a882a1ea86aa15a83aa07a7f69fca7a69dfa77a9d3a73e9cba71a9c5a6ee9b8a6d69b3 else 0x2adcaad6a76))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3075 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 3, refAt (3072+i.val)<10973 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3075) : refAt i<10973 := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := inPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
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
        · by_cases he21_22 : i<1408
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
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
      · by_cases he30_33 : i<2112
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
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := inPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := inPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5919, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3075) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5919, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 26961844051718153 68612452859056702 123079943710246830 376270473473232306) (.w4 126740402692630990 432560551081350882 431866175151868382 201616242848501906)) (.seq (.w4 184724054653736538 152213836504444870 124064045341421506 68331591868287310) (.w4 192183059925381046 245663309794972966 428065369867496790 312085395493924791))) (.seq (.seq (.w4 185007724209186670 425110698422379422 428053893496384702 165016949446977391) (.w4 380629818063267694 274793225460584942 400611904418819214 82265165917786102)) (.seq (.w4 129552833087212794 88887344290010546 352487500327489786 197390334113813802) (.w4 204575002847812422 425102907375293298 429754219495231670 432418018267408163)))) (.seq (.seq (.seq (.w4 408357319511709822 174450213685626942 432463416141492018 117027170991281833) (.w4 425110045653669338 408783817353047230 245663309799173698 174450213685636438)) (.seq (.w4 338380582559887154 153757357823824122 425110698422382470 62137238804475070) (.w4 46656120563639622 184019886043496450 256924576432333506 244113870262576678))) (.seq (.seq (.w4 274792031309472054 87763020625281838 408357319512100382 200064440886046598) (.w4 320817257434125882 174450213685630246 352482243102191410 375531933706170294)) (.seq (.w4 298161017346134206 143766275933154446 68611636674891734 380777058108771946) (.seq (.w4 196827246721437946 204574401400870378 425102907375293298 352482243102183606) (.w4 403014912866718290 192329943610071835 199782210187500358 298199852487611230)))))) (.seq (.seq (.seq (.seq (.w4 115346597465623781 151939233737551666 161506526682852475 151647923011916598) (.w4 200064440870311042 285392741047276382 400610121842102945 175297249843159746)) (.seq (.w4 97469809737795418 58618261555980690 22025431960322234 335739605764343094) (.w4 201331134326577946 190501163600126878 352482243102183606 429746651878068818))) (.seq (.seq (.w4 271705160107404478 88878432221991330 190638057083969454 320817214677261126) (.w4 403014771254432606 320643892109841702 378936467072025130 431574070026768878)) (.seq (.w4 149113462733214498 129548868922183546 413987008023303598 380777058037342366) (.w4 334188474129907714 120693320847266042 342776918301412674 170505552374202978)))) (.seq (.seq (.seq (.w4 88879600382058114 374437445904305546 376122610580653938 190633659149521198) (.w4 408357319512233434 320817210174156678 199782209997706534 403014912984027998)) (.seq (.w4 151796338992320694 96062039748841750 152923064461756334 298157405093438886) (.w4 170516663498115794 192188518978103698 408357319511709018 175153617795231622))) (.seq (.seq (.w4 429754893804181038 175541226749504702 260868361479201050 492780979823306) (.w4 165024951056270650 352486168766255854 201331134326576962 425110698422379422)) (.seq (.w4 209531644012604606 207804139366460977 60730998749076286 374575743688050582) (.seq (.w4 192181736948042382 200064441096803674 175150052836841018 199788343369206482) (.w4 429747124441781086 22035983949212862 158833012597532298 28222988536580030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 97465746882233778 170516663543072814 376131711870904722 146723347931927422) (.w4 408357319523504226 320816746317557638 174450213685630246 285357556679520050)) (.seq (.w4 158830547392438191 87752532315148882 245663103723178462 174453907380841814) (.w4 190500489523703734 230466366864007087 82123565049260598 152913366305810838))) (.seq (.seq (.w4 6133069767180290 2749584651127482 165025466145898542 150099230799630830) (.w4 408357319507645738 200064440884211590 425102907488015930 429750628896675110)) (.seq (.w4 238737431460392126 170506853787836290 386113984511282782 152911596779149718) (.w4 46665908757923046 295619281121509410 408357319511708970 175153914035508786)))) (.seq (.seq (.seq (.w4 320811188597495342 190500489523696478 208086605574023570 68893111635609946) (.w4 425103590176655990 56085655608732862 70392715347598 214981716821344450)) (.seq (.w4 283520272439251218 1623409784851042 192036786308976778 199923759443023194) (.w4 201612596206179894 245661789374849950 376126291407744342 425102907375298962))) (.seq (.seq (.w4 403014912853873350 63826230381750710 342943786348258834 386125026845068897) (.w4 170513932145463546 283520272439251218 264100247169075810 183879135617552878)) (.seq (.w4 192323638504132746 184731016793232858 320817257434125874 169099414606648614) (.seq (.w4 274792031319302062 147574722118880798 199788291831174010 245669584958985054) (.w4 1029077785587030 22176400101540142 173036778483558806 161503696279633922)))))) (.seq (.seq (.seq (.seq (.w4 96621489111508774 199930665529315518 320817248843142710 285350418185131302) (.w4 127164706716322762 175433782858027890 174450213871233474 286061407158611762)) (.seq (.w4 209535234828079698 335730624953778205 1197692781527670 243413545616741174) (.w4 2885967095730670 200064441096803626 190497981054391866 274792031319298270))) (.seq (.seq (.w4 147574722118880798 199788291831174010 408357319724307294 403014912741810114) (.w4 170506875399348163 68330969221898178 175152840225791618 374443566232834146)) (.seq (.w4 403014771016668718 375711187240955830 274793813991397187 408357319511707230) (.seq (.w4 425102907375293298 295905849122073790 22452558006392818 27806415203403322) (.w4 205553370513347310 505253516346086 338406874944440238 125473701008713030))))) (.seq (.seq (.seq (.w4 192323642796740858 201331134326576602 285350418145022834 190497981061988430) (.w4 375707454749215390 374443566232834146 403014771016668718 311289254932847430)) (.seq (.w4 222297850104581325 116884629523868378 129975045552801718 311252575891426922) (.w4 209492327926927778 175433782609521078 196827191051889090 204574401400870378))) (.seq (.seq (.w4 425102907375293298 429750628896674014 19492757741219006 201760252856697610) (.w4 425110698422376034 15279480398785726 312792252735886094 70637198836490)) (.seq (.w4 320816750693656186 400473451767468894 102251044618579762 245659998303489238) (.seq (.w4 169107557765688662 403014912729620398 165022743500196699 148978012484209498) (.w4 278592712312820010 259492886 0 0))))))))
def a0 : List (Nat × Nat) := [(3053,16107806883),(3072,7527140866422448726062),(1952,19923636643170404819104),(2904,5192923327529373087459396149313695),(2118,9408758318030472372369),(2027,131954348679213),(2016,348483042955904073192854397451197850312716),(1478,129664821272017403366318220),(2436,179610696916806438524071601220946318251701453319430186),(2032,2432084549959966880),(2669,131954348679312),(1979,4239114700711894418163257857381942988425472828538444119895510672899478911700783617095814114443308)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151931987931242221 142505415163448042 380771234278868886 117166826136999402) (.w4 116604962683686902 175159587622029238 403014771016668718 245668751422205878)) (.seq (.w4 399738154643035610 199782209875680106 403014912984027998 408357319678298590) (.w4 39478753443224283 241862409840961334 320816750599275126 400473451767468894))) (.seq (.seq (.w4 88884432100068074 425109049372777286 241905673168687926 151790417183713245) (.w4 73689271529575294 241861971765041122 283518941048154690 278595212178041850)) (.seq (.w4 68611636637142766 190640711340723818 192323638499415526 199782210205849050) (.w4 169099092666553182 82132623490097070 286051030377892234 408357319678298590)))) (.seq (.seq (.seq (.w4 213710427156623286 170503765891948902 151647914598142774 283523532392960138) (.w4 125472824847440682 35958816986697982 94087119488484994 68893111526817802)) (.seq (.w4 117308280738219318 152917511260808594 197249407722657182 428059077523608914) (.w4 149256742995436446 174450213685628298 169099092666552814 408357319411179438))) (.seq (.seq (.w4 429754219727759798 399775785846087407 375704822033748718 146724189897953530) (.w4 425102907333619590 245665787949421434 399813135103372630 94085229441526181)) (.seq (.w4 100980618985414114 52850231948148746 244680213387875086 337558868021937934) (.seq (.w4 150672677725078962 380771242784402530 321378721150600558 175434637369877926) (.w4 155026846833250414 98317357096050414 285350418393532894 197390334109357394)))))) (.seq (.seq (.seq (.seq (.w4 184731016989711174 320817210188174470 199782209997706534 403014912984027998) (.w4 169099045438529455 51300522078313238 39065002076745594 320816746317550462)) (.seq (.w4 418910337605637414 173753492580536486 199788343369211822 403014771254432606) (.w4 167842621243434975 136166421324696254 374434336519171138 192323642759522754))) (.seq (.seq (.w4 175160867781548870 170516440253666862 429750628901006978 69176127657061566) (.w4 136172112455211670 197395947570663478 245661007696697014 199782209875815766)) (.seq (.w4 418910337838420830 403014912853873482 88316727819930955 428909691472906142) (.w4 150803171964428122 192179971789884046 199930064285144410 195277841558086558)))) (.seq (.seq (.seq (.w4 196827620383730246 174450213685626926 66792722353565490 119702591854292870) (.w4 285350560111989626 169069527212698814 143341134124622814 112102690380654410)) (.seq (.w4 378526426566040226 88598941321859490 386125546541877710 129834600190906370) (.w4 282391881434598250 184871153031124454 418910337619927966 380771238489297062))) (.seq (.seq (.w4 199782209997706730 39060659926274910 359097055326835582 429754219597599562) (.w4 154603552138895195 184161461366362934 337841850487612066 48344858566403474)) (.seq (.w4 54124007636010298 428769847187808706 192318647897499050 199923239733630302) (.seq (.w4 170509280679499318 380771234152132226 199782209997706730 359097708446290782) (.w4 173741621626734442 339296015110578094 309977468750074637 416103335828591394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131386908806287778 128294991792376342 95643301781112726 95073295147010722) (.w4 431292985881865842 149961663094395590 175150052787163282 170516440253666862)) (.seq (.w4 39067716223839874 285350559889036158 175437897223705462 429754382769399774) (.w4 388369945303166142 95077461321122246 82552846999038482 83811620388931762))) (.seq (.seq (.w4 14849242003212750 69174569387884766 494232774576022 106189688500849626) (.w4 339258498595237790 175301312858367318 192182858145402962 184730415542768986)) (.seq (.w4 190497981053343282 195279220247302310 196827620383730246 174450213685626926) (.w4 66792722353565490 119702591854292870 285350560111989626 374546260211477694)))) (.seq (.seq (.seq (.w4 428758534293880834 199923698941369590 428793980795033142 374581825361741353) (.w4 200205182667658798 207801201595949247 90850058316355678 121955040350508374)) (.seq (.w4 425102907375293298 170506420312808262 167838163071741570 246192622834495414) (.w4 7670637896344962 36662122447316378 95644057792620646 304068603010156438))) (.seq (.seq (.w4 184864328278414198 73682184931317298 418910337628574578 173740904124843094) (.w4 174453907203104686 190500489523703734 399628489909640075 60735796242095934)) (.seq (.w4 189513973794669726 408357319471603902 197395947634234498 28927844019934902) (.seq (.w4 418344222134579170 169108876387879614 175578634718490522 173751388147092810) (.w4 428058884369751982 174450213685629094 403014770993213366 400197358547152867)))))) (.seq (.seq (.seq (.seq (.w4 71792574793522 153909605638145654 175572054721634138 184864328497958218) (.w4 425102907376997978 359097055481107274 260262454684757182 68614372564470214)) (.seq (.w4 271422518080774906 151645753984357134 353894776099115502 67770381468632134) (.w4 228072558364262694 9222181831255366 46665908452001422 497939209192438))) (.seq (.seq (.w4 430867822747516950 6122271875858618 29071806860563142 175432932453330278) (.w4 196832997680818142 428065532909131242 199923239541216394 320817248843142710)) (.seq (.w4 199782209997706534 418910337838420830 403014912853873482 244401800569071583) (.w4 173041344080449754 136170991167933058 95922925742134614 194716545098909606)))) (.seq (.seq (.seq (.w4 352941139629530 311815332280337718 335730715138654394 190497981201322234) (.w4 175160867589133914 170516440253666862 429750628901006978 294498474200116414)) (.seq (.w4 153767828785271278 175435646664381126 55953934336073902 244818219027998118) (.w4 58618261554538898 492592034283706 117306133254440870 152917511260808594))) (.seq (.seq (.w4 196827238282237342 201612596207628166 190501163600126878 285350560167695086) (.w4 400022086336065462 409199369284035378 363882851374138166 95070370648625430)) (.seq (.w4 192179993348479754 204567752861488474 121953588541853214 82122710681586106) (.seq (.w4 173047000498243978 200071402902329474 95638577416705158 408357319533856662) (.w4 205624794 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2027,16107708579),(3046,594249606421214893181782827019),(2095,558506284291792940),(2551,16107462687),(1568,1240256287358499842752656668453459920227769707780647748843848998436894)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170514425957126737 175156512466218626 174450217989510702 220794233892188086) (.w4 153906770907835493 220751911131486150 244255269074569278 245664018349099678)) (.seq (.w4 359096737571089750 199782210197328622 173753492913591134 220795049915391918) (.w4 417502391657894709 96763880386403242 52575934167716550 175576753433673730))) (.seq (.seq (.w4 399344708503935774 196825932391323774 184871754478066502 199782209984603038) (.w4 418910337838420830 359096737653527370 250973849147879350 260014891375857690)) (.seq (.w4 74251487183834654 418910337776947794 335733945308221610 197386103387391278) (.w4 196827474334127798 6691591275614626 201753333562933266 190501163600126878)))) (.seq (.seq (.seq (.w4 285350560176210746 429754219445430674 175297821186890975 129416506708791350) (.w4 175158763020946974 150098320185296586 46664723176697410 376126291360546818)) (.seq (.w4 245663309799167534 214977044039150934 201326774536700094 425102907488015974) (.w4 173753492544754982 172336776428986286 416700817687125214 175293234135248225))) (.seq (.seq (.w4 175575297668753134 95634364117754038 260017769311963030 310541934688407722) (.w4 335730625235326942 53843520357598922 633333773436374 58196748933332994)) (.seq (.w4 201759651633763814 201331086869599794 170508812406694814 29073250108124802) (.seq (.w4 175442342643700554 199780586658277826 429754219727754078 227933362786966751) (.w4 430732010725016378 175296927733320106 95640093745416086 227929720590635062)))))) (.seq (.seq (.seq (.seq (.w4 376126098196208862 127160042666929510 418910337776947794 320816450058523466) (.w4 428066185677837870 425110045653669158 143908296678681790 135605271000067206)) (.seq (.w4 214848255159381694 146449457767713438 245661162315517318 199782209986309462) (.w4 192190103888139102 429789404094075630 305330859503456929 6134104798861278))) (.seq (.seq (.w4 339539599510540538 429746007517758486 16260340469399842 165019337324170370) (.w4 244252816934776166 139545568493639642 127027684374678174 192323642799099970)) (.seq (.w4 154043204880111066 190497981054391910 408357319441847990 174450213685628686) (.w4 418910337834626866 378484848276221830 93523168614746566 172338292305365878)))) (.seq (.seq (.seq (.w4 175295454779611558 28785362747856850 41589781287608530 430586347921014958) (.w4 149116001049848814 396952987245285970 78182593307021182 192464384577574230)) (.seq (.w4 185004129468618210 320817248828724838 245661003408938278 175151942600699222) (.w4 421029169526150702 408917933168340870 175572033600557806 41137986336659418))) (.seq (.seq (.w4 402441702098800854 295629009361113762 88031485836071330 430597583555461122) (.w4 127161356614565966 286061046292353282 196827246716586602 201330614424769674)) (.seq (.w4 175151521729815454 245670259035412014 428065919368899926 169107519219503998) (.seq (.w4 403014582034443622 117169901333162211 138140139159235518 68330969254267534) (.w4 196827246716725474 245661003408938474 199782209933487446 170516315933053790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175572033609084546 378489529790568410 93523168614746566 172338176341248886) (.w4 304064222051242766 60734787063191974 75297224852638 151785877628465102)) (.seq (.w4 95215823775928462 102390781608266382 192042167711500958 197390342699291994) (.w4 201330614424769674 151932361591956382 174450213685628686 169107519411531570))) (.seq (.seq (.w4 66089034911788390 147709343610770302 408357319727065314 70554597698750) (.w4 151785877628453018 95071079083085966 185005297694878738 135606714153113190)) (.seq (.w4 425102907375293298 428065854961692350 374444386608288638 214976515615921947) (.w4 165019285715626990 196825928051924726 201752835672185670 190497981054391426)))) (.seq (.seq (.seq (.w4 425102907375293298 214841134336250606 100280697351810238 378936879327419726) (.w4 127160235745419650 68612036241337422 375985128810023586 195282484396622642)) (.seq (.w4 293371475809473950 100701244532135594 68330183125830166 368244146013145974) (.w4 192042167816226646 190497981050197342 135613032106757510 425102907375293298))) (.seq (.seq (.w4 214841134344777406 170515946327452050 138109899679673986 133915914577842170) (.w4 368244992095627938 121812997394076358 175151942839507782 421029169526150702)) (.seq (.w4 403014861438653166 90436121329375194 312519870344401678 88599177597882786) (.seq (.w4 286053135062864582 154042998675287114 135604287501968286 68611739697491646) (.w4 165018916432579234 196833839541327998 68339138236454314 192182909685402270)))))) (.seq (.seq (.seq (.seq (.w4 175160283675824878 403014771016668718 61302619285467014 402580876237930518) (.w4 34553812922598546 223566849704792482 367544847992819262 169104461038030658)) (.seq (.w4 201470415605929446 149264954936989282 76493747710267118 165015897078566550) (.w4 194722493702674558 73678993647937622 192182909802848102 135613032106757510))) (.seq (.seq (.w4 175160867791377134 66089223894013486 214841134186173306 64962455236226238) (.w4 418342659128371430 321376071215157430 194711507233084282 68334783296115282)) (.seq (.w4 408917327492614814 170516315737232254 196827246716726914 428057772054747974) (.w4 200064440870311042 199782209984603038 421063679821812574 336011438523226565)))) (.seq (.seq (.seq (.w4 358962300949954562 149961435454186902 107183200461563867 300836627165155578) (.w4 82126142021895474 282817186335624138 148134936078650014 416939531748185434)) (.seq (.w4 174450213685629110 88888787131772022 173753402703682374 300866142394592958) (.w4 173048344886844109 190639255555084538 106188941254927262 95639754233024466))) (.seq (.seq (.w4 192322298557040534 150531467780756822 400473846913110898 245659998594730754) (.w4 421021498948005206 115450704257297598 299985515166894918 195558706697930678)) (.seq (.w4 380777011103081242 197390334107522534 78182700699293366 144893593046158758) (.seq (.w4 148128919032235926 127028646775821130 425102907375293298 139588866152803518) (.w4 78220139850704349 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1619,7464520983750641772786190748319761),(3041,1966243),(2991,13691543617),(2550,131710437461349742011021091405837353986876806776602635),(2137,1282567542299761926849151459359),(2509,61661600107962053658755103),(991,5172638442650105756075616281763985),(555,277701319264730063088837492575821006848011)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 245661952669321389 425102907488021846 403014646461961510 111542347506949983) (.w4 299704039993581514 281549312005048246 380772582991794046 56652197153021790)) (.seq (.w4 196827397077799190 121814539049965034 144893593027416210 185007724312072494) (.w4 400473116970909962 282817186223819522 88884453481056926 245670134480703602))) (.seq (.seq (.w4 175153673729682774 174453907373364782 14572143658348338 300826387829687006) (.w4 107183848032020278 353185359186694966 95639754233024678 192322298557040534)) (.seq (.w4 192182364147225458 88888787131772022 173753402703682374 396221993761844926) (.w4 151512665900129198 199782210187500358 421021498947998558 142499947592625342)))) (.seq (.seq (.seq (.w4 213710427981914079 71861256913422 37506839460521438 287039388183626854) (.w4 73540695708078218 353185763248254038 196825971305426506 149255823872435102)) (.seq (.w4 95639754233023234 148128919032235926 408357319720506186 199782209986310022) (.w4 403007663079232350 250870802142695726 68611628080368902 245663292503558162))) (.seq (.seq (.w4 199782210205855062 421021498947998558 274236055453805758 121812997196943090) (.w4 425102907375293298 245659998594732146 403014646461967702 137404034687111470)) (.seq (.w4 138423688611960554 68611636674889866 204146618419711594 197252650227666182) (.seq (.w4 175151521695864282 148139179605169710 408357319411175570 403014646461958914) (.w4 296933137531219846 347700604577321781 272122232468080746 116609377974161210)))))) (.seq (.seq (.seq (.seq (.w4 69458054416240478 129834299473987502 131666150416780898 196827396926934278) (.w4 121814109708554522 282817186295255186 88884453481056926 245670134480703602)) (.seq (.w4 175153673729682774 192190013460387374 403014019392409902 386117167309950703) (.w4 218217579600350822 196827195371102454 199782209920636598 428057591681717086))) (.seq (.seq (.w4 408357319411178458 400516006518133578 196833160824560485 174450213685628294) (.w4 88888787177385778 421021498932403014 246830669214978938 243133668466043645)) (.seq (.w4 190632254689578986 428057591469643238 143388778338388446 312231239935267233) (.w4 115339609561047338 153756086154898610 230884885496143726 206393771113127194)))) (.seq (.seq (.seq (.w4 218215792900247694 320816922396656226 99154115472594214 192320696531227374) (.w4 192182364147225458 131803005109869530 80576174255181662 143346060486184186)) (.seq (.w4 257485464978265502 425101159410767322 143767310821952754 246787139412363602) (.w4 82124673482691450 148128919032235926 173752891451060102 93949697703489214))) (.seq (.seq (.w4 175436810580723614 173753492610034806 295596132696796862 246818419609642854) (.w4 299990548590824657 286616742033431626 5841436858323618 346566067228180642)) (.seq (.w4 127164964509515858 93524689069216338 190633856657063982 201753058809025878) (.seq (.w4 121814109708555866 148131530292007794 72561602387974982 194717623208187318) (.w4 196834350522767018 400473116956101958 93945278033367930 403014646461968262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131803443220514766 69457509004674990 302098139563003502 281555664240968454) (.w4 127164367429374846 121814109708555602 401035121866254738 91270406626283702)) (.seq (.w4 108731617800949898 282253665202673334 116613471178788978 386822190218545078) (.w4 129832444073676778 174450213685630294 194722536547226970 72563238782309194))) (.seq (.seq (.w4 425101159327667630 403004308491408858 388368296926682967 165023365912924578) (.w4 108724256084795222 204567752696208834 148131530292007794 400479950255889222)) (.seq (.w4 204145682013686098 98451880012221698 428065369863689034 116604971274143694) (.w4 78745083724629942 246752377078222074 219907361491456214 190631627445965294)))) (.seq (.seq (.seq (.w4 408357319507514706 190501163600126878 150520958224640402 93945278033367930) (.w4 403014646461968262 243269123256654595 174450213685628294 428065919389208690)) (.seq (.w4 117170189286185798 243305939881373490 161501626000814029 97613253155949202) (.w4 2755172287057678 428058940084524330 320817248828724838 174450213685630246))) (.seq (.seq (.w4 400479950267683658 194712825615550802 425101159327667630 403009221913941466) (.w4 302519799237749491 46665054059434478 26818679892541442 165023348877099090)) (.seq (.w4 428058940084529906 201331082560476774 199782209984603038 204142289199502154) (.seq (.w4 72558157627198722 243269909278430506 403014771016668730 158790648243890578) (.w4 87752532120119710 320823566782371114 271706569826440486 403014771016668730)))))) (.seq (.seq (.seq (.seq (.w4 95600787282667922 158830985239136150 173744950054294214 245670349442592446) (.w4 214700240991792470 150528315386036986 190497981010351590 338407506633763218)) (.seq (.w4 204143306778808050 204569328966113554 126738044718355322 47076704909725062) (.w4 129560641416275270 199782210033747870 428065919389208690 174456578847349574))) (.seq (.seq (.w4 34942929803882290 22588725569454954 173041979654604510 153760333955271686) (.w4 169099096852597346 63965577153548706 161502978937521150 242142677766307850)) (.seq (.w4 128988010507866366 126737688431895954 225825083499024634 192323638497975258) (.w4 204567752861488602 174450213685628294 421021498690055986 408357319727066302)))) (.seq (.seq (.seq (.w4 68613479463594386 278739298598886146 346577685267816254 6133069417353466) (.w4 1618565143265546 88456189493842514 95775814576836778 400479950102136734)) (.seq (.w4 204574787880947826 174450213821289330 196827246715147606 425110045653669354) (.w4 164421895855484094 310959658909249498 114915661926838222 215125955054997722))) (.seq (.seq (.w4 192181178641096566 428058944379622738 201749867608477866 320811154285597826) (.w4 100703486297973486 361064111654513418 88456219591906602 68893927950457670)) (.seq (.w4 192746014344940974 170049578410382174 374581657899047318 374854302538596386) (.seq (.w4 375844292346183854 192323638427456062 199779572779003782 1624590893389362) (.w4 245661922634441630 114950206387334486 0 0))))))))
def a3 : List (Nat × Nat) := [(1753,356564512939547344116270637067),(1239,1671331),(816,6021497964225156069352355631874875743612936209)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152922299900300481 114953363188421470 346566243316203693 201331134066917458) (.w4 135612257817034798 214987983311802558 47076704893337766 192183059852895558)) (.seq (.w4 197390342703355226 149265169706323342 114771471333398118 151935720256381854) (.w4 114951924577147718 386256130687577225 152920925608423038 169241461906539638))) (.seq (.seq (.w4 9370483022047226 97606819033587922 170656529421111718 190628977476308162) (.w4 425103607448016214 192753053589122238 88458066383934302 201753286346082750)) (.seq (.w4 314628445783790722 190500652565336286 1056216559552987 335730625086292262) (.w4 70405294860694 150102349139476654 200205182667657362 320811188643893746)))) (.seq (.seq (.seq (.w4 190500652565340910 361065705221040559 94366571213560514 160655934178003562) (.w4 160241087456542770 199786655180984818 151928818148254446 192042116282783018)) (.seq (.w4 408357319703729498 220855004224761734 418909225195744482 122094472140100054) (.w4 428065532909130590 134061402014648767 174447842879673682 88783234303466310))) (.seq (.seq (.w4 168686917200978525 192330725173436522 41875504185421142 168261913016991754) (.w4 87051145951293058 271418811292135278 34553138605394590 135613122230033310)) (.seq (.w4 418906012567147150 88034007100363150 8796258518895038 492583362822346) (.seq (.w4 125336979068749102 403014770996612626 174447842880065818 150109594854300486) (.w4 204566584413982866 201471858703406694 6124063186124955 167135416449837578)))))) (.seq (.seq (.seq (.seq (.w4 248757455791263630 373028902934745306 154049480039667682 184730415542766990) (.w4 68332261932471898 95918617888368662 123217773576916954 174449998957980110)) (.seq (.w4 135605580256974518 210239686763942574 502384480690345 214981613742523342) (.w4 168258082002897614 168819442830880386 201612596207628166 170936483950401367))) (.seq (.seq (.w4 376267694904775230 174449998946178610 335554403693303478 170227264400458850) (.w4 80017420128842 129271589980540814 205694120821201822 88738643713921214)) (.seq (.w4 134061346317998866 88033955599296858 154049480039665154 428065532909129102) (.seq (.w4 184864847872725162 137997056666572378 197249407799461782 123217773576916954) (.w4 174449998957980110 220892394127201974 161219696006336226 361064111710739218))))) (.seq (.seq (.seq (.w4 183597660640968858 197249407601939550 245662609649897754 182609590926650710) (.w4 335729302138028187 394003620371955906 258752613639852490 410747262595041986)) (.seq (.w4 197389247693525466 245662609649897754 204566494535953750 34281649573102915) (.w4 2751413185261186 316174208774509358 248757455723892622 119842328770451162))) (.seq (.seq (.w4 68331810952120230 44125869417638350 1197692781536582 145177279806767106) (.w4 88737080345038434 72414065953680610 134061346318000150 197390346992560474)) (.seq (.w4 192744691519663922 182753201748118926 199923759234879718 245661136549910070) (.seq (.w4 210165075438153046 46664723176685862 2753402607435778 126175713392529978) (.w4 289044940702030662 190641437418656153 418917669104686935 87054956458873418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 245657451324574150 88458066383940950 405829061218435227 429465370286428462) (.w4 408354467475169882 149265169919192882 425532412667396251 425110045713051198)) (.seq (.w4 169214357803314366 418917643340819886 409769908488311630 425110045653666218) (.w4 149257430411455678 161361627255975487 403014770859257406 39067792402385362))) (.seq (.seq (.w4 9782293014818367 227505485129782034 411870353555917406 425103452828929534) (.w4 245661011951824062 96903084469464406 405856583608898250 341077305188231449)) (.seq (.w4 47394511131846474 9078824277181605 252665391866250182 129414380544923626) (.w4 95633225787575574 192042116330232442 403014771037771098 408357319490866574)))) (.seq (.seq (.seq (.w4 173149574343625410 238484306245125442 354876618702131342 87339996226454586) (.w4 411029205986258302 173886374893392586 184724097604717758 408357319514461798)) (.seq (.w4 174457180334796594 1621180642037930 68331999123177626 412717351459695330) (.w4 411736238819714494 425525136924421578 170375264901206722 174597960787624022))) (.seq (.seq (.w4 190494008400093786 425110045653669354 174457180102929598 1623053247778986) (.w4 323628570344128666 116884595138563690 220898871913680734 410747515963514042)) (.seq (.w4 418908980357436138 403014771142373294 245662609649897754 149256687382113622) (.seq (.w4 405816713168357842 6124062914281559 149116035684443462 220898872141228990) (.w4 192183059870714562 197390342703355226 245662609649897754 428057209224244566)))))) (.seq (.seq (.seq (.seq (.w4 145323575134170551 370212065719816914 374573209772033254 70375537311778) (.w4 6122272027513082 9368064942352378 410754924844744782 192753053629486378)) (.seq (.w4 149820633508287326 201753432434081838 201331082574500994 193312450602044606) (.w4 123217782095683666 127019713202433642 416523585620742394 164311101415432402))) (.seq (.seq (.w4 122095653289793942 428065532909130590 204561988856123538 114777565876524646) (.w4 248757894021159319 22592213087884002 1059622278211606 168262965382676762)) (.seq (.w4 343188750066713830 169799816251386262 6275971569221638 197249407753191598) (.seq (.w4 122095653481295666 428065532909130590 152207643187942474 114776251630818866) (.w4 135323375116910627 129271620441676834 170929525875350430 216288122317082))))) (.seq (.seq (.seq (.w4 192464375814631386 158264006872608562 122095795030404030 100710736441580358) (.w4 77628555449142878 190633594795526038 149820380145718758 167273426481754075)) (.seq (.w4 150801097218398186 431017476787999406 361074050200177258 192042322435051770) (.w4 403014771038033242 174447842880065818 1631544639429446 114777565892384438))) (.seq (.seq (.w4 138000028903845851 192744691519663922 134064919734848910 417185046257144670) (.w4 107599026313171162 153906049369315546 124635443569431294 129269468359888230)) (.seq (.w4 310260927868506842 35958696982414130 351845874475106 46658091721490446) (.seq (.w4 338414773389296950 1200819570287942 122095653289791890 152212148867765086) (.w4 1152694 0 0 0))))))))
def a4 : List (Nat × Nat) := [(815,2693436321538213289995),(628,1153027618418991121),(630,529891535933513423904337109036),(243,2832537681064907219725523962598690214207815694),(2053,23386334585786438631458440362257965552993180942347),(38,9445467140991117041675),(2959,2576074017771276696377182210056200),(336,20770668210991322720226327785784836107),(1493,261362115723529841501938585875107671154713),(2883,9445660796883531079691),(21,9445467140994069831691),(2925,5192809418607979691680710262923276),(1637,348483541396058181393898131549488670711819),(8,862810864129571509840946379930166763063992518997264529239430662332427)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114777522926845985 408357319446827174 6124063200411683 151788815309017786) (.w4 74250714107023550 1200407234555318 197250623057365426 197108859132515670)) (.seq (.w4 245662609649898986 88458066642808150 201331134305861678 150096696690019518) (.w4 21745078351200291 383020508525826862 258748138093747542 192323642799099422))) (.seq (.seq (.w4 122095795023451610 135613032106759006 220860368875098854 68333202538303202) (.w4 152911283581822490 9368064889782446 170230056120287310 405816640121274402)) (.seq (.w4 190629093473058862 174447842844022246 150109594854300486 88981443525021842) (.w4 69175196509348846 373028945704979706 122094472230934662 245661132149821610)))) (.seq (.seq (.seq (.w4 96903084727799514 429465168414708418 418910333546205330 403014771234513498) (.w4 88494509046703006 33989072096533173 142220465401307366 336156157520454874)) (.seq (.w4 215264931401903602 185708787783633498 87340198096737370 93946626560430246) (.w4 68622511569837578 413422486116439622 161358229948935610 410043828814678722))) (.seq (.seq (.w4 154744714714485482 320820547591548546 190494210024603802 425103607448016210) (.w4 174447842844028094 150109594854300486 368382358289023131 175012403303090006)) (.seq (.w4 320818692053865314 403014771234510118 428056053827834138 64963181248620946) (.seq (.w4 174867521196468454 408359265098863458 150664182501420850 368426987301309146) (.w4 427631144019373941 417643429626319270 248624346312152622 117312296605523094)))))) (.seq (.seq (.seq (.seq (.w4 68611628088372666 134059164337375858 192323638504132790 154049480039667162) (.w4 408357319490866574 374445151003414714 168961451634240955 427458517811539762)) (.seq (.w4 175851777351692154 161642311956239242 154042994429207454 413140228435062662) (.w4 39055806608770006 158686846190556010 414268654904742378 126034340099205806))) (.seq (.seq (.w4 197390140773307790 428056053827834718 87621591682059526 88315478000217906) (.w4 408357319677118942 270536557362217114 293661892869302102 167694049588879722)) (.seq (.w4 27941010708037634 66089095273983662 425103444239123542 245662609649904830) (.w4 408359264983789446 205102550266091074 190491800530263054 122102070183007714)))) (.seq (.seq (.seq (.w4 428065532909130590 95213045001784611 69459227001031794 378518141523668658) (.w4 192182858237417158 197390342699160870 150664805075857286 158694469754884962)) (.seq (.w4 425110045713051006 110140039685713086 143768681095177186 112099503663550422) (.w4 428346994892804974 194857364275141646 37800967257664006 309416292476982114))) (.seq (.seq (.w4 122094472173786598 409769659422937950 428056054062853938 78746007111273734) (.w4 110869566480780146 143771202240979937 68612976683847638 197247543655345790)) (.seq (.w4 403014771038033370 150664805075857286 190497981157937938 424399160001498374) (.seq (.w4 199781797652271526 223703898062367239 351845880243150 338404723165430386) (.w4 252705793403331910 1900241743325702 320816037637853606 199782502037132850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 411871839646714958 192746014177826086 150109594636455310 409759901110700510) (.w4 245657451629185466 411915743078722902 128463449318560497 199786307596129001)) (.seq (.w4 403014771237785154 245657451629185502 418910332457430358 403014771234513498) (.w4 223703898062363663 351845880243150 338404723165430386 184730415689311558))) (.seq (.seq (.w4 320811162874221702 248725154255410470 197114232296511202 122095653481295666) (.w4 133775366076177222 253374044399932254 127023174724684670 192046166600527126)) (.seq (.w4 192752289337382238 428065532909129102 68332433704425142 197249407625668630) (.w4 321796282174844183 54404614899433838 1905597865338806 126042813168845874)))) (.seq (.seq (.seq (.w4 77628555607610106 223706904559028118 424403433268646618 158264440441995530) (.w4 197249407853335002 174449999154453318 424434893981164446 39483881487803113)) (.seq (.w4 323208914224350242 361064111715985766 428059090406936826 21462752591286682) (.w4 174456578892828158 401458317955994847 1064600049751318 19915151332419942))) (.seq (.seq (.w4 357115934474282 46942968206655502 335739605766702394 190634243116700894) (.w4 174456578892836030 9365152752931970 312231347085312610 1910532449829218)) (.seq (.w4 158546426525326894 164739043593495454 54404880268235238 76104708597682) (.seq (.w4 9367339027726946 164738068557791286 380074538927592166 252699806248674206) (.w4 88315478008474270 5429820144945594 192042116278064614 197390342703355226)))))) (.seq (.seq (.seq (.seq (.w4 428065532909137086 322464936763921246 38221139452954122 1900242030887522) (.w4 161219631348915758 88315477978845770 403007667157141946 184864336829027166)) (.seq (.w4 199780784055460766 147294565696216078 245670349072306290 150806778561932630) (.w4 72578510555610 40332081887646398 114776341719880266 174313221594349650))) (.seq (.seq (.w4 146441937378815618 201330614424769674 128429201036616606 5422913990104622) (.w4 322547601014730630 72410707194621821 395688583144476386 34551137179479426)) (.seq (.w4 88033955550925374 155026924168482190 190497981038924938 252700257167677110) (.seq (.w4 146442577304425190 5422901170213622 293133465948467078 414692340255621337) (.w4 41588179348161682 304521902225686882 379650793109263065 335734469082023278))))) (.seq (.seq (.seq (.w4 71457561846514 168256497051705806 150801084423932338 375991111836176958) (.w4 160792629873552958 174450140685607050 184724110446366890 201471858717824562)) (.seq (.w4 199780784055460766 170930200219163662 170789411191984218 428053236326540238) (.w4 427463882230668102 158272355950067978 88315477777912282 171075361714014650))) (.seq (.seq (.w4 320820946782065402 150101232350075918 5422862352322674 322548202461666118) (.w4 38070545050971817 174590190964642662 257488677581951390 88315477982391678)) (.seq (.w4 192183059884870074 197390342703355226 150101855318257458 147708463079559282) (.seq (.w4 408357319727055002 309378858768339130 428053236326150062 309449226518731590) (.w4 119840851231313249 6129122481080922 88360033807433730 0))))))))
def a5 : List (Nat × Nat) := [(1766,345768759652150410364261793125537912324106),(2617,343038857027022728999450997732035279446032),(833,113261241720876),(1829,2832537679070760962667298672362989434427400208),(840,2522156543581470883),(787,23386479559690860424404239409354405601364159299616),(2689,43939247767128395304233673471322907368938354761744),(912,927847088032866382),(1795,11678277704),(1589,27086184692867102936857030248299184153),(3015,42539494754760387324605570271941238816),(1335,2854777171116731740889547086396593829568684064),(38,17181204641),(2163,14245851562678046748590434980718283059847230777509276394899201069389250566),(2291,11678277793),(622,10940063889),(2198,10940063816),(627,29345410295738817880650056278205247347651901006104338265003353901220358221379710815944708)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134055414825691781 160655981161153622 192183059896406474 197108859132515666) (.w4 174447843075888618 5422316894105478 185010855583882054 309421158699177518)) (.seq (.w4 87618928801289510 383021625291738695 135601732149512898 416525101738824250) (.w4 192183059865600046 197390342703355226 174447843075895090 428053236326142122))) (.seq (.seq (.w4 201758616698166086 309421158714643586 87618928801289510 176415603671862855) (.w4 147285705170555390 408357319333449794 320813778671841158 169627782544040538)) (.seq (.w4 146442680409595066 428065532909125786 309417465155621050 383021676966611407) (.w4 258748138086142674 192323642799099662 122095795023451610 428053236326142814)))) (.seq (.seq (.seq (.w4 374436685912152902 410748173291430814 88633356825994190 220437057306857) (.w4 370211455631562814 70598568387910 34561883366564302 161641856577110062)) (.seq (.w4 88315477788660610 150109066312747442 147708488850149686 408357319727055002) (.w4 199779538686256078 201331086869468774 190497633273321054 150811048732954183))) (.seq (.seq (.w4 74244177277420606 192323642799103162 122095795023451610 201751787459646302) (.w4 135605064875841114 1628323219706702 5422913874498022 320823566782377862)) (.seq (.w4 87620513439097434 152914238536583603 151645810121839294 2751912256807122) (.seq (.w4 161214842384486986 190632851591861078 148130787239073258 245670349072306266) (.w4 87620513562045782 190497633273321006 168822909065662023 148132024174842442)))))) (.seq (.seq (.seq (.seq (.w4 200201751151313050 88037112492663710 411458509283199402 322505278576856646) (.w4 8099456021989811 70585648219294 2745572908542958 158123741613331150)) (.seq (.w4 411448712616546874 128568267687266730 201752826889577374 87620513549849738) (.w4 147286250614891470 150096696831578226 428065532909131046 271412492185211742))) (.seq (.seq (.w4 411310478743771558 214986428535214734 6122297647498398 66077443004760066) (.w4 122094472365289266 428065532909130590 184724110474285278 117309251544618586)) (.seq (.w4 2744877481792174 324932501813535646 145596382892859681 68611645296552774) (.w4 148974585062567706 415536254204580090 192744459334397810 151926284434476430)))) (.seq (.seq (.seq (.w4 168255247361450910 158123578261712514 408357319445909666 404278538532655966) (.w4 289010993038954686 74863552037038 39064568319120082 149818907187548886)) (.seq (.w4 245662609649897754 201752835433377110 117308834932659330 16267964031905670) (.w4 190497981019783246 416517065859051291 428065532909132182 201330614424768734))) (.seq (.seq (.w4 16258759937696670 38498370230784570 6544742189701546 124763798459722786) (.w4 340516446916117814 205973980810650950 127028625295871570 428056796874870850)) (.seq (.w4 117310840682774682 2744877481792174 245661136539820958 341055161561460054) (.seq (.w4 168679053224379414 68336960814524438 69176424838532958 197249407849926226) (.w4 122095653249422682 135606383567372442 245662609883606918 117317480671030614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 7678445908041835 46795225615761826 14044674240611638 354027237305686865) (.w4 14013625878259734 147286955067118258 304068486911828074 167138319621621602)) (.seq (.w4 214983568086991666 70555613988542 149546623082114030 324897394690961178) (.w4 168256677423284302 425103603151473926 122095653249428670 428065532909130590))) (.seq (.seq (.w4 201752835682013406 190497981054391426 361066958374408338 120545316058500586) (.w4 94366571213560514 148975233568410218 70555790153694 190641638969388014)) (.seq (.w4 403007667157145062 185011890519477646 201330614424770094 428058394569543826) (.w4 190497980869444046 125337752269532143 241016627559599618 93804415828035510)))) (.seq (.seq (.seq (.w4 148970680956684890 197249407678093278 122102069966214482 201753286643751750) (.w4 174448207911786074 320811188472983430 415538988907468070 5423717312304614)) (.seq (.w4 128435501740108299 46664723176696330 395683532268568578 418909770669305734) (.w4 354846469029172782 311386187823383610 383017124165783694 96901899334521290))) (.seq (.seq (.w4 409762211911379290 192183060048456686 197390342703355226 174447843075895090) (.w4 151939182202919750 324933489777389186 367541235885214649 69736617731761630)) (.seq (.w4 176003832274682938 9359517958478998 428624707589443050 131523398766105074) (.seq (.w4 106190783842945154 68330144776259870 93804403261115970 219774032801901106) (.w4 192042120485867234 197108859132646746 122094472365289266 428065532909130590)))))) (.seq (.seq (.seq (.seq (.w4 199789648832037018 324903918806180766 117316411224132339 197253505210714866) (.w4 197108859132515670 428065532909131242 248587505203483486 249038810656221722)) (.seq (.w4 241017164706557842 93804402943133598 197255017047988326 196827246716589398) (.w4 122094472173786594 411446212943354694 425102739810355906 428523530975390910))) (.seq (.seq (.w4 428479838493421373 428065627319894458 418910333304902494 324904790903034446) (.w4 220889599079001919 126034915901779482 15564568630210478 168967911232311786)) (.seq (.w4 425107498662826730 122095653249428670 428065532909130590 242254318227488922) (.seq (.w4 236100204250860434 190491791941770354 403014771014571490 413000149295467411) (.w4 69176437754113674 103094455929342866 110834339177891742 133782289566084662))))) (.seq (.seq (.seq (.w4 425103396932882522 5422119329279166 192182364144478878 192323793319566150) (.w4 428056053871351270 66087330027703375 410754074450920534 170368594594436570)) (.seq (.w4 197115314518044290 197390346994134918 425215484026105650 122095588912073870) (.w4 428065532909130590 236100203476385946 68331175294737522 404562737281831118))) (.seq (.seq (.w4 174879306688169046 37801023092231246 150523380390629866 410754074450924110) (.w4 192182364144477202 408357319718540010 197249459401463266 426270966890960362)) (.seq (.w4 129693184364975813 91130296175626134 408357319511971110 172232825362132786) (.seq (.w4 403014771241594089 129420869456211846 275077406091056546 147285864306907842) (.w4 120123095069693226 417818269380708254 0 0))))))))
def a6 : List (Nat × Nat) := [(38,1335457),(99,56329241122861173156487846925445562382),(2690,981898529160020014),(2308,89620801396780),(3028,6014350222537177702432),(1223,1914143102270152849),(2874,8600145278789122076801065663332383),(2968,2821372337204592244824626540743063751906959436)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 245662609649905249 425097749332176214 194860700587371710 118012827320654962) (.w4 129834299474511798 146444913754836562 417784571056427886 416233215740285726)) (.seq (.w4 122095584783437314 410754074441875610 192182364144477202 418917433124393706) (.w4 428059086314740550 426264691731535194 172229518200084925 175011535809487641))) (.seq (.seq (.w4 398500558522356510 167694663950074650 145602387265133682 69174595164638490) (.w4 97747999021928046 15978547517133666 417784571067041794 68613878637201698)) (.seq (.w4 15556416760786486 5422119339372370 196831292779473566 418910333326529374) (.w4 428059086314740550 425103607452603738 247631546263645374 245662609649897538)))) (.seq (.seq (.seq (.w4 398533548405108054 271274058007380349 415811269437489566 361213842891800582) (.w4 175008636641940254 167689570306829374 76774617321246862 205129555869632422)) (.seq (.w4 83957731192285778 416236458371657262 158685368625999458 15551924122358250) (.w4 174590968377454418 410746914935343834 192183059899421418 197108859132515622))) (.seq (.seq (.w4 192752289337382378 408357319490866574 324905275843489670 63551546804965967) (.w4 338415396115776902 199927410146880702 170403555652080770 231865649924867237)) (.seq (.w4 167975434385695358 15978556382447766 76915354659923790 378948806495242158) (.seq (.w4 123080132767066574 37930769677093154 417791936712345502 190633500087486466) (.w4 174447842880067050 409898100571446086 428062986147269338 151931150419824194)))))) (.seq (.seq (.seq (.seq (.w4 403014771235816534 292101599885693675 12455854041670546 54395041626915474) (.w4 357554505195520626 154750676066054010 199923243820322998 37788490253669942)) (.seq (.w4 64963374623719478 403012176902302830 199923239525625174 164883758288797750) (.w4 81313767331110 315751622532601058 378523007768003354 51309717639729294))) (.seq (.seq (.w4 184723977530708218 15552684460944770 153896501507327026 128435493077328534) (.w4 133771148420911326 77199213367070094 175855986493426938 409762396554995638)) (.seq (.w4 190497981242224434 428058102572983314 20172859400461126 64246678496805462) (.w4 62136883408477726 64821044790237894 39059379643547862 310686266172999090)))) (.seq (.seq (.seq (.w4 7107623285760110 378518038667132930 185005452277132002 200064440870180454) (.w4 15564001743279674 153900938208543794 27941092371276438 66503825793028774)) (.seq (.w4 410742525504203886 245661011949850178 357689693341298006 425110088533217778) (.w4 174449930353454270 324897523608530822 46656459914652783 403012043866708182))) (.seq (.seq (.w4 199923239525625174 164883758288797750 126042632696337702 9369958798792918) (.w4 245662485132673466 199786779814866262 409763010738332574 413949338132098866)) (.seq (.w4 69184207358731458 135472483489093834 170368100647115646 190492110029130458) (.seq (.w4 403014771038033370 245662609649897754 151926284434484566 170402945766466578) (.w4 192183060103376281 197390342703355226 174457180339772230 371594788508869650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120405145603878422 133780343949690798 242002240981504090 174447842705610086) (.w4 403014771234511686 61859315741994886 183878435586386978 150524763482170066)) (.seq (.w4 190497980887403814 135320836713153198 335730715138655842 54401144731406618) (.w4 152921608562479866 68613333364314702 171070886129503842 378658037206429174))) (.seq (.seq (.w4 174447843090698986 5430855378087814 169806396493046403 90425887464423878) (.w4 75654128943698322 167272438529860198 150801071451737918 68612603046863490)) (.seq (.w4 69176429115674462 170930148907748946 60733446884104626 125336979068354562) (.w4 192047858612768274 192744691328161118 408357319490866574 201470308053233542)))) (.seq (.seq (.seq (.w4 409909361754052194 164886751963976254 66084318094664722 415250187899806311) (.w4 170930174415416550 403006370159731302 5431456558421350 413984336753273234)) (.seq (.w4 118440082188873346 245662609652912874 50034129488129366 152921526786261002) (.w4 357691152502329934 75651307005608202 164883758288802042 418917767888966950))) (.seq (.seq (.w4 410333097770590850 206255696472637882 133780343950743266 122095786367324250) (.w4 5431456825023302 164323527095816374 324897523812609526 75657418793225822)) (.seq (.w4 170368749228331870 150812736493104699 149116984753064046 408357319442105294) (.seq (.w4 200062976119353222 68330384947614002 37934772685973526 427635765434976086) (.w4 75657882973836026 204567821454218802 190497981050721002 164323527095820930)))))) (.seq (.seq (.seq (.seq (.w4 324897523812609526 61010977913017182 27945872794780242 292665967275217626) (.w4 378936733236138386 427635765485307906 82414506251978582 123218005447870374)) (.seq (.w4 361073517911017366 374441573240997990 204574573123808642 184724054766195434) (.w4 197249407765779022 122095653289792806 428065532909130590 109961079173480602))) (.seq (.seq (.w4 80856107543501858 432142706686234198 263251793525938834 127156486264526118) (.w4 73541198327654962 100700230642501570 427916282682346562 123077027478177710)) (.seq (.w4 253263353209891278 122094326349500518 403014771156783270 408357319727060582) (.w4 361064111711655402 128428977698444126 76108433480685102 378799126837659753)))) (.seq (.seq (.seq (.w4 193586616523758582 120966501979723154 129421179454949670 417077632062392446) (.w4 197249407799470542 192752289337382378 5431456607178126 127162563651899558)) (.seq (.w4 73539892858788678 252700257167680530 189937971963203806 313633838582530078) (.w4 63120890508804422 4856179994723726 361651340247082 22027077091786766))) (.seq (.seq (.w4 338410675990496566 76073279054751046 380063831580673078 192323638497972370) (.w4 122095653481295666 418905299844535134 184864328243417254 320817214483273266)) (.seq (.w4 199780783996474662 408357319469898766 151369784054096914 192044358110483162) (.seq (.w4 171068433965061470 192747032040381150 425098101270580738 197392056305790142) (.w4 236936773718446382 152922299900300894 410227125040000402 0))))))))
def a7 : List (Nat × Nat) := [(2968,1139523966362427537),(1223,172884213185769426087424872903345839669289),(2831,2161868023636017315),(2541,3164370372721264453076235753594891),(1644,631425892784979839950047699102),(2201,114852638899393277291143213),(2308,10940039233),(540,76170370199853730462441532),(34,6420201104113167507489),(2914,9057053682529001815314265434500400468256819785955424087436997027544915106711658512912716176394561832552014897158)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 320812262385986953 5987453099119910 158259471195510058 122089919673336302) (.w4 128426839025849182 245661922576766510 17429048456719702 17385711970102313)) (.seq (.w4 68894249825672110 152916501981498798 310541818956159710 37937044928534942) (.w4 192752289337382378 154741034201582990 190497981053343286 252700257167677110))) (.seq (.seq (.w4 160796430889717982 418905282614723042 310577776420395846 167267537885927373) (.w4 98169580165206774 109146653262418022 241305829153510114 168255758352588886)) (.seq (.w4 16959050032685690 403007821601646994 408357319490866574 204571854646620038) (.w4 151933830479416898 339530369785036939 75559353389122 6130969403009406)))) (.seq (.seq (.seq (.w4 197395801623695834 201331134230498702 4861686260638622 168263266236698338) (.w4 403014259981889154 128428827359522694 192040939513386542 174446326659721663)) (.seq (.w4 361065705221032411 94366571213560514 197249407550032490 245669584742192466) (.w4 428058394569551190 48908775077353615 136731682228345378 291825803088827098))) (.seq (.seq (.w4 90849998084318006 245237158753142722 171076224689705698 354876618625719006) (.w4 192181672509375614 122095653501867498 184864328238956698 324896372557551154)) (.seq (.w4 28785921062142090 204564647451099182 380073014241469342 428065369851894598) (.seq (.w4 193590344613959002 168263141474375822 252700257167683202 170751002376343774) (.w4 169806443634426826 68331334144560978 190639947069467078 199923239537153510)))))) (.seq (.seq (.seq (.seq (.w4 170082133154008802 201331134143202626 242003331821274246 38080320575049870) (.w4 88739893409677450 374437901306369718 192745850964617778 150806968494784666)) (.seq (.w4 199780784034752958 174447842842057742 403014771234511686 63237903781801862) (.w4 59463528046208418 395825459512943334 396681343360237570 66087836599528970))) (.seq (.seq (.w4 149118754268062638 40744664998025630 160792630044071314 374443561914927578) (.w4 192323638477138482 192744691519663922 5431456607178126 184722675922579074)) (.seq (.w4 320817210188174470 128426838817707302 245661922576766510 376015532992310614) (.w4 184444392110228981 30897090839908454 1909776557089046 251998541276188834)))) (.seq (.seq (.seq (.w4 242003332059039574 50041095958628394 24138126432469354 492591952757286) (.w4 47078122246964746 152915106079122834 192752289337382374 5431456607178126)) (.seq (.w4 184864328243424898 190497981053212210 252700257167674910 324904953944674526) (.w4 375981357775126666 271694587088247803 251992794678763634 320811253232501814))) (.seq (.seq (.w4 190495902289040954 138558403416265006 72141082032148074 408357319490866574) (.w4 429922397371314054 68330561084926477 190631266658224030 378768693839200410)) (.seq (.w4 68613092620175774 194434769752893730 206967595876554990 190494008373876466) (.seq (.w4 122094472365289266 383866054441631898 245663150864537050 197249459186380118) (.w4 73407663411369450 174597586899218363 398502070333542566 396954782569664102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68893927658950874 429888604754611478 245662609719503518 197390346998590806) (.w4 192330076872316198 428056053866507906 174620187155826726 395407091013849885)) (.seq (.w4 253262438388405102 109850241921131314 240175745933052110 249178633238162494) (.w4 129693381742233706 110553542749784742 68611628023352114 205137591753444622))) (.seq (.seq (.w4 429888604680293910 149263821015156774 197248183432850842 196827246715147606) (.w4 403014771038033378 245662609649898854 151926284434484566 4860165967392386)) (.seq (.w4 73407044954262235 192183059884878494 197108859132515666 428065532909131242) (.w4 252942691850851166 248474147019491734 428056504890231466 324905275843482462)))) (.seq (.seq (.seq (.w4 173178658433833879 230746166781221782 38070008145192806 411036391242535410) (.w4 374437411779973834 320817248844584494 4858426271412142 169277827501728786)) (.seq (.w4 36813214874011325 169382714910908866 147708626255940746 409483494201299670) (.w4 258748138062817658 429470236251852318 154741016714086438 192323591254775270))) (.seq (.seq (.w4 122095795023451610 428065532909130590 4900543042486426 409488257369051857) (.w4 197251486296517278 197108859132515670 428065532909131242 324905275843482462)) (.seq (.w4 199782200234573962 174913812688343942 261290724293283813 248479609971743410) (.seq (.w4 149968577996461354 96339198221158690 119841581363431838 133774931967810242) (.w4 118014644082249046 382888988017756078 126043123251875242 122095795142464870)))))) (.seq (.seq (.seq (.seq (.w4 428053219171962970 5423717293955910 425103396906538466 227513764823149758) (.w4 74533056511290042 429895193274813702 118012466543400354 129834282294642582)) (.seq (.w4 82264818249182726 147294483993528942 190631910994939390 197390342698898726) (.w4 122095653481295666 428065532909130590 4865358419919002 73544840629488347))) (.seq (.seq (.w4 68621570947747982 197396626181787234 335730715138654394 129410206085615866) (.w4 5428308370855958 4868227477605886 408357319727058318 128428977698444126)) (.seq (.w4 97749897418053166 415669037642064531 314764300106532866 311389078341747786) (.w4 338404723122308094 223847641869526342 124775828887250966 129552807317407638)))) (.seq (.seq (.seq (.w4 147285864049874966 170931776612404734 324892640135683086 197249407604698754) (.w4 403014771038033190 174447842880065818 5431456825023302 150812272705842819)) (.seq (.w4 113933557487705858 85361850231620102 80997034104398238 5423717093150882) (.w4 190497981054391910 6557356488724646 352412847898638 314623322012976438))) (.seq (.seq (.w4 279341192089644674 336163978609756041 174308651719001190 279301485234950886) (.w4 51863755239654842 492591946860002 335730715181909298 78753643681878266)) (.seq (.w4 124767341914163614 120404578525055314 69457517537331222 69177172265076638) (.seq (.w4 129552824554688094 242007472494943434 190632774257675994 154049480039667174) (.w4 428058394558403942 72872471926603930 0 0))))))))
def a8 : List (Nat × Nat) := [(630,64684025382508962878398508),(1571,7637744775168867270700),(1242,138552290861180),(2976,1335361),(517,6985325642788314763162640265135694466403293627691937237209197910478274577)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200064440870307861 149962036967711470 374444549845749278 151654979854305303) (.w4 94234767392968954 415249908679247766 221169261631577306 169525741551555066)) (.seq (.w4 22167363762333226 192323638504133930 5423717027353958 200064440870311042) (.w4 148132020025238430 245670349457396566 346571005603196246 129408307571261442))) (.seq (.seq (.w4 169520390183656906 173462345621248826 259312952070053082 170930994632265842) (.w4 174447842880063510 320817214302007174 149961607470981870 374444549845749278)) (.seq (.w4 150802634799351831 6130269103919502 1629057488453634 201331133932965054) (.w4 314628445945004114 190500652565343874 26818783286303963 201747277846221270)))) (.seq (.seq (.seq (.w4 201331086869599366 245670070187402142 259918383558110550 28080653226545809) (.w4 192752289337381054 279341513988445022 98873190155885605 288584223529960366)) (.seq (.w4 78041353371194078 214977018268817998 169808071395192214 259876992937562586) (.w4 372191641801396382 201751890774395990 201471858717824566 374437901306369634))) (.seq (.seq (.w4 376267604438748750 418914735661061682 68894250061730006 204567821632867758) (.w4 125338456637774766 174457180073170966 197396789494743194 65662126914638034)) (.seq (.w4 63550206919381842 75207031456098 114771471468659158 174308299215807406) (.seq (.w4 378799577835311846 86064223348796414 394702046400284582 376554633047514030) (.w4 153055843435615634 116041845283166230 192752289125307690 184864328271596942)))))) (.seq (.seq (.seq (.seq (.w4 314628445782611506 149962036754984578 135321317843347858 245661166432230602) (.w4 151516969520016726 168819219540126719 1628971661468978 161215478022733906)) (.seq (.w4 338415963209929562 125334827387659254 124634064905638138 190641020521351562) (.w4 192745859554285030 418914735787806094 135330521953801510 245661166432230602))) (.seq (.seq (.w4 396294646142020950 174308531161343529 245243133106655974 129410214402919374) (.w4 396255287096708706 314628445709997414 149962036754984578 5426306904959378)) (.seq (.w4 174456578892828190 279587382976556934 129410214402920406 197390347012476514) (.w4 127169384034536846 341048590479334214 172760186878100522 314628445754823514)))) (.seq (.seq (.seq (.w4 190500652565343874 167414735130504443 234684363920049118 365003442761047210) (.w4 22453739382318026 199927409943978910 314624296844203138 258230568836345474)) (.seq (.w4 114778008101523861 39618825040237334 2889694803991722 245670070187402142) (.w4 115447805192121686 345163545793338442 114771471203500502 173603782934338882))) (.seq (.seq (.w4 268323900824949246 403014770856886910 5431456607178126 245670070187402142) (.w4 280532879032921430 336580289881506262 341078370365149918 321374744003150890)) (.seq (.w4 258188143079002586 30473224657382650 35958817017628478 6544900970710498) (.seq (.w4 69456735912398686 69172490559356946 47078122270428782 338409911829205150) (.w4 152915105973871942 124627394929303306 197390346992552330 184724050286155110))))))) (.seq (.seq (.seq (.seq (.seq (.w4 320817210188174470 149961607470981870 259312952103211286 408357319446823066) (.w4 51620196569518942 65654701918333105 168256849506141226 170086161835823862)) (.seq (.w4 199923243820323582 418914735787808310 154746682065230662 65654959929594591) (.w4 169382710615802922 197244266711159254 321378777153348510 184864796422772274))) (.seq (.seq (.w4 408357319718544110 168674535096494259 418914735787813042 366591786412088134) (.w4 169663988195857221 373313921109403826 78887994451500062 302799311314815178)) (.seq (.w4 82413359691017038 68893390779387058 376555195445217182 153055843435615634) (.w4 129412361942931478 51582374776212270 259312952274786186 192464375986197802)))) (.seq (.seq (.seq (.w4 122095653481289194 314618820973237086 127160897207217794 154752295587486534) (.w4 345169420462557206 314628445597795370 190500652565343874 72222297990739)) (.seq (.w4 98174759896027802 241297131903323166 39622755106755046 197248862023001754) (.w4 204567263335099582 190497980869579602 200063977027871662 245670070187398278))) (.seq (.seq (.w4 152921525770497366 151785383684932910 26818783286205190 149823944946287202) (.w4 5431456607178126 174309622250542650 320822531624992850 408357319718544110)) (.seq (.w4 376233920106665254 265086242695612694 317161149315616558 68330913257294358) (.seq (.w4 192323638499416890 192752289337382378 127162563469053326 199927409928638766) (.w4 63548617618297986 221174870703280794 201753333513392318 70555825148606)))))) (.seq (.seq (.seq (.seq (.w4 243410405997094522 155026851153906718 2889694935320598 314630082156241822) (.w4 428065163451110118 174456901166897990 100418309012100479 171357570881620598)) (.seq (.w4 298868325237592350 112243397616409418 150801050004952446 60736414585787070) (.w4 1629057473118382 2888449485115878 147709188954198866 396251129508859970))) (.seq (.seq (.w4 192464384577570838 201331134090391430 314628445784053342 190500652565343874) (.w4 60695265921274022 37373794261206838 174027017670824730 151788815122764630)) (.seq (.w4 155026838244231886 168826306272889474 135611971402404698 197248188040289466) (.w4 197108859132515670 428058394558404074 418914735787802778 408357319446828326)))) (.seq (.seq (.seq (.w4 61152231858805947 33566486069581838 56658247601193714 123086424894154130) (.w4 167551001603278750 151788806587876282 192752289337382378 199777030239096206)) (.seq (.w4 155026898375873670 347697237191758674 146442676087886678 314628445779996550) (.w4 418910947708181318 139966574161336487 78051712753797046 223566613442269978))) (.seq (.seq (.w4 245237158737031042 174032515228965030 146441864364102490 192746009843667034) (.w4 190497980871937422 149255987043440310 72843248940290790 245670070187400378)) (.seq (.w4 174457180334796118 312056972619355482 161220065020290386 197396295640484118) (.seq (.w4 184718118985078118 320817210188174470 352941224695078 314623322012976438) (.w4 392212657750617730 390066724433235109 295061257703729630 389907570))))))))
def a9 : List (Nat × Nat) := [(1506,633902076201751590238946582685),(2452,30907857244286573613797933077776965646),(775,41210266803545544106208980376589033489),(1729,5152244604539127642618133719679006),(517,7637735762471785988238),(1838,932341341073170574),(238,316951037916270973700706508841),(1577,9482558804573631537294),(2786,49147609111714839800442947246357885454531466485805),(2974,137306923949175178679040428384771074479655078663774529153633074264914049371520937566414166362014698082337840836100112)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 26118772406162201 86626327160750094 68338296556162234 152916600479747322) (.w4 135323061577256542 385839738205711950 170227143999035558 5422119581717994)) (.seq (.w4 204567752861488742 380066142234808486 418914735730001942 428065369851894598) (.w4 222054432914608990 413283363585068077 192046020603489034 5424275443225950))) (.seq (.seq (.w4 149255132443512946 428065532909129102 312062620463731550 184722852032488786) (.w4 320817210188174470 408357319718544110 196551805065860390 295061043043708210)) (.seq (.w4 148137981239172198 122094326144893082 493378088152966 46935963137410362) (.w4 152921608367842630 245670070187402142 338658587005103446 168678782812094742)))) (.seq (.seq (.seq (.w4 200064440870311042 245670070187402142 312055095717211478 295061390789387602) (.w4 199923243820323282 255796198622828086 5422914114095874 428056796855866858)) (.seq (.w4 46935963137413982 418914735631443270 160550918048914246 173610461833539497) (.w4 403006696473694718 190497981053080706 385834850368819366 149258130097508466))) (.seq (.seq (.w4 12742066706779534 335730710843556370 245670070187397370 336161014102469974) (.w4 171071551879058146 367681320554271186 360483081096402 86625356582035742)) (.seq (.w4 110553684541115634 69174595201869126 152915827502024606 129552820259458678) (.seq (.w4 100983165966552838 75789278593091766 432006448880491834 99151663292161226) (.w4 380068362883108978 127164217094246546 197390196670009510 122094472365289266)))))) (.seq (.seq (.seq (.seq (.w4 201747355312264030 200064440870311042 245670070187402142 258787299625741654) (.w4 170085887112716965 137157321997749458 75790696040829402 69455048108875790)) (.seq (.w4 129971081305198430 415249895773636526 152915148832843078 70161398311627214) (.w4 383870302116972454 192323642799100050 425103607452472794 122095653249428670))) (.seq (.seq (.w4 184864328104350558 314628445782611506 148132449406365314 70205284393627526) (.w4 167271132835155149 158263907739182490 39758652158577906 69454150568452066)) (.seq (.w4 129971085681562338 259312758676066062 152915148832843078 5423717027353898) (.w4 199923243820324454 190497981054391862 271706784550952122 314624764874664338)))) (.seq (.seq (.seq (.w4 72879296672378498 126176173085888985 122097684745621262 201747355312264030) (.w4 314628445783790722 190500652565343874 44130798836882618 10354463943763722)) (.seq (.w4 164316208282020842 222019678207548538 115478629062611158 184999593913028890) (.w4 190497981053211782 271706784550952122 376267784774298002 418914735661061682))) (.seq (.seq (.w4 204567821662493510 137997056662902250 174446339798271894 158231950118819114) (.w4 137294434502257054 425103401302436202 174447842844028094 428057591463224222)) (.seq (.w4 418914735675481642 137997117064682310 126035053204908395 373028649430093314) (.seq (.w4 418905299559586938 245670349205216442 70169064845815126 68331999921769698) (.w4 190634251657095190 409058523444254182 72839477942225622 314623979009814406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204574401400876674 72868975985892538 335729465363203373 97606462898511842) (.w4 201331134326575294 314624765158039082 256541718976081538 335729465363203373)) (.seq (.w4 201331134277689314 314624765158039082 287222491437543042 129974938230918737) (.w4 116603094373705750 122095790722452706 428065532909130590 104784163956424858))) (.seq (.seq (.w4 374863064262574878 190497981044429374 314624765158039082 373072359334293122) (.w4 288593603809716869 197245731039026298 197108859132515670 5423717027354090)) (.seq (.w4 148138690057416322 70205284393627526 192183059872164485 197390342703355226) (.w4 408357319490866574 37514070865981318 170930586956403426 372328462533863762)))) (.seq (.seq (.seq (.w4 192323638473462446 174457180334796594 418914735787802778 164352015645481798) (.w4 197246568616110725 197108859132515670 245662609649898986 241974617080802646)) (.seq (.w4 70169193713962474 192752289337381438 408357319490866574 383024970861457286) (.w4 151790009333879359 288585744000684870 9366565874509282 288728891009208122))) (.seq (.seq (.w4 374435113644399814 131804881946486594 500877004048522 415247396213032878) (.w4 152915106079120094 154049480039666986 5423717027353958 320817210174149770)) (.seq (.w4 258751685969650414 245670349205220714 374399045665238358 271836561474134022) (.seq (.w4 415538925708185006 192753053629482954 314624300957897566 204574401400876674) (.w4 239713269309185210 39628097877905566 271693809458152570 288452909464879866)))))) (.seq (.seq (.seq (.seq (.w4 384146734773898194 192746014344948166 184724110307038046 200205182667658374) (.w4 428057591476328026 418914735787803234 154887419553585990 320811193002660607)) (.seq (.w4 408357319718544110 429324730368365862 340101978236588490 151788845226463434) (.w4 283102264764739506 288727503764918074 374435113644399814 124768136483118538))) (.seq (.seq (.w4 26107192801823010 68611645145678390 70300722755866462 129552824433836042) (.w4 47078122279208878 335739606107229778 171071083695902186 425098238625124658)) (.seq (.w4 122095653249428670 199923239358370654 314628445782742582 409061406379552386) (.seq (.w4 408357319727059058 308252426138233478 153901621099955322 259316207534670462) (.w4 126737933245031826 271838219352871162 288444508341602214 192323638459443762))))) (.seq (.seq (.seq (.w4 154049480039667178 5423717027353958 418914735787807882 148134102981874982) (.w4 164323479731253126 151654978755069898 113505096056769750 286616063647748794)) (.seq (.w4 192042167788311182 122102070183007714 200064440870305946 125331460390588530) (.w4 430591012417770334 201753003094382170 418914735661066642 429574746987502406))) (.seq (.seq (.w4 425108946140211538 142641252013255870 125330669838600094 174447842838515218) (.w4 5430855378087814 150804833981992747 40332429630055370 83953410182025786)) (.seq (.w4 19915151368063138 131804882008999862 129971085594004002 22449358181437026) (.seq (.w4 259321494715827514 126737933245031826 174447842880065786 200205182653628570) (.w4 127245498 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1838,113810393522318),(2040,734165907320184863),(2906,246857542000803),(517,932341891634323598),(2721,932351237483159694),(1167,932351236677681198),(1906,1225068711996923921),(498,932351236677681197),(2190,932351236677705870),(970,12368792276243682149008801992256736482126340121421138887322513841357701131)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 428057591666773801 374432175881529990 314628445749322298 190500652565343874) (.w4 215403627686498610 245663155175886338 90678874810035542 245525690475949670)) (.seq (.w4 425103444239127182 148126371963940030 82414261508452230 197395818718103462) (.w4 245556635675596134 418201930067939725 245521133338827494 296470565242213782))) (.seq (.seq (.w4 286615831493023458 122094472365289266 93814599269810330 129411906641004878) (.w4 361064111710736022 376261990981768490 204567263115941426 201326208001447402)) (.seq (.w4 184724110479401886 408357319718544110 169520308601659347 60740847144473266) (.w4 78110800418530 126181399807331922 160656943402385858 98448890633989742)))) (.seq (.seq (.seq (.w4 10357346113491134 122102070183003258 201330618719731866 320811193151459442) (.w4 184724054817838374 408357319718544110 100703696800388454 68332261934304862)) (.seq (.w4 197249407625668630 296469809320201879 131383455550740458 68330913312739154) (.w4 197249407590410262 122094472169067858 148134102796407646 383029536635432838))) (.seq (.seq (.w4 308296895068181054 221174892378100287 425102593810696942 174447842880072894) (.w4 5431456825023302 165477116373441722 162064515718257509 221174892378133398)) (.seq (.w4 425108946140211538 174447842880072894 314628445601345414 190500652565343874) (.seq (.w4 164320426129426378 135327007611261534 428065532909129242 165409647745635166) (.w4 164318931290098414 408357319466354634 146445269102604166 259357070190123846)))))) (.seq (.seq (.seq (.seq (.w4 170226912065162429 190497980934719962 374439984220149430 314620796416764466) (.w4 403014259981889154 192042172096130950 36100958936273471 321384682838104590)) (.seq (.w4 241299738968133846 429043836207177814 40334431181148646 96900756630868634) (.w4 374444158927966398 192323638477662770 428058394558409918 184864328287196298))) (.seq (.seq (.w4 320817248843011634 190500652565340910 174311275778873014 395590679430241482) (.w4 124345533187300681 250303708311005206 190494210063150366 174447843075895090)) (.seq (.w4 5431456825023302 56657165616648338 371489363032736038 185007724349825950) (.w4 408357319718544110 19492920989549690 51298821238489822 56657093612611206)))) (.seq (.seq (.seq (.w4 25580269203035270 347001164630533861 26106810532954126 25551016018510570) (.w4 184723771008286774 185007724358735410 314628445616276602 190500652565343874)) (.seq (.w4 72132526563295951 418202217744630270 21472708323770894 170227105577501818) (.w4 287179400159365886 192323642799100094 428059094707934682 184864336694285150))) (.seq (.seq (.w4 408357319621419934 174311275778872614 395555495058152650 72132526563302347) (.w4 5423717063787006 18519742543374738 174304610148745218 320811759860653258)) (.seq (.w4 170230288263484710 314624301185959958 70162665584663366 251818347107261626) (.seq (.w4 90568441761435438 120689751732458898 68330161940531750 76493172184647606) (.w4 69740117803206798 158545894089496786 124341628958212814 190639169716289538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 197390188080207334 174447842880072894 150524385240625030 21470380613764218) (.w4 353614366430667678 258750899772792366 395555173099053806 70165276612301542)) (.seq (.w4 136730405513571970 90568441491430390 120689751732457066 69456035774401062) (.w4 69737777045899402 192183059923409106 428058394558403922 271845250212364442))) (.seq (.seq (.w4 314626551669134474 26534130093857606 250303845844067650 335625866786712554) (.w4 19914803703129033 350367409632641034 200205182653506886 297203621876008522)) (.seq (.w4 14574750328356901 358115608315364582 190629213606848830 21463697654619694) (.w4 245670070187402142 161190946356276566 158553182696310786 271845250212373826)))) (.seq (.seq (.seq (.w4 395550349689819878 70162665445856090 314624301115317434 258793518789766786) (.w4 81421952359404333 68613191690820406 56654001077034650 197390347165443474)) (.seq (.w4 184718119002124166 206255339893102130 21466317653350110 408357319621419934) (.w4 161226219738699046 236618569288199810 403014770969742942 245662609649898854))) (.seq (.seq (.w4 236685436796480854 61010493661056341 361066693170234678 161218643569608598) (.w4 197249407625664230 245670070187403074 120162527119617366 39477176903606437)) (.seq (.w4 397518351042545374 150663147201305010 124629331800695710 46937814268323218) (.seq (.w4 68339069477528902 206255709187283526 197249407625665722 408357319718544110) (.w4 15840746811396262 120124641431726482 197108859132515670 6408106636678634)))))) (.seq (.seq (.seq (.seq (.w4 152921526786262726 126178380361705494 258752166755111398 314624674792543070) (.w4 120167092759768706 73540532678502801 6407221628176446 152921526786262726)) (.seq (.w4 126178380361705494 258752166755111398 314624674792543070 120167092759768706) (.w4 161218458748261053 408357319718544110 46664722072442550 6133099482124538))) (.seq (.seq (.w4 16543876874700694 221180389849634194 197249407620426290 428065369650697554) (.w4 314624799356949342 149123830988877442 120124009955006182 149252611064900423)) (.seq (.w4 321768563699160678 187956082115151370 15279546033836098 170227019444988222) (.seq (.w4 245105763088795690 6122460865954466 389782947279601666 192183059857739938) (.w4 197390342703355226 320816746307989382 408357319718544110 149541477813785894))))) (.seq (.seq (.seq (.w4 38219799756049751 15275336939934942 73540532582033726 23721746822146718) (.w4 343188423336591534 196827246716720614 174457180143293922 245670070187402142)) (.seq (.w4 258750423036538198 149818722249281690 170222496931293503 168826215931652498) (.w4 403007667157150014 314628445758762886 190500652565343874 146445887858511190))) (.seq (.seq (.w4 291264352038103422 429042324561538478 192323638497841854 428056797092189674) (.w4 74667523447661294 68339069467823574 371481520516438598 149546043453943426)) (.seq (.w4 190634251830236902 271693894211966438 201331086871177618 408357319718544110) (.seq (.w4 39477177134919587 154893737387299630 205975127745036442 149253538772749782) (.w4 192183047218467558 197390196889818594 74674330848793162 271286458))))))))
def a11 : List (Nat × Nat) := [(933,296760621644385180746274640252096267673617),(181,130216691611452539451033735508345422023963613790846988),(2111,3367649382608821098245784264299393884572819470),(1838,13892870286),(1681,2432065859336036504),(1741,82209649089047679704612876),(853,932350687794454553),(2639,932350686920941593),(530,932350686921064473),(3048,10035762942005316263950),(2069,66897959080209261847490052914020667194446507295439443946855465407069608742641016001208334)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 335730715138662485 236652172212375802 149544918093860354 197249407625664230) (.w4 150812680849138414 418913030525881686 40323019478048855 170227019696247642)) (.seq (.w4 74674331137804330 492780949538274 152921527057712442 126178380361705494) (.w4 120124048714699238 192183059923407002 197390342703355226 320816746307989382))) (.seq (.seq (.w4 408357319718544110 258752166754719014 415250140627373399 69456061847374374) (.w4 275636722510137246 374434289168222142 403007821775967574 5431456558421350)) (.seq (.w4 245661136603387622 168786909536922966 167555455527487962 184869830170972350) (.w4 408357319621419934 258750423049639206 6557077290553754 243377778252120806)))) (.seq (.seq (.seq (.w4 39622630392137770 22449358345143418 258751685878288570 47076705202410330) (.w4 245670070187402566 226520098364697942 103936737632522114 40187117943196326)) (.seq (.w4 158547023546487002 74244052528991574 383865225756351674 174450123718333158) (.w4 197115314518037846 425103607452603738 275682618602499262 102672260721216337))) (.seq (.seq (.w4 192183605296039846 204567963199673694 35115131086999427 172755578654360542) (.w4 172054751477828722 200064440870311042 158546594163532702 74244052528991574)) (.seq (.w4 383865225756351674 174450123718333158 197115314518037846 425103607452603738) (.seq (.w4 275647434230410430 174166853363470211 336154976582174614 154042453183234338) (.w4 184731016771865998 320817210188174470 190500652565340910 114256440296018778)))))) (.seq (.seq (.seq (.seq (.w4 32590110941193465 189931666911236298 13159352446690786 418914735787808042) (.w4 13199953151859526 96057830550220313 114217631018455894 33148302049486162)) (.seq (.w4 139686572190531958 319838494491483802 254950562239287962 168815289844178474) (.w4 383874055979477394 30477094533400638 19915452027175842 211125561262266))) (.seq (.seq (.w4 46796655840133130 335739605764343094 196827246716720614 403014771038033378) (.w4 428056796896366874 199923243820318874 314628445782742582 258752171049686310)) (.seq (.w4 174456578892828162 171320137310344026 245810292127635474 201471588127278750) (.w4 408357319621416546 90676744733922130 172054751442569414 75481959307282)))) (.seq (.seq (.seq (.w4 271704010004562718 374437239592266162 74250740013929034 192464384577574230) (.w4 200205182653634010 149117182443725726 129129718699725658 253261046777318254)) (.seq (.w4 226521228905619982 376546918993170314 68332000039605606 190636356265650198) (.w4 120124284596983270 428058394558410370 258752166996155206 10385413648356834))) (.seq (.seq (.w4 78891481926019601 190632039775930742 5424266846868822 174456578892828162) (.w4 336011438723730259 70383825529238 151794407121553098 103937738423866010)) (.seq (.w4 172054691291925370 184864787840046422 320817214483273266 83814493810008814) (.seq (.w4 68893283401797206 128990639080017326 174025755075220310 123499265728518438) (.w4 129415351299680718 243410152928774038 158540946172220714 428058394558401878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 258752166996155206 170228016047920610 226564956000289062 52567430046091049) (.w4 59608942772158466 10349400368022642 174170370795447214 128995269179543862)) (.seq (.w4 68331123766136686 174310807616432150 122095795023582506 184864328104357766) (.w4 206260390770447922 126174824212798650 408357319718539750 150802925902599006))) (.seq (.seq (.w4 374439868302824126 201751765913502214 204567752861488730 161218458906595470) (.w4 18649153874100410 152921526786261002 174457180186160674 245670070187393178)) (.seq (.w4 300127844739951958 61858758360640942 415396014974504970 206397769591887330) (.w4 145597203155325234 352941206079414 338403980405310774 172757975086465314)))) (.seq (.seq (.seq (.w4 129550951943842850 206254515205246546 415532354371653882 5423717312305926) (.w4 314628445837268702 190500652565343874 168824416406110851 150672037931586310)) (.seq (.w4 149264744589887638 22589563295567294 425103401251318418 149117611790904510) (.w4 154891997720285594 69176699696777166 78745083783097882 46935963225230586))) (.seq (.seq (.w4 47076704906838582 88740013676766534 68613333431948078 122094240181849698) (.w4 161218643491624678 174457180186160674 320819001195167898 408357319718544110)) (.seq (.w4 150813310927869222 149264662938063550 151786585946264294 22596619673213330) (.seq (.w4 172757975086465314 6544742049972442 492591946869794 47078122270035418) (.w4 335739670234466206 128990574624050786 154886075235511834 192744910305172230)))))) (.seq (.seq (.seq (.seq (.w4 5431456607178126 314628445782742578 190500652565343874 258752158217998478) (.w4 270435632083602774 46666033313949934 75035239579862 1618659362940922)) (.seq (.w4 164744656889119158 197248187761633950 197108859132515670 201752513567987178) (.w4 201331086869468290 245670070187402142 258750423036538198 360116968353762646))) (.seq (.seq (.w4 314628445610642621 190500652565343874 129975041328982539 146441688228372770) (.w4 40322495314465582 246507507212947674 492626324947686 125336979340068154)) (.seq (.w4 5422119363350778 206255339889038902 168815272273452218 161226348869265970) (.w4 192323101848186046 245666887622399314 360082058897468758 26257378145709698)))) (.seq (.seq (.seq (.w4 44134089649357370 40330810520053070 415538917126505906 192746014171791926) (.w4 199923243820318874 149117611833890358 21462524964969658 378665639534465726)) (.seq (.w4 428065369621729866 320816965367960414 190500652565340910 19962323279876838) (.w4 208234001119905601 190630824246445642 314628445782480002 190500652565343874))) (.seq (.seq (.w4 239751582469817778 35971315641950886 52848548227907602 380204143768446234) (.w4 82406156838440094 68898231226535094 68333370028265054 361074707617229254)) (.seq (.w4 192746014177957162 184864328104349070 149117611833759282 120124284832913126) (.seq (.w4 168815272266502306 161226348869265970 192323101848186046 245666887622399314) (.w4 39903693068512598 105873974 0 0))))))))
def a12 : List (Nat × Nat) := [(853,113812339712025),(235,6288304633010420238350880577208342),(1145,113812339712028),(2558,113812339810467),(2690,734112579865255953),(141,932350686921998390),(807,4422077858807187842467765302976543)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 360082058825896521 138425422740172418 65666710780970926 154038999983657270) (.w4 206391692143039846 46935963164675562 189936379673650658 190629213594000222)) (.seq (.w4 378665639534465726 192323101848186046 320821432104981842 19915572397675814) (.w4 258750422883439178 335730715138655714 245666887429460218 418916122922003798))) (.seq (.seq (.w4 105210233261101362 122095631810105446 428065532909130590 60167086656752559) (.w4 275498948507403162 365007995683674546 25126754927973202 14714590345239054)) (.seq (.w4 492591948038886 335739605764343094 39902546277240298 21462469178229302) (.w4 374443686485763610 190633955245238794 428065369650697554 320817257434256222)))) (.seq (.seq (.seq (.w4 190500652565340910 258752171102900366 170226912162681242 138385164148484090) (.w4 192752662836479918 167554278461607310 194301165942407942 201325151178922126)) (.seq (.w4 6130269255833190 161214842625916930 408357319621419934 360082058858927398) (.w4 164735474589052546 101096300806610106 107596685421774766 245803252746096846))) (.seq (.seq (.w4 192045423367489170 418914735668270426 174448208153090886 393546323394244486) (.w4 123078891459382726 102388616639219606 112241263057636198 298861307192740746)) (.seq (.w4 192464380247608350 192752289337382378 158547074911899022 167549833305066838) (.seq (.w4 150806968494785286 168820774305333410 346566067228188106 314628445746429998) (.w4 360082058858927398 258750899668986258 147287096730260318 245668884619793242)))))) (.seq (.seq (.seq (.seq (.w4 174351348068986198 380066906758124369 418918197612976966 128989732868368947) (.w4 371622550109235010 111397117308768854 403014770950737106 5423717027353958)) (.seq (.w4 206255340092728046 148138690057410282 428056088427567942 161745959171729970) (.w4 372328462343939666 336152167714198222 428065369867490110 199923243820323678))) (.seq (.seq (.w4 418914735787808310 149117182531017542 343727494699490490 372332383642780258) (.w4 5423717312300146 245670070187402142 372367808552709462 176137633193469405)) (.seq (.w4 138417405312444438 169379678332584226 411458719627940670 430591282805546730) (.w4 170796338968724598 154043200579119446 5423717027353958 320817248828724838)))) (.seq (.seq (.seq (.w4 206256602813113070 148138690057410282 408357319727065650 111965990052735319) (.w4 283383052569481258 129974001881122742 125339405801555886 172625891967970850)) (.seq (.w4 190494008161143902 122095653289792994 206257031924749150 245661806618285802) (.w4 380074650538683734 151644955405618271 115478629082665178 194434215583883274))) (.seq (.seq (.w4 69176699842012354 376551201153289834 91131284069620594 73544140354946982) (.w4 150240286137592210 154049480039667178 5423717027353958 190500974752113566)) (.seq (.w4 258752171102901942 428064669529877866 138383536346045254 125334535575244642) (.seq (.w4 123219689347685094 197393130046162854 192744691519663922 204562104843177358) (.w4 380066107997624042 288489128832741254 131804882170744637 122094472365289266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148134102983578462 408357319727065650 418064534214577983 5423717027353958) (.w4 148134102983448246 408357319727065650 68612770650435179 37369756826407742)) (.seq (.w4 271704701586834494 176146060155622798 150803197460943566 374436277735599594) (.w4 403014770957950982 320817214483272838 149117182540849902 296467541649200870))) (.seq (.seq (.w4 148138964758761310 174447842844027442 206404590196431686 81006185346473146) (.w4 1619037463974042 5706428980596874 97612875334492242 201331134068361986)) (.seq (.w4 205973864903287710 418062820264845546 68611898734874906 129691698021600866) (.w4 18649153874100410 152921526786261002 128989857363732502 258752166969806962)))) (.seq (.seq (.seq (.w4 174444282571328910 418914735672726826 385383231478504262 18230407586449662) (.w4 27232878143143982 201331134084616846 296468069915763614 129550951900057882)) (.seq (.w4 6548251085049290 352412847898638 361066693170234678 148130142952032150) (.w4 197249407468246758 230885783534379758 408357319442112518 138426918548877190))) (.seq (.seq (.w4 149257430402140078 167168848160559270 268329114783388305 6548843795518094) (.w4 152921526786392078 128989857363732502 258752166969806962 174444282571328910)) (.seq (.w4 418914735672726826 167165506987170630 341223149660607145 22038510136394526) (.seq (.w4 320817214474493482 408357319718544110 296015282613851430 168537967708144066) (.w4 149682395831407162 111256783582997138 95217443225014490 266068819762421610)))))) (.seq (.seq (.seq (.seq (.w4 192181595369050766 425103607448016166 205973864916397246 296465806380042190) (.w4 142641252013252030 78745083724236702 1488070997904634 35959864941805754)) (.seq (.w4 8796309961768970 152921526785998850 128989857363732502 5424687930216562) (.w4 418914735672726826 69176699895620802 245662609649905258 154045077494508886))) (.seq (.seq (.w4 10213875758641030 320816114943201978 408357319718544110 10208575811851558) (.w4 320816707720909366 408357319718544110 234684891250005286 294081390948455162)) (.seq (.w4 35959864941806310 22035662615805962 314628982644614046 189832149495656066) (.w4 313643884739367493 167414404281337418 164035334599938882 151790009134678642)))) (.seq (.seq (.seq (.w4 73544144603647182 78754051764726430 230889953700681110 352580332101638) (.w4 338404727460659214 68339069477528902 197249407583325790 197108859132515670)) (.seq (.w4 314628445601338858 206255339880001154 267898510202187114 418062820264841330) (.w4 408357319490866574 258752171264782214 9933346825078975 154049479783153966))) (.seq (.seq (.w4 126182757047149470 5431456831706514 184724054584142278 408357319718544110) (.w4 197390570315781478 201755481311981091 201331086869599366 245670070187402142)) (.seq (.w4 343938664106241366 158123470887783613 236944242857415342 150803244697725330) (.seq (.w4 376272891625015190 126174983159752726 197249407712692414 425103607452472794) (.w4 184718119002123454 418914735787808306 267933544164824358 0))))))))
def a13 : List (Nat × Nat) := [(2700,13893107875),(975,20292535487599360671907),(2970,37045788835),(791,136353334714488),(2049,120960172040355),(886,5111627785804659701912276933509164),(1903,204067072482466278612850933935573847099678424604172106180177297504)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 296467541649464765 148138964758761310 174447842844027442 206404590196431686) (.w4 194151300699495610 122095786370474574 206397820952712030 428064669529873594)) (.seq (.w4 78785984957455174 149967637354185221 206400329423590806 18660475471859550) (.w4 152921526786261002 83952285163528942 125330669838600094 190631331075139606))) (.seq (.seq (.w4 206262387881874918 428058394558405818 214730388594694982 158126761092256433) (.w4 164174877943727702 61855764862147978 160660413809103546 214982125008650286)) (.seq (.w4 201753286442680482 190497981054391862 338406690286801038 288448528459174162) (.w4 494335753650362 353370641335610 314623322012976438 253260187717676674)))) (.seq (.seq (.seq (.w4 128989861658955634 78744710277697002 5424687759955242 413562283168962026) (.w4 403014771103698594 418062820264845546 122094472343916658 428065532909130590)) (.seq (.w4 115441680632321770 388090094605634670 409066294024543518 131813278749630698) (.w4 267897999200300850 206400329423590806 77770220581097310 128989861658954066))) (.seq (.seq (.w4 78744710277697002 380066107940345130 174447842941540070 5430855378087814) (.w4 151787269150773719 104787867018531514 160651892577997198 29348364105490514)) (.seq (.w4 320811270220088930 205975608621471014 122094472266067306 258752171039731178) (.w4 425109182274408098 150247596466842814 69176300463656766 30047653729349226))))) (.seq (.seq (.seq (.seq (.w4 152921526786392078 174446519914276886 418914735672726826 169564916236884806) (.w4 288585739739008045 158260471836779450 296476002715112186 425101606199300378)) (.seq (.w4 153763881626315966 138421618635643298 24137070200293294 128989861658954822) (.w4 206262387881872874 22025582682508686 268321835086456210 492781153489058))) (.seq (.seq (.w4 361066693170234682 190634251662591894 200204250726602214 314626551654590866) (.w4 170973326056042114 373455582120980401 192323642754929402 413560041039400334)) (.seq (.w4 131808554334359390 148134382353581998 425110045653674546 124625552450727102) (.w4 78744710277697490 170966883553842014 302942737287153405 153759105666982842)))) (.seq (.seq (.seq (.w4 24137069924653474 170934250274358270 151786813563143566 288441682350115474) (.w4 149674351395933674 282961377105352890 413562978694403414 69176497955737438)) (.seq (.w4 380066108006149738 142509770478137138 492626422470122 200207368932492602) (.w4 152921608367450514 174446519914276886 190497981050590506 314626551654585042))) (.seq (.seq (.w4 22073063376105090 104782244937935313 22030044862286138 373455582120980402) (.w4 418911016226461014 131813278695632234 124625552427396914 194437015760998354)) (.seq (.w4 138421618635643298 83952285162735534 125330669838600094 190631331075139606) (.seq (.w4 206262387881874918 428058394558405818 170925845344099142 291122046785326551) (.w4 268323802041880022 428056797065581266 206397812549816462 6557051473304762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 152921526786392078 174446519914276886 418914735672726826 340485455842319174) (.w4 171215875743876938 320821513712505238 355243326379302 46654479593833782)) (.seq (.w4 73544939207468358 151648167864901642 149260934813518858 385414179939757698) (.w4 247209351877429410 137292205368742062 129691698021604798 5424687714209362))) (.seq (.seq (.w4 122098573898749334 380069483793166214 125339491645198174 190631331075139606) (.w4 408357319490868710 294072882758585439 111398766633885626 190497981225832606)) (.seq (.w4 352941400199310 77767064028382518 68894790979225502 247211692690837094) (.w4 124767973252599982 115479741425193174 194433395245129738 418917617417132450)))) (.seq (.seq (.seq (.w4 205971558445162502 425105759170276842 68339069477530814 296469538794703038) (.w4 148138964758761310 174447842844027442 206404590196431686 61863099508300986)) (.seq (.w4 124205774983470946 35968755701064606 314628900906532874 151788901058153946) (.w4 149260934974868690 409053675476030870 73539162602679938 267897831706400478))) (.seq (.seq (.w4 361066693232897842 197249407536531350 418062820264845546 122094472343916658) (.w4 428065532909130590 109671933236025066 73539910019390498 289294714252234966)) (.seq (.w4 253263396210282642 77760539763347314 230881943583397270 128994710733786942) (.seq (.w4 78744710277697002 138424367395581418 418062820220931746 206403125370236266) (.w4 197249407704176358 425103607448147282 122095653249428670 428065532909130590)))))) (.seq (.seq (.seq (.seq (.w4 409729910735700122 267062121197405290 242995924826657018 403014771038033378) (.w4 5423717027353958 173885687493501854 418914735675088058 417404668166221702)) (.seq (.w4 11761400749163153 19211390921672446 62559306125738338 339539599837954050) (.w4 117309328686645302 192039328869981966 184858856473433434 149828119659221106))) (.seq (.seq (.w4 129550951930595950 417360988184710386 190497980876002182 418914735675085626) (.w4 110592378152885062 85506148210515005 110560724093447550 86630231434930754)) (.seq (.w4 116894009700452434 130259359502370734 175864228546154090 403014771037508906) (.w4 149820362791392094 258751969208631574 245670070187402142 414511063821921622)))) (.seq (.seq (.seq (.w4 190637322673526986 403014771037509094 148126372012690830 314624752165393230) (.w4 408357319727066754 149114253052255883 94548304277476650 387952415315792293)) (.seq (.w4 283096977653568274 192752495187921002 70442675669640094 118293426002921618) (.w4 137158786451836166 275079811451390722 72555992957783366 192039170021200034))) (.seq (.seq (.w4 411168654739969370 416233215722072754 69176497947348478 223291551013211754) (.w4 173885687429803526 196821543219828270 408357319718544110 258751196328570674)) (.seq (.w4 111678613864483455 339529192816315006 320817119991369946 274938622841529538) (.seq (.w4 133776796031327882 289571954351346986 192049005290523246 425101430103414106) (.w4 69176639640906942 148129932764188266 331129727313449806 0))))))))
def a14 : List (Nat × Nat) := [(1838,1695907),(2965,17709608466223934693402),(925,1135009371617984541),(1954,30737522851),(2352,23112682186382345818595961504461665733928664129565)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 245670349457401025 5423717154630998 15278141798786243 254810464822962298) (.w4 115478637652151082 377680665863333058 414546234265896878 9787403874276826)) (.seq (.w4 86627486834692922 117304754636393722 260156273157022622 190491839319842438) (.w4 289571954351346986 192049005290523246 411168654739969370 425097749054819838))) (.seq (.seq (.w4 258751178911329470 122102555411420718 428065532909130590 39768676611817527) (.w4 176004734128039250 206680559001348690 416233215722061878 197103151063174654)) (.seq (.w4 192752289337382378 5431456607178126 200064440870311042 199782149855060894) (.w4 408357319718544110 104784185171614906 150801075766758606 320816922506635678)))) (.seq (.seq (.seq (.w4 117308306573036790 109007053891509666 274935230114113938 119564891048840922) (.w4 425101309849044894 148126371993693374 418914735675085646 245662609653706630)) (.seq (.w4 413674103608520022 377677023845223534 409765347403571462 133783732559751582) (.w4 190494210063143214 82266944085235170 68613913015160234 425097749047225910))) (.seq (.seq (.w4 86626215556492478 174447967364779258 314624752086356082 408357319727066754) (.w4 111961088675912890 197111002500108594 69458393830855974 148129932764188270)) (.seq (.w4 418914735675085646 258758334417678214 219594435460928350 341088034005386750) (.seq (.w4 171777227777573890 108451014596300958 261141818069557154 321384665535023830) (.w4 414548587967615882 267061068964502706 197390342703747238 199923243820324198)))))) (.seq (.seq (.seq (.seq (.w4 116746099654727222 118293426013670066 266912226541375602 126183860740229742) (.w4 403014770859249038 173894230185153374 175857305237001018 199780839863168610)) (.seq (.w4 408357319718544110 149119719643389114 153903794441621650 634965831522402) (.w4 36242881828552718 170644206826095618 339539599837962658 197253397524850330))) (.seq (.seq (.w4 199923243820324182 118293426022716982 266912226541375602 126183860740229742) (.w4 403014770859249038 428058003781784414 68335947079947086 320811416479796830)) (.seq (.w4 408357319718544110 353614365269267750 170652633757327374 206675941718827026) (.w4 10216204839234030 417784600985152894 77196803976531206 118291952868067950)))) (.seq (.seq (.seq (.w4 130257478360313398 196827246716720426 174447843075895090 190497981039181978) (.w4 173190542726205554 245670070187398702 242390786369203542 161641096399883778)) (.seq (.w4 403002938254232838 173190542726729102 245670070187398702 185004056511327574) (.w4 93951110481610763 416236054644720674 72414774373068386 192323638481720458))) (.seq (.seq (.w4 174447843075895090 258751178778423174 408357319621416494 99161875452636802) (.w4 107457696069131490 72562667437632934 192323638407929894 68331699427417734)) (.seq (.w4 143771425695665758 122093617679107998 154753167481438362 173885687477374682) (.seq (.w4 197397111681521198 245663099324931258 264845831999139158 264805644195802493) (.w4 425101429845077362 174447842844028094 199784761179705458 245670349457400558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170612867636997462 287179447071481578 118293426041727378 93951106186678386) (.w4 264106401874908506 126183860740230094 5431456607178126 314624752086356794)) (.seq (.w4 258758656691739462 74353343553548082 99158371931066510 77196803973914594) (.w4 68613092642589942 190632778803121442 122102070183007526 173885687321138014))) (.seq (.seq (.w4 418914735675088058 173189941497638790 26529611426729475 137153945968906918) (.w4 75930187988672830 149258259129372954 70451660809767682 148129816522852498)) (.seq (.w4 117317416089879114 416233215694938146 403014770859249038 192323101610815366) (.w4 126176091259343694 314624752041792390 258758334417677954 262132211593680211)))) (.seq (.seq (.seq (.w4 136452741240133014 105344121277976226 377672578565082730 267061068716253070) (.w4 192040853447970982 70441468781332894 118291952868068778 197249407846133302)) (.seq (.w4 425103607452472614 174447842880072894 99149726171337458 258751178911322938) (.w4 428065855095903790 137119518880897862 131804882150301550 69174620934441042))) (.seq (.seq (.w4 194299628445568618 288588239385990542 122094472365289266 173181999879361374) (.w4 199784761179704066 418917596166038254 129978484867182470 116603120143507698)) (.seq (.w4 148126372012690670 314624752165393230 408357319727066754 82264307022335219) (.seq (.w4 414264750723499934 206679313330547366 174450140689536750 126035044492443802) (.w4 110983808602942702 428056096745788902 314624752165393230 173190263771700038)))))) (.seq (.seq (.seq (.seq (.w4 381756426594069743 69185126452104626 404702280961038538 99153119110433874) (.w4 196827251011818790 403014771038033378 5423717027353958 199784761179705458)) (.seq (.w4 245670349457400558 122130240618704214 28081980190036645 70555974834998) (.w4 377676628610197018 246786766067932582 197106380898503654 175856815687282482))) (.seq (.seq (.w4 122101197910248958 126176091257906078 173177644886073354 199784761179705458) (.w4 245670349457400558 378666716281548118 425100970262467314 161642290495302846)) (.seq (.w4 314624752165391874 374444549845757570 410609809719397774 97605028188587070) (.w4 173182000014756590 161640731608940590 173885013169999362 200064449586863290)))) (.seq (.seq (.seq (.w4 428065855095903790 190529188479572806 405258680036991870 387530623622516806) (.w4 325319138996720266 44975924777781150 376402414817839002 321526455301243054)) (.seq (.w4 321948203745219642 166287465184166374 45247207871950570 17140602724225658) (.w4 165723445785465225 405684050339758578 166849379942336118 146160346339672066))) (.seq (.seq (.w4 166987128402161154 404140550852511130 408073907620877374 155025373677946438) (.w4 149265002226979006 45256235908661346 99331295786507854 68897883370365789)) (.seq (.w4 166987128386038502 321520356670122442 200628383169057850 299283348179980918) (.seq (.w4 325995661911855250 68752365583411974 376404502171815186 66370032124663078) (.w4 214312748782210 17534137521738122 12321192743082 0))))))))
def a15 : List (Nat × Nat) := [(1353,163),(2271,722),(121,2297249013413670453522069774445171543669710865),(705,2865918015976201318877267758962244726802333713),(2899,2854775811316816630895387831559277411704119310),(1602,42540468488705886013439607406033191046),(2868,75820806569974790839268498275100430917755286118955845416726625136868762091386880404946069019771075134102787116301239585714831371)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50748193631699101 116326416966288978 382184136582956966 182611433088942130) (.w4 149265002194998850 165719773524852834 190492827160355130 185853863174112519)) (.seq (.w4 149257687881290910 45256913590780002 98873138904110138 99302751447485166) (.w4 3448590452591594 232433023778885822 272969492068111942 58159873540690142))) (.seq (.seq (.w4 50462629847172918 155026804123308678 182196341815187722 182611433072438978) (.w4 56518997368836306 299283352123413098 421197931655142990 212710425044337)) (.seq (.w4 23890817880358914 377251254974484513 190352141089057454 333348739471970950) (.seq (.w4 166287460889200086 185849520737562346 166117419873669426 242845703842635262) (.w4 166812641898990810 151647923129091606 393150175890181338 422569383507209182))))) (.seq (.seq (.seq (.w4 634759970492666 23861118335135058 395161496322905666 60025760845473041) (.w4 188095668541392686 66640852432136110 45108089602776326 50455843470517638)) (.seq (.w4 408209104345965854 185709234344497790 146308676239332926 334326570437772698) (.w4 241716655732884798 321520459699924306 165720117009788610 98730348271047266))) (.seq (.seq (.w4 3452812348426362 200634185444693350 232433041004238402 272965038310756970) (.w4 165900127778574526 166460539364905513 182893887520707537 181030886317691994)) (.seq (.w4 407263807921794358 321516568177222913 154039236523138554 56518997400819266) (.seq (.w4 24989327729722626 202732809400287938 360921308233537158 56096346684466478) (.w4 185855086914247130 182612472621765782 336434900065292570 355010325173307126)))))) (.seq (.seq (.seq (.seq (.w4 212735234507609302 84099721535137338 392730059697751974 152635937356982730) (.w4 190490391839183930 251151801361666291 211740184761270278 330252922746511854)) (.seq (.w4 189227216195495198 43278218840446878 54817709130843326 190489902222617294) (.w4 68895435341332555 152913379557321390 182338432413281030 334186940856080734))) (.seq (.seq (.w4 2603662881654246 45537874119168242 232432598729036010 154894033562439846) (.w4 176847887775109266 153901067217470998 232468959681386126 334186820659118153)) (.seq (.w4 70388128482774 355293565376856078 203156276201855874 149256833391595682) (.seq (.w4 176842175348549854 232467770091832854 178531179919647529 267479295411819486) (.w4 212586057109542082 21470810298717962 42574956690215998 211121288849626))))) (.seq (.seq (.seq (.w4 58196731753463810 182196444955351562 98732744757291230 115198365266415806) (.w4 54821716501400774 180959039027221530 16397315746900081 146161407300931942)) (.seq (.w4 364269330962256062 156711693690022074 358213491499409722 52290967217710250) (.w4 70388071990574 153335269586962050 634914512340619 405653084818711854))) (.seq (.seq (.w4 52565454428383642 232859509647549586 67347589074585194 81147133247194646) (.w4 178528516995881522 163049862934369186 26960362434921750 318282641631450406)) (.seq (.w4 68611636907542666 178212399897316590 326866353759390618 73255952541066315) (.seq (.w4 326866362309216158 116145703017977526 159256195792177054 204564028977124270) (.w4 68611975926027183 384285840207972502 162908519871222734 384288103666455063))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159671647835989234 159708107797894062 376405245212822469 68330131607071526) (.w4 152079752102220134 190492960142725490 260718673577413579 68893111604676522)) (.seq (.w4 106086695200820658 318001133188885137 106057189018899814 68611915797308242) (.w4 104502354811366058 81143117747949882 68611610858039886 206963541229766886))) (.seq (.seq (.w4 157145133338138350 155165441093603674 195839441998550310 106475866445387062) (.w4 100983780081338710 18369298112913062 151930682179651734 107316958542762234)) (.seq (.w4 104537350197152010 33429901661119533 100138260126044502 90855714842413566) (.seq (.w4 69175552978782146 85922871667263382 111120332473436558 155444811507895846) (.w4 104502320320282866 156856502910000674 268882246556918510 197953309839005222))))) (.seq (.seq (.seq (.w4 156717440508564990 194716124446666474 18648054375716262 8796309961768970) (.w4 200912967365492738 185144708032046002 190492771213971810 191057117172371811)) (.seq (.w4 99715755425466690 81419912065648978 31175278982698278 46935963163494154) (.w4 54264113800881438 185427291259340146 187534637093064838 182756052308825302))) (.seq (.seq (.w4 367120608362441422 11049883836029090 492591986835874 367154736029041974) (.w4 396670576049857869 414800669043263282 383276025797739642 125367731107467330)) (.seq (.w4 340795843128012629 314623440945383198 157522447169029974 38352153280843710) (.seq (.w4 96900022121309655 135046818066796878 92258055929794930 39059460251030822) (.w4 141836435326964034 33853789386507233 22730029968073650 356699166704600202)))))) (.seq (.seq (.seq (.seq (.w4 17250523921062542 370777652714606826 36807597353670850 141797789211755590) (.w4 150804967121817802 94930380235147906 340800585036662842 204848059589005610)) (.seq (.w4 154745556545115834 142781873527001222 150523376059746814 156994727783106554) (.w4 68893927694600898 376546914697940398 192744785988359862 96938758522604842))) (.seq (.seq (.w4 92828376037534589 190491809178397258 376405979641456087 194432639426301414) (.w4 152915178971665806 218743740050901270 71432180578194834 69176042613442490)) (.seq (.w4 81842880586124990 204848102441424342 118612331867082026 251854208762187157) (.seq (.w4 25794559038001166 201050131718539030 185422798772708274 232716108188844790) (.w4 18511616171902826 38502862834861214 365751149402599122 213855378963112481))))) (.seq (.seq (.seq (.w4 384710608222489742 123079235112076910 68611645281472126 119278975019589442) (.w4 380771229899500254 204568031921378774 157416948898666170 136173121529382782)) (.seq (.w4 127020378930882558 156715980169089406 233241359208879686 57914513742561818) (.w4 277468719405666618 144048777522777682 333761056205247990 60035007893154326))) (.seq (.seq (.w4 155876867969581994 157143604479854050 204708919735031374 157561740835622426) (.w4 152068632186782282 54958858967651474 126313963972137270 314623446317207930)) (.seq (.w4 155410379937354090 377958812192801222 77623324303626554 68893085834874470) (.seq (.w4 258616703709286538 126323666187522318 67767160226386298 204566678967226678) (.w4 200626072214902458 28503934881567102 33039802722231022 0))))))))
def a16 : List (Nat × Nat) := [(2330,3579024161061648605189),(169,10957874942619614027781),(358,33617370179955286656737126316115699771670945579013),(1178,4178671612705639660867409499373598),(1182,60453412275227052854542364),(1697,402935532680932081906485010800503463157765),(2893,2810174320919065631643506439551142809894756383),(320,37783101264018666271662125),(1286,1575596248482967586961837465303173200961772893000557764639),(418,111528129788935696116088863),(478,20771479586609072168544231392547176479),(2126,448393563272329838630614906600831141047910250569437475217823632559418542588657688),(827,2752543097209354498434528382989377788034020910004244283416),(2322,2746381684630817845658272989080377663644007880647973961752),(486,54735873699060539298193648222719354248369863640519771016937911400061701685272),(1259,448396277342703937930802366240516949902272151776845692095801876332434433572569112),(1157,12153805457470187904304981109411644976124460213012252361719832),(1134,448396277591190399248229394701866429463294907945645592506156869528763112284717080),(753,1156292520653054177614868086918),(2730,1336485787034200095967596478559465281788132933793724170256),(1112,2442209302885125582497779203962088404115791888),(708,10993608281253983055765145459523723),(385,5111511406141380745730177152688181),(1333,114857250598932401179426901),(2608,30968398309834394801219857838725420674181342027807),(2818,10425787448507227821242229358837807),(2947,316951038063921500678254878751),(890,42374030983497887469407952240636936326),(455,63307079725013774432674168653834616848),(468,60451604224058866394529808),(688,21742457489618630144337414227487302422672106315792),(2421,5172613683849947300843211617427615),(842,42374213567280025137708032825176178847),(1027,25613419737834243377234330940124681836280236136588632573214862),(269,6085032398144697783395988361551914),(2829,47136616983367228679791923523880926623969063337991),(2598,47524464886696242418179802346274553863),(234,1739015301253147083303024163457004661013410912700224777266419984367623)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 33043938660389229 151790125057771897 330532984709785694 23445696234066254) (.w4 258605802778596534 41588651528881362 185285544186152434 204714245371398546)) (.seq (.w4 156717436161036658 28500456076154438 157387589606901274 57777388557508350) (.w4 33010833353024702 314619769788892698 63544752106049898 379078527392355474))) (.seq (.seq (.w4 204566605952784058 157560409436655974 54683155350000934 32969426462377854) (.w4 370080489327104306 314623446305280302 144046758868619582 68331622135042010)) (.seq (.w4 129701378946444070 157139653131700134 156858053393847990 370110223382286586) (.w4 38358067366795333 135320218332762494 278172449795673870 154040898639175558)))) (.seq (.seq (.seq (.w4 129693815684409622 379088285501425558 155313419940991346 200626072287254198) (.w4 18511766800371962 386154297054790814 281551184640552601 196684280087128646)) (.seq (.w4 153338289253329630 121814539048128762 149826217220313446 10491532795286822) (.w4 127020327178798186 156722963784207902 385732355216846570 68340074616531973))) (.seq (.seq (.w4 157567478884273926 332502514700718350 385691531367089626 152071522796246610) (.w4 121812997203760274 314619778745831782 66082943725311270 157561818141754442)) (.seq (.w4 135046882529713618 43570010469504470 332502128262054190 314623450594608866) (.seq (.w4 185285544274367690 156714910750544954 310371494306983658 203300054368724706) (.w4 109568942937544334 257347759947459178 385280361623262678 157143217771315502)))))) (.seq (.seq (.seq (.seq (.w4 187255852082073862 185285544306217210 156714910750544954 387139459471191786) (.w4 421723227771310409 369088403533798130 149819680179556614 142782577893773690)) (.seq (.w4 204568186707445670 388648659408855186 156715859911971086 369125060963806954) (.w4 127019713110813701 68893085885343994 334185854409583398 14566336520586714))) (.seq (.seq (.w4 157426694220229330 152071522796250346 154043428225356946 190501086274194822) (.w4 73961233299711211 396539360394808638 196684357389196754 316565610241920766)) (.seq (.w4 271557736224850902 88036068671956058 334330349785916650 70375225361714) (.w4 39055067852505502 127160197081796990 94085577577795842 201045604565722382)))) (.seq (.seq (.seq (.w4 150102619632768590 182331358373285498 362335052718612146 314623291778339186) (.w4 185286553590895766 156714910768502454 157388135067758314 155305817825029166)) (.seq (.w4 150097005925568082 51308725451948782 135323851876664402 150804915511430926) (.w4 224271271701323490 68333614847430490 379088285796075430 314623334731550970))) (.seq (.seq (.w4 204708919689417878 422569091346403610 190496628136416622 369510877983704499) (.w4 135602681151950686 128998713643569430 81427316779585706 200914247339281938)) (.seq (.w4 153338289079784522 121814539078930658 197812430824608102 349983521305858214) (.seq (.w4 154606318125262997 124486910511097670 135604382022701390 68893085899888346) (.w4 68752344223387818 386539345144252682 321520356636699082 314623450585704154))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154042839793996002 193034361064590726 51303391050667510 369198351395262810) (.w4 376407977062367634 149823790316986802 185144806936613126 422569091405648954)) (.seq (.w4 286230680228667058 38781658523832653 135319509868551906 157138214295642546) (.w4 182189319681151238 156714910721315990 199499966288834282 46935963117622818))) (.seq (.seq (.w4 185141731634128158 93243337674036518 276626381707874494 190775508856148302) (.w4 138142325297580090 121812997159591650 200908809977925990 190810663368983638)) (.seq (.w4 302235261729706361 138138391107536110 150804971403423478 150378665762297102) (.w4 135605326964267242 152070492035421930 376272092745373370 157139648741184878)))) (.seq (.seq (.seq (.w4 45952157935272678 154038617671927078 156293548662263174 14708650486464782) (.w4 200912967365754890 153346389374862770 314619130143245398 150807066072683814)) (.seq (.w4 68332189006369102 51873251412483538 26108120828413014 376263111902560270) (.w4 157139537132463390 185427200915738850 156714910721316534 276484832630353642))) (.seq (.seq (.w4 190497791902811570 3600963004573559 311664359961464302 268599599059373838) (.w4 376406280288412082 355442338863983302 153338289038754234 182189319681151198)) (.seq (.w4 422569091346404502 355473524499484838 3601718826968805 135607414205911230) (.seq (.w4 303508590646989182 385280361380775826 157143217771315490 185427200915738850) (.w4 422569091346403610 51307252152997230 314629502424777798 154467679929734438)))))) (.seq (.seq (.seq (.seq (.w4 88033384317393822 376414208797511850 185427200886116722 190492762875171174) (.w4 155867449363442411 190809632461491982 369228930451058325 43147836486259070)) (.seq (.w4 126734123296424678 376263111827983858 423133390124033310 51309661584957382) (.w4 185144806786404722 422569091346405046 398042368287774062 152919452309590206))) (.seq (.seq (.w4 377391799270314366 68611636675940102 157137359387044014 156717440504107234) (.w4 197812430574530282 399488112125121830 151788858028794970 85366527454810494)) (.seq (.w4 150804915445763846 94085577315125650 393996701286604514 365147246942824982) (.seq (.w4 157135868993539666 204566580178129158 127162357449037498 314622372770025066) (.w4 156712758944008246 305017259226771178 19079883543086946 98177366999901070))))) (.seq (.seq (.seq (.w4 52716388110242122 20619311256764422 324751756551455266 267757794053008914) (.w4 185426436606077542 154043423912431842 276484841224736134 199215480427318814)) (.seq (.w4 155309953946818082 38918612221234770 422569091359248718 223592960729838) (.w4 157416309114341206 198092681458951454 153900581862704210 185286553742283014))) (.seq (.seq (.w4 156712758944009758 198127926030839530 121812997272051425 274653955796866342) (.w4 398084363287200514 152913430814460418 157137638805933306 204567598113563374)) (.seq (.w4 190492947558764902 265363826518830015 142782986096415058 68903599842994058) (.seq (.w4 419469353461153798 152911283269610006 150812367471977486 150101266899344826) (.w4 38919960898773686 184521086 0 0))))))))
def a17 : List (Nat × Nat) := [(388,517271072458532170931486205878755129778192),(2750,5192893616666457051372917494112390),(1964,42540184505256643444705631997056843792),(364,42540184505255735827751478926590074896),(922,43939247795716767174108622167626950309140748173319),(916,2854823456498114460888432906162619209402679303),(1974,42540204805000430293092458620743958667),(1407,2997073741221499304109765352764184696230024263464294755362835529098380004870799593781297828425478004394292540121997901990909825051384265330441379844)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135604699825901901 128990647832875286 185426320421357622 197812787103863954) (.w4 51303558415324666 199642211238745638 121816733755709006 190497792281874790)) (.seq (.w4 150801406701899371 157559756623647054 68196575455283094 129842090831319290) (.w4 182189319681151346 193025182716990614 155448436648908278 190501086274192818))) (.seq (.seq (.w4 64246669937249899 368948095428667494 185285544276072666 363916769124225382) (.w4 157427480073546789 216951419275126886 422569091525972230 216986831030128962)) (.seq (.w4 22448962980227213 66088395124836154 200768647947817338 150801406660646530) (.w4 129693407511777614 157560314952224526 268608158846617494 152913379253100978)))) (.seq (.seq (.seq (.w4 321520356636699082 51303558415322730 157141843391747574 182190333142049518) (.w4 156714910721315990 309239164834098922 13728805166978702 14567118211328162)) (.seq (.w4 61438606303264870 325703608397530470 155308588062021858 149678860802523426) (.w4 155307119303360779 74241849136814679 40888997184868542 17241384062886498))) (.seq (.seq (.w4 146864377460756854 135042351119274074 156017412330172182 151647923010867550) (.w4 224129202718968486 68752365582226866 380771234159077834 152072514957028190)) (.seq (.w4 156717436201800050 157527309188017898 151788823903412966 155026400261902702) (.seq (.w4 44550289396275786 70375208715422 336866029931666482 261567861285005002) (.w4 156293299616944458 182752316758758542 184301343925537746 72691198495626362)))))) (.seq (.seq (.seq (.seq (.w4 68752365526388734 195418806640912842 390628519146362286 196685435480249402) (.w4 152079751953192630 38643265090852134 347561038602932530 157390304021512482)) (.seq (.w4 154602010401509454 367364512029020526 341782457249367394 155973789447427214) (.w4 368532054832253990 147426575794507746 153627864325369622 195419962147934514))) (.seq (.seq (.w4 390621539857148490 68752365582229078 185427200913123786 368562111040655738) (.w4 329963793931767925 264520801666797538 154470639985296654 230609999181190574)) (.seq (.w4 148693552600912098 376404510762012174 154601911365080126 65097777833251194) (.seq (.w4 390626710827761670 51725753754784826 153620623053104526 148730154229640938) (.w4 151647987709972797 186830693109666122 146860958767059218 61577455214858614))))) (.seq (.seq (.seq (.w4 195277991908675882 152073893826598322 68752365582229078 65092868798097866) (.w4 390626710827761670 338264131835204666 153620601562011266 325144970624446186)) (.seq (.w4 157423962578420770 155734013294477370 39622376973345042 195564552111326282) (.w4 152073893826598318 95915164811602782 376404510762010642 12460926508536894))) (.seq (.seq (.w4 184581959817561870 155551662886552998 332645309563214938 16822869632029050) (.w4 155734013206396986 155875858933680190 39622346908832094 151786594556118090)) (.seq (.w4 154886294285390974 195279220247307186 390621539857148490 72693839834062422) (.seq (.w4 68330496644417446 182190243156658066 39377125745431702 61581917751551373) (.w4 422569963283220306 303651453316600114 422569963283224662 17245080950378802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143062979172438366 334150348782243538 32580743776110050 156156659346768898) (.w4 270713294306222490 11752093671952706 37226566777110974 184581839649833238)) (.seq (.w4 68330496752948366 182190243156658066 321514854445027498 255051813023323286) (.w4 78039978968023898 271979678278816118 156430257627664698 151647970294698322))) (.seq (.seq (.w4 155306354931207206 261561285682725142 12455991554675018 349391094846390474) (.w4 195567635853018862 380911975977653674 68336389417146778 72695308712871826)) (.seq (.w4 376404510762010918 150097529918002238 65092289117491578 390626710827761670) (.w4 184581904107508794 352940041803046 155730770410807974 235250814343259418)))) (.seq (.seq (.seq (.w4 66922254353109342 157415879509479734 185286536306042094 230609999181190574) (.w4 68895396703441122 65096652845025186 390626710827761670 190492878618432570)) (.seq (.w4 335871495918355551 185141589757732198 186557464481539431 156439298372733978) (.w4 155024385995381906 185285544336103966 52148803916345066 65101239666147682))) (.seq (.seq (.w4 50882234934820870 321525072152036446 153620627328936798 66652142838846758) (.w4 144057715142889782 182196165630035878 338240313025041558 154613074183265418)) (.seq (.w4 185286536316789466 71960199376618 65101239556187494 390626710827761670) (.seq (.w4 190492878618432570 60599757644800731 221877132238983542 424122817373476490) (.w4 185286553621172522 68752365582225714 58340368459966922 336855180581340866)))))) (.seq (.seq (.seq (.seq (.w4 213092964697182 182196599657137494 186693967130596502 422573888756590282) (.w4 109005957839033638 219203369082231954 313916469012276938 184581856999969146)) (.seq (.w4 213092824721866 182196599657137494 313955965529953430 424117212379947209) (.w4 390622531841230694 68752365537402454 185427200913123786 297594222036620582))) (.seq (.seq (.w4 50878103177204030 66650374408706586 156434475260648714 38633649619931458) (.w4 184578416713729130 195559467074786450 152073893826598318 72693839834062422)) (.seq (.w4 182336903118391206 48061858776417738 390626711096721410 190492878618432570) (.seq (.w4 93387344593978827 68330913300285930 136025731094490018 133495510062139958) (.w4 211322322087023910 162171221068943454 376405610554000134 163754516834487502))))) (.seq (.seq (.seq (.w4 182190311667211582 190492827049202838 265507720828198207 150811507304538586) (.w4 262940851867950398 93105869489644074 263401752320346706 101272110043564606)) (.seq (.w4 89442236618311922 69176042584737706 162490735487160326 17526711562340918) (.w4 133490901561704914 195279220247302662 163050623349233074 152073893865395326))) (.seq (.seq (.w4 185427201107105238 119284389960324390 141515945097889710 162346647914357210) (.w4 45674308009525318 390628519146231214 152073893644538938 422569284697003478)) (.seq (.w4 314623635248189902 195173525386891486 257350345321812525 204708919700164834) (.seq (.w4 163186511858438682 190493823480046318 146162330702883611 144189785303062391) (.w4 133498812837595734 133529646462341258 0 0))))))))
def a18 : List (Nat × Nat) := [(865,5192893616364225564911069204906000),(25,707813577355208399244646933836686182932486),(436,296747494179166436716541044661554015354906),(1113,39050129214666844956354572933446893579),(2520,21103644616120853966960356576190726176),(2469,314468809353784220463415943195),(341,1282571771842773391699723378699),(2363,519984690276070052547520942482525660512262),(1557,945824880326280690312570978310),(2393,1272668251528490349500530384907),(370,4766861476399872117750435229597702),(1871,12369169715085344664483315926966336483614411412607722302484455595945631756),(1386,275391760534974950953224140594883509039896386250874893),(2758,35354174509956403489257014128107927735907555442705),(1501,4103686968843721709293714581910230232346099729),(948,10160223331176638830689313866017902408084353815624690786454971508511088653)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 359383830306029733 6131914113618066 380771238489294454 152073893641530206) (.w4 422569284697003478 48489723527634394 314623635375990362 349140337647620318)) (.seq (.w4 163329976381287553 369936526313718550 17527772421755266 376413066412491218) (.w4 185427200884943642 58201400721871386 151935720230946066 190492878617645610))) (.seq (.seq (.w4 21322547698772763 108865414523715654 349140157228321774 385274911133605005) (.w4 185427201093871674 197847537635367322 157699875525431809 150097066194830086)) (.seq (.w4 314623635238355106 144013155898036446 195417990705645478 133918109117912494) (.w4 68613741274276110 297771154440792886 162204943997016101 157699772579126006)))) (.seq (.seq (.seq (.w4 16396452269330894 277042594385563818 2467860568281634 116184833464274126) (.w4 349111187895158686 163049021186578294 45673869936504554 184581852688224798)) (.seq (.w4 23714453791646662 115304181485733494 197808633930386662 163049021186583350) (.w4 314623635275460330 185431474407674078 154745861520162990 26820422932337958))) (.seq (.seq (.w4 257349984692273942 185285544494436622 163186511637582906 55526572147286766) (.w4 190492912957854910 210754923747650359 27806831850225826 146160870413636142)) (.seq (.w4 45673869921161310 184581852688224798 6122108833440710 154745861520164470) (.seq (.w4 17528767685301542 254530325438338918 162627122059215610 107456386027950610) (.w4 186830792123158742 914980527477290 163186511603896622 322224112580633326)))))) (.seq (.seq (.seq (.seq (.w4 368908170519843990 193025775421556630 362340421557618578 210762594646567370) (.w4 24277236074872994 334185854107330242 26822786107380270 162767859530007134)) (.seq (.w4 185143445241662486 152073893641524370 150664203994468890 314623635275452562) (.w4 185431474407674078 914795870749402 257344533060621606 185427200884943306))) (.seq (.seq (.w4 189644539966362918 6262824991790342 150664122341064866 199644333067145362) (.w4 185427205225518670 297735110086858022 152067704448946722 107460926029631758)) (.seq (.w4 52578347711926810 270814286988509186 40333417506246814 229766841236923722) (.seq (.w4 297734874789381690 322223434138457278 5710174372824982 346426652727126822) (.w4 200912967464453474 185429494394459198 152073893644407950 45674037681394202))))) (.seq (.seq (.seq (.w4 184581852688224798 47922538590568758 914795871929814 334008524697963502) (.w4 211459920012349730 180743969621345978 422569941804716122 151121488797798491)) (.seq (.w4 166005320280380377 316699973987406258 179374909090237430 292356614755651810) (.w4 149817618665639410 156116893365505014 345546262838313466 345621741355336442))) (.seq (.seq (.w4 385136570183658005 204708911148376626 46664679369577766 344032977160830978) (.w4 200908415001238098 237107558841259070 178390266241690781 107739235525268478)) (.seq (.w4 390206203500366850 95774792204879790 28645570122287754 112522441806909630) (.seq (.w4 204286707250172858 182327879396955834 314623296145265814 177088368370456086) (.w4 115904591057198822 204566541408600862 290520898502071982 115904556787244774))))))) (.seq (.seq (.seq (.seq (.seq (.w4 86063896962734090 107324242731665586 204566515777604694 152073893547021846) (.w4 89728757180241190 224831034691226434 206115478556707394 149958398941924894)) (.seq (.w4 198938687010969262 206151049447802934 177964592307186689 177827251936503946) (.w4 48631092311168818 95775814442362142 52575856539142650 213200093250862))) (.seq (.seq (.w4 6274335539658754 237076987142144174 177681944829040486 204708911148372134) (.w4 185144720819426838 200907405554160786 2468564835440210 304737270308737234)) (.seq (.w4 143627338165985426 37649363379752190 8663638740242726 369373872715667254) (.w4 47780658656127250 774071244751054 179797027068379142 353462393136808122)))) (.seq (.seq (.seq (.w4 359383654093492478 150099179259234730 198938674074817466 230604024838692314) (.w4 200908848634204386 190488265823556670 390620788383847355 230604183778959078)) (.seq (.w4 204564192174477538 111677849342908078 335316911404586278 146583632651555886) (.w4 365851832023847006 152919297972446494 185286553590896030 341398100769183310))) (.seq (.seq (.w4 238204703908634809 94794491816651230 86063897071654922 377395943832488114) (.w4 73821389144790306 204708911148370166 190491598626426638 86353957672492659)) (.seq (.w4 69175673226332342 95915529736882086 92686285728452918 37367484893434126) (.seq (.w4 134338144127620138 116040505217453310 179380346718062486 179794793620250342) (.w4 204568173595792294 150524402585244962 26811348404342974 198937080773026542)))))) (.seq (.seq (.seq (.seq (.w4 80717525885853250 149545088927896870 343331716626055686 78323038726980110) (.w4 314057799061541938 111681435842323538 180360604083095974 190352025068445414)) (.seq (.w4 185427205431827930 28081730986645914 198937080773026542 149956659532335154) (.w4 220476336382383398 63544657507714426 146578096438973494 327295012966174814))) (.seq (.seq (.w4 185145670084662286 185427205431825554 152075723420932506 30892232123061782) (.w4 332915235526344850 185282829771150618 38211909570465974 23714853062509946)) (.seq (.w4 61010037341783822 61723591591134518 150389951742969566 30896111405829370) (.seq (.w4 59326390020544466 11892672158303998 148835703020912786 2467499686302862) (.w4 135601388248305854 149964111188402242 55104213537985446 23714646938420286))))) (.seq (.seq (.seq (.w4 62844019516311194 180361325624366122 200908835589923566 59502586613142590) (.w4 327005648171510245 160092090714885350 59472066542633430 268883659518185782)) (.seq (.w4 185427205225388442 204708919688233030 176982032589590286 179795549582459678) (.w4 314624198013296194 28364108094445078 155024268810491174 259593495049997522))) (.seq (.seq (.w4 152067713018696614 181623410369695914 155030878838953086 23301849136832254) (.w4 150520425311313106 148834474687530362 22871205569439322 346426940347187882)) (.seq (.w4 16541540422849526 278978251190112798 263116046759697978 263149921177242326) (.seq (.w4 29349592585151637 152354595604728186 119279086776294710 377390210100172246) (.w4 69174595216281558 95774792230569886 44693552347417138 2726313659458))))))))
def a19 : List (Nat × Nat) := [(2115,42540427911504860539410723695498854573),(6,10466349813597552467723667464486929),(1828,77380587440192650860380237),(2289,6125631875441971480740319132262412),(1924,10404224882845128286218),(763,5192923316648118157497382130122769),(1096,13798732086115580952630),(430,511844497705349816687708784902766292738113),(1046,77682818890592703426068557),(1073,93089501971846011145191444),(1266,4549624276304659299097210637220726241814102040),(2250,89727433470464672375190066237073178652),(892,90060105614689836203143553005785424025),(126,554657590606094495376942219297),(2455,24181357470128953205334023),(2736,329429556841317495605193202891746844180497),(1684,42013751260288968082956305),(1464,330782949097056700904304485169766487506692545704624174),(1262,296760621522653583109096138950731383545873),(2425,12103625425724302269426441580332914128124678109408089726099463),(1977,3225291882166665573614752010444817),(438,309522188238288806095203033098),(1281,702384679231973619725394562942986279559185),(634,3371829915411547954419093837890884229054154438662166206789755446733354782296499390803851802922091239065790638787791886096032426362466780990561943559)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68330913300285929 150662459970497442 272543031868853350 16959372276077558) (.w4 204566919480678810 185427205178070714 29906912018239738 149966365953818634)) (.seq (.w4 184590111785551926 261005889673073958 70551704601042938 286895536899427634) (.w4 286483069703489446 192742243152629894 180605010283009386 81708650055405338))) (.seq (.seq (.w4 198936981895450874 272541554325393594 190492878585401566 286763329309149675) (.w4 80715825219441182 394563061259118606 89307331869616722 118858819865873718)) (.seq (.w4 190350255556724730 150665552389542022 151934435987753010 110449557404586150) (.w4 160089397733822825 181628899472646198 95355161211905794 177544939500020270)))) (.seq (.seq (.seq (.w4 76915182905789506 422710520294869674 69174646830338590 111680731215110106) (.w4 148833525399360870 149960430513621578 11718744356361750 352058896713978110)) (.seq (.w4 321520334917145686 200486674965267722 118998187255206926 156851997378679838) (.w4 215796499140514334 153056904223332042 149962934431973846 11724937673773282))) (.seq (.seq (.w4 79872181945438462 215828946432104138 182337830782702022 153620979523854098) (.w4 149677993294237922 422710520245716950 71149279473762366 110413977854610742)) (.seq (.w4 96057486976554518 73819640982343866 190492766918090306 24143478247956243) (.seq (.w4 70383776900510 198932819906855274 239049622941246879 65805339587449918) (.w4 181629041073653462 279861187970536838 68330681338635678 123219422971758502)))))) (.seq (.seq (.seq (.seq (.w4 204566090761046658 156851997671887078 97041472692884390 196966712893051070) (.w4 90003769281024270 181203263729241438 70584418197382310 92682115192128546)) (.seq (.w4 69174647026291690 192743398528065498 151934435952495926 110413977854611622) (.w4 180605130542093846 122802853902624662 212307975271810082 286895481055031022))) (.seq (.seq (.w4 73821410573750406 272540974579125350 118999428501803230 190494261528040374) (.w4 383583913773543151 422709712833291862 198936981895449910 92680324142794802)) (.seq (.w4 190492766918090306 16542339276386031 251007215448824118 153196653836571694) (.w4 182331500235920674 48768028815725718 80717929732440130 288164209078277654)))) (.seq (.seq (.seq (.w4 147426575746403242 16542287880460822 127726956668321958 76498790084051010) (.w4 131945628175371490 68328246062419322 199354663101597942 380777221559757730)) (.seq (.w4 154040159734531550 345446408029408574 290558203651631966 92688536184364518) (.w4 190353455400816910 198937974106034310 272541554325393594 422746044025213150))) (.seq (.seq (.w4 293232404777470329 138417950723612874 68893931986947830 152920036741941166) (.w4 149965979679266158 204567593752922162 201046480801699514 193062463062348862)) (.seq (.w4 257901827520528721 24137847200095942 342637542241666386 54537101744473450) (.seq (.w4 234927378542952518 247070164973197938 492583379214022 43427717896275246) (.w4 209354656974832674 205265701986179070 216529412745007362 78328377516558714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76774866269571474 377389677475204330 185143574056741398 97605586566059702) (.w4 150383665096889934 54538596550776134 290558435342750646 151934436277427686)) (.seq (.w4 198937948254703782 180363291544491302 75155622527162 293519196874407950) (.w4 235388429332710702 127448213460289914 179371593390035194 92400008881968054))) (.seq (.seq (.w4 185143574056733234 200905743330512654 290558435429913662 272551046302473702) (.w4 198937973995278558 127449311766615334 295340542399678366 290558787635189102)) (.seq (.w4 73822883747536358 149960430513622118 86594631509421806 127441796547284218) (.w4 422716593478764818 111677449905574946 192885304220130882 23268693099353786)))) (.seq (.seq (.seq (.w4 356850345237358366 42855989034822958 179371065145491458 150380825955730222) (.w4 148841909413155766 152212234553725986 152356054936294694 74971153236142)) (.seq (.w4 136034389727709142 181211531571563082 152913774445273630 272540399079329926) (.w4 152072738265305310 156860041957543214 387382597579377078 321491624197821974))) (.seq (.seq (.w4 37237480588515834 177545742648672318 96619247275280654 307867944042041534) (.w4 265787533866772994 387384517362125222 181344795815513390 111677449860617750)) (.seq (.w4 192744566731775554 122488622389858530 152351253984126118 153063995370702750) (.seq (.w4 150813213403849266 37506869246361962 179369939978096854 360782164305192854) (.w4 150099200734076290 422708678026143634 190353463950379594 272541554325394466)))))) (.seq (.seq (.seq (.seq (.w4 192886609888350430 387385449475417010 87509346761774614 200350541640703821) (.w4 210299645330527314 65378028742444458 636052613305390 331942369535007398)) (.seq (.w4 28641214925313054 86910941981774774 153907110108661490 94930345903067306) (.w4 81563677558905878 225682748232111430 268883573754768202 272541554325393594))) (.seq (.seq (.w4 192886609888350430 185709234252353762 180642689079383202 93807345290121350) (.w4 95924209821880218 377248940058282386 190492762666898466 177541477917038383)) (.seq (.w4 151932490517389270 148835406713136050 181351865253562986 190492766961868262) (.w4 179089375397980235 226242459810075606 308016996444740262 28359482250040350)))) (.seq (.seq (.seq (.w4 6553482591801534 12877499512325126 179793260224259290 376827208572938314) (.w4 183037309319583038 362052860471350358 181626352432125290 95924209821878890)) (.seq (.w4 377248940058282278 321520906359214330 180649462081984070 198937974106427554) (.w4 112947298889340198 73822265409085574 426088172772464926 28359482250043954))) (.seq (.seq (.w4 6553482591801534 12877499512324998 179793260224259290 192888933503281226) (.w4 185708710250353746 68330913361368226 68893631306738238 200350481367509474)) (.seq (.w4 422568850901640114 181348472305292302 181740286103459350 331656444878068390) (.seq (.w4 37233644867223962 422572527473857462 347416019948606622 272678985014776822) (.w4 148836016711078050 55212860263568398 12597704179131234 55706591278596102))))))))
def a20 : List (Nat × Nat) := [(1638,4460477109130277254782048695418753409061314656),(844,329432215256709580584543126933503294406795),(784,4543767367087493384031510687998048),(2407,3178090332975662832216708754909626625262166028),(3003,4766920914449154544598030432165984),(308,19914877885077095750167286910088311874132845502481),(1371,4543764891207414754723614703050848),(2752,4543772320359066144559370203127904),(621,4766920915960570222152136537497696),(1483,21376959426187146342859747503556182584832314023953),(2578,189338453052722027558673948848784577539129702906830865),(1617,1434583461769318052340124804870063882538767355184851140625),(3027,175120051485512457228723109863656640742755049373122577),(1997,1718872681724848711628367108813868081188023099431412659377596239396881),(395,6516037180827074786443851649731143941190430768995586062947997319361052677)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 177832414389536301 3312860871335734 93805970590213778 68330153350733382) (.w4 10074342212841294 200485218684962546 321520463831576298 149256648496977478)) (.seq (.w4 269307070363674674 198937982614443298 351082589594555686 292950546610753698) (.w4 318985144623631498 181208915959025370 322926769115169550 493549730472302))) (.seq (.seq (.w4 12183922435096594 376835699812008978 68330153070364966 377252685312235846) (.w4 62558120925932094 268884514485113082 422570422923629602 185708710250353746)) (.seq (.w4 180642689079383202 153619540671141398 281940953996136658 422570422998336734) (.w4 193453304102490274 110700052668419174 68893871824898018 73819615472069506)))) (.seq (.seq (.seq (.w4 71852374196688162 27522508352361766 9508106621621182 307164170655568030) (.w4 61858814375829870 37517237589976838 269306718283698478 200631101673772606)) (.seq (.w4 149819598467437582 209181820000080082 177543229960425650 110413157445995622) (.w4 95918085388703534 207238054129500642 333770466691323654 269307070407316514))) (.seq (.seq (.w4 148836016711079074 24006279476220154 180647443357958154 426123743745742358) (.w4 79730216029465361 90011525940713646 77759594842229418 68611610844277438)) (.seq (.w4 86063596287233126 16966205447541750 181346062828896726 149960348794951190) (.seq (.w4 190490443392030446 308006185927875251 356569286607705078 86102229688456206) (.w4 16967184637303473 426088757158545806 192745524545261734 200631101754119530)))))) (.seq (.seq (.seq (.seq (.w4 345304094330916998 426123743791354894 133776529929215957 152353758122676414) (.w4 356986169244718070 423697912014512994 51158547639631966 12736938513997382)) (.seq (.w4 52847233967915426 181348459612808790 200631101673774566 181626300853851150) (.w4 269407045425501718 425667420575173014 181204015326634210 73820182209570578))) (.seq (.seq (.w4 272968684563271866 150097048888873974 181346062832181046 200631101754119530) (.w4 198937982584165390 252982521486873894 68893927650432850 193033012650251626)) (.seq (.w4 16964354271555310 198937974032896170 81703938291602758 362862840841965754) (.seq (.w4 6403732967754126 299847302762533098 97604031767053790 185421712097742606) (.w4 387385445264201070 268884458427582862 191760667070632082 81562848513824050))))) (.seq (.seq (.seq (.w4 86102568880379414 48765550464401745 2332740941579742 339675491524645026) (.w4 22879086992761738 149819598315651434 320143720653721758 6693597406501421)) (.seq (.w4 66787180929582378 220008032613892238 289713649761460742 138277453635191610) (.w4 376546910402711514 378376815705265510 179062112001397794 225960954765717286))) (.seq (.seq (.w4 289717446465751734 136027380424970154 123217773530909298 20905759935244750) (.w4 133636007068238722 31636563914992130 181204165622441389 181632769170152858)) (.seq (.w4 362760275949589834 153617431855567938 68894863985027586 180501711124106670) (.seq (.w4 200626802431562786 339429450855290390 353456510543129 141094879062467466) (.w4 36666713656857918 153621103976584170 123358519800566058 136029025409903054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133636131624654150 182472564229218866 180507375910457886 200626802431691026) (.w4 38673438349136930 38642067863184813 123217773529205834 378382137329913558)) (.seq (.w4 181345762379240806 210053194776646982 80717929620508894 204567507825529834) (.w4 190494261612057614 42017164862065739 143481884622393654 235811204400746206))) (.seq (.seq (.w4 209351663412520478 179096122839604214 308009394292590962 28359482312828166) (.w4 191338463267459262 2326766498157898 93812095334682382 120966798395379538)) (.seq (.w4 204714245371400154 68331622135043766 210061273575402278 149676807966491666) (.w4 81703646130803230 152072927291053070 12572682639051850 48765730852241414)))) (.seq (.seq (.seq (.w4 2334029434525546 149260312121510986 163186236782612638 198934928890857718) (.w4 229191122414636107 148839705927556570 152220416542939507 4579627328283938)) (.seq (.w4 356430512146524967 46384863186456806 70383825518778 185428781302874478) (.w4 148831012877837234 81562848577392798 80717929781989562 362897155408893462))) (.seq (.seq (.w4 198944261769209606 153617595081467979 68614175226799646 84659163465064778) (.w4 204706815288871638 193027123900913334 362897122270584898 210054079529552998)) (.seq (.w4 191619624711557306 81703938291995966 80717929662321642 212132990813410838) (.seq (.w4 2332740789666426 30620674060031126 12179533364134890 7248365088473426) (.w4 212036126704814 185562569523145158 149262335066973622 182467272507461854)))))) (.seq (.seq (.seq (.seq (.w4 181170936658466374 141097091103926514 34697192081658918 41456516985458998) (.w4 324757529139288666 25695236740416082 6403557868109834 177827350608019642)) (.seq (.w4 204708769409601758 190492878632588302 255513585379218987 66781344995147778) (.w4 120968413390373006 62423211782510598 120263841106830922 181768597419791666))) (.seq (.seq (.w4 199643147497974030 69176235834675034 192746233388273074 308015540429336390) (.w4 192891085274556486 180501951459824966 16959986211422274 177826393078826050)) (.seq (.w4 149676782181619538 181346092829971786 190494261501170666 46384257772197455) (.seq (.w4 42010142422008538 369793297790993566 138280674934460650 123219435658086318) (.w4 204573486740613582 362756388970504754 181345822357792174 81703964061406534))))) (.seq (.seq (.seq (.w4 2327677033059686 38351483154531086 210056128201170510 81562848512905758) (.w4 339429450964471966 152350369451021357 253129393221473294 6545708439118190)) (.seq (.w4 12877864584544262 339398265321495034 36662955384837130 177830146661745122) (.w4 80718423659583314 148834470299502862 149258177505992154 190494042560073886))) (.seq (.seq (.w4 133353076202047763 306880131489928238 190495434130920482 372789553036042771) (.w4 153198157009584342 267338656843890690 181490356579146042 237355039123506138)) (.seq (.w4 191760667070632094 81706433504547038 378376888719839462 138278273948387246) (.seq (.w4 181351745045596070 204568010428847462 271277870903825702 190492260332508487) (.w4 42011933442474971 6099 0 0))))))))
def a21 : List (Nat × Nat) := [(2494,2515256502544354049198083685982213),(2497,37222562553574027183916045574441508881),(71,304927232438915573124092404777770532708369),(1997,37222562553574027147072117365700534289),(2413,10749914797999785829566063069724679),(1628,370272079535285114717127692252993181286406),(580,67707225312206279836172305),(2180,1853627985684234604478279915748528629375822278010808769574483750420512),(2648,29233222131601694418890713410729211560080905068570),(1362,1961761928923388153309140862255075832073096395687268319249),(1361,6004281563337040531560664444100613),(246,5172640919739737421341886709842090),(1524,2629929)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151927383747273185 70582038847985619 305228969937928462 149965206642955325) (.w4 14988785522617663 36239905399571614 214277432406255034 62561380628237170)) (.seq (.w4 197535250614390414 185849971693791858 150238830049693906 271271930907563302) (.w4 7569216300187862 181631377428124717 207101538758233962 140530739502452366))) (.seq (.seq (.w4 377248922807242182 192886609917585982 179089504220680398 155023376529425330) (.w4 7529457813232218 20483418451412398 191614512597407014 644419054272738)) (.seq (.w4 52848548231184394 237358462400014314 33284645776851530 182331087855223366) (.w4 149961676168042054 181346062939925166 20518001565958442 13869005627007893)))) (.seq (.seq (.seq (.w4 19639938720793174 42010142422008218 149960430298399902 369612429155964066) (.w4 131945628377747202 370360117431699350 181201700316450194 28926340763423678)) (.seq (.w4 150801097119564546 181344838642500142 200626853967371750 190493703127105834) (.w4 68612053513568839 220050027461684162 155026073728388806 41878566136779806))) (.seq (.seq (.w4 3309519262519658 359518894067486862 118996374971819922 148835703047917838) (.w4 182338312054444254 220084060822115910 251572343096028885 68332261956325186)) (.seq (.w4 68895435236649534 190491920811502050 334190423928901595 493670032409430) (.seq (.w4 41166984545894402 152915917658722266 422150786247397566 315045538626736582) (.w4 31460294189980626 163195294983849298 91839889133338630 41589201597044346)))))) (.seq (.seq (.seq (.seq (.w4 300276310030885482 142783711734334250 151934324360677406 183175727533856318) (.w4 200626853953737886 384429025909746646 83809799398167842 68893927924500374)) (.seq (.w4 150805645668854242 152919499686217134 252381859488666658 134052644722381034) (.w4 181208915793482038 347411355772595930 183037309274095710 176983514252514462))) (.seq (.seq (.w4 380485885103768134 51162679240235118 269305850618778638 138000027731465510) (.w4 380488449463617430 349244808386383586 177827346594205966 347411355775872730)) (.seq (.w4 269306718036361998 51164199662851230 152911906180633614 181599424061051158) (.w4 66080255968352830 380489347111782294 269306718238215946 20482705645307310)))) (.seq (.seq (.seq (.w4 421901619098882298 14575574962078713 359520414494950010 51158397131882606) (.w4 41165717530117875 135472706875762238 177830035098373522 180642688949749490)) (.seq (.w4 160101776023785227 250592712443499478 47922074876974962 70375338613354) (.w4 41589201597041202 300266345706758762 135465362522309418 156854162318361822))) (.seq (.seq (.w4 151934324407611098 183175727533856318 20482705650160798 95924209821878606) (.w4 220054575767555874 200626853838918590 269306696606093502 142783995343606010)) (.seq (.w4 180642688949749490 323347135092395995 181203246562746458 209912066466319014) (.seq (.w4 76493769206737378 153621413284350570 202597784271655862 71715948855754846) (.w4 49904253711492614 47922719286830174 211121265250846 42011418357071874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142779446843081890 20482705535341502 200348033235227682 182331087841596994) (.w4 180638127667091014 58758697050150182 213007921901404582 51162653308430314)) (.seq (.w4 255938946026341967 187256762466116946 255972120327558342 213010821035004917) (.w4 255943249602881514 48207157534987242 354075169587618 252419091358224746))) (.seq (.seq (.w4 6123599346337198 75056954937578 84235065616702874 70019239174670502) (.w4 132234795591608894 69174595158871674 94366571212769190 93804402967120502)) (.seq (.w4 126456728640625270 268883513599660334 269307070407315706 200626853953737810) (.w4 190492762646975502 181764697716460587 213014742199243766 268885132821994502)))) (.seq (.seq (.seq (.w4 14713190178821202 356419302020415670 272679203711160590 151787097354835563) (.w4 301539472801469470 84239089950597166 70019239174670502 68611628024140010)) (.seq (.w4 93945144750579698 268887744074812090 71852610451084370 269305262150191666) (.w4 52846937620812726 108760406860179346 179793316081770913 211042269986491410))) (.seq (.seq (.w4 177546464205934754 50033274725272886 153625845593735178 153054937082565646) (.w4 425379365790190611 355860226208639446 188239708689471542 183033770226685154)) (.seq (.w4 71852610451084374 269304815503872950 356419302020415850 82122482844635406) (.seq (.w4 62002674187670755 397344925594095226 201888247259137454 319267972545191494) (.w4 200482710472299746 200626853953738090 12744961226904502 356419302020416858)))))) (.seq (.seq (.seq (.seq (.w4 394528105697841422 148838219805034546 156828788591888378 96796809763956622) (.w4 73115451002399553 148412468338297998 140391174549220786 236234593777689390)) (.seq (.w4 138982558414087322 181486456643717246 179381239938618594 231729761539003350) (.w4 287459161383701082 71852490107719814 185849439102635318 192751623413901998))) (.seq (.seq (.w4 181344920405089766 52565454077367774 52846937636149086 181627851368245138) (.w4 177827234728315946 190492878613980758 150246689857381227 135182551943156022)) (.seq (.w4 357126906613929582 149116155874977426 51160231339430958 179378250483574794) (.seq (.w4 188099666962487150 68330144458936342 148839628566497902 71852606169483826) (.w4 192751623345999158 345304094339046886 6404004727690274 22876265042084690))))) (.seq (.seq (.seq (.w4 182336293218222090 153620481220482630 266597990773232566 281693786109579498) (.w4 183032735322545626 6403944601556030 153625845593735178 269760833766595591)) (.seq (.w4 425952563427222329 152353062194451486 266634436866941306 153057561537745258) (.w4 272687480389573638 179380934931848690 144894984619887970 69174595158871726))) (.seq (.seq (.w4 93804411557316502 331514500503772326 210475866808586782 12737440656197170) (.w4 381193158715049598 133635809372737786 345305309704424758 269307306837354386)) (.seq (.w4 148835703047918606 196967541809809970 360324068493431054 181622920638169914) (.seq (.w4 285493878748550134 181202387566536742 307302408274252318 181766226569398530) (.w4 393302402701929262 153619510636648530 366319286 0))))))))
def a22 : List (Nat × Nat) := [(1524,27916607423929316416763223744096575520),(2168,35991975781800827729523563437529342837731543474203),(2895,47190413328152204593480999255509557277),(53,85404805488628922180396592532251992090),(139,625328526401566342513865674351592990687561544306656329733),(444,15121570923363052207422786696466653189),(145,167635518846050962059668261451979518833020665115967519),(403,15121570923363052170479758953146474501),(778,23112492604183042436772951920326958398296239210528),(2803,22107832907119960388779852427690109353663564349470),(212,39050616146024869345908938938186563616),(2794,440989655220229429318734216562143885932897132038266200661176459751202916441587743)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119279172536052649 71851128697065638 382563318957805270 95783184570978234) (.w4 96620364097457258 42434292178788403 65803501032243554 285944605303047894)) (.seq (.w4 93803621559511637 133352393212370902 370890104653418266 29103288982767466) (.w4 331368136684540989 287704331918180442 91835860806340086 134204832450677782))) (.seq (.seq (.w4 2181433382347934 201051987108499594 181345818177771046 152208064094212322) (.w4 190491813544267910 152922918664315899 222867539158963126 152072390244894086)) (.seq (.w4 190493733296210190 337842245834022623 64820743982753694 70809018238254) (.w4 324053635536199390 179801021271315390 152216318909420586 15411044922233058)))) (.seq (.seq (.seq (.w4 321481329127264798 56226011995909930 200622859464156918 15415309955966610) (.w4 145033960290488602 381336975878589034 179801021384168382 29063165397111850)) (.seq (.w4 152213840738721726 192886261999806198 163185588083953890 228634076798620966) (.w4 68332034301963110 133775198320658334 118717957871052982 306002567674138382))) (.seq (.seq (.w4 202879216246654774 349667854274468346 152915363633628202 149820590545906618) (.w4 152071501212090638 64960681472398630 64990111708683878 154742747540428721)) (.seq (.w4 181593058916372642 378379250847129150 349671629367607298 64955915191916114) (.seq (.w4 392595407993766942 176982809774984930 177822647617258234 149820590561234702) (.w4 150801432115347726 182294371244380390 181174346848085102 328134962448502542)))))) (.seq (.seq (.seq (.seq (.w4 321480079162675362 37518929806960338 39763067080741026 27525872187518227) (.w4 366703360859643106 137434888663536682 68893219012546394 153619089684891554)) (.seq (.w4 380917606848467194 192744635500534074 181344808700286314 192603824859452446) (.w4 113755197235466430 135188010766771462 150380126039641738 177545884280103922))) (.seq (.seq (.w4 315615304866005022 359237999161583374 68895688596065462 334326570430441970) (.w4 12597304478997118 14566336488474386 51439653225431430 180648628906300998)) (.seq (.w4 152072738266091262 154881895986434214 181205050461848682 190494068291208770) (.seq (.w4 14849598194618111 56936661643240386 39758630536282222 776054674265382) (.w4 315887197445621542 36671528436838070 70749035630758 39763067119805898))))) (.seq (.seq (.seq (.w4 182335142145590291 70748882935886 200622503123035594 180642096126821814) (.w4 356559562794902987 180646953709936718 177506058226307342 176983308231312162)) (.seq (.w4 192601587328295770 214032348795049322 70723094362916821 73117791881856918) (.w4 118995730716887626 160094380095901830 29489084407284154 149819680026202298))) (.seq (.seq (.w4 350933714098131982 29525565882307614 155025210448093833 346853877377339562) (.w4 71567828348905442 290980175602324542 3871124915950582 350933713982526398)) (.seq (.w4 149819680026203166 180642688816976178 192639039386883426 68048536328013705) (.seq (.w4 346852039030277950 182330958868842222 56939010987730518 154042668012471734) (.w4 149820483299640418 285733856795103538 132047067671494766 132367961007393354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 228207931301236830 135187147283957890 122233534444671934 151508607225106578) (.w4 356510313680582 51158397324166622 163187306115309126 180647104173776358)) (.seq (.w4 252841680908292366 80435771774929110 301393366499133334 105065223197494954) (.w4 252841680780498214 69878609083173078 132090647726851990 181631287341288362))) (.seq (.seq (.w4 105101266528703522 202320694589065097 154745367620430878 62425449376189354) (.w4 151509393204511850 156852031890593342 65233352758460834 133071996224735118)) (.seq (.w4 382319703059009786 422569817262069094 206573261955208226 116040806024940753) (.seq (.w4 144893683174148014 146581506742620170 384424692300583218 53133068336704470) (.w4 345304991920753226 200626823893165970 180649462111475046 153620979495669926))))) (.seq (.seq (.seq (.w4 190493677400559362 351221236545130243 154881917329941994 65231836650733574) (.w4 245946468530946339 151262230559130558 241154096470229501 187393414447468710)) (.seq (.w4 202874062583828726 151227316844960454 35115066383995422 18790308004430114) (.w4 35819299265643850 211125559951370 65093083437008702 39762976933094086))) (.seq (.seq (.w4 65658752211420886 348541056748652363 190493832101565502 154043814635148423) (.w4 422573176058226062 153901084401144978 353593933764238 53128421225465310)) (.seq (.w4 262688624481961279 152500555877779362 380947010016973882 69463144002819565) (.seq (.w4 204704774968903590 352119953134886 280705806055973286 85362816597690798) (.w4 204283391448259038 190496516387047486 150096911809681887 380350245780127746)))))) (.seq (.seq (.seq (.seq (.w4 197529752990198562 127444906088271490 111677462795849890 187538413567417930) (.w4 204286114545341802 78047545655924006 16545358712738246 95915229065449642)) (.seq (.w4 97040600671921462 123361096626933950 376554697459830190 194290286811485394) (.w4 190916233552795030 180507650823753866 152494718835299390 204286707223041182))) (.seq (.seq (.w4 111677462795851454 74280022856375882 188799359975760365 344219215803913474) (.w4 179369935385992149 346151104854164046 16547158394087038 150664126534062534)) (.seq (.w4 190914949316544570 163187748514630310 260475977700152230 179369935385992149) (.seq (.w4 237640791990665806 160094457457223278 150099192170489398 69175222420970730) (.w4 123361955759330214 153619119766178502 163196402939924842 71576560134990286))))) (.seq (.seq (.seq (.w4 71711670996374930 181208383396974818 179797675543306442 204286707224486638) (.w4 198937037743396542 191197708487559226 144085817076157094 226911268948218789)) (.seq (.w4 66785412329705234 177827346624226038 235527152529778730 118716716832592234) (.w4 68894863985020598 192745524718669230 204286535456723978 152356462682019510))) (.seq (.seq (.w4 149260462495436942 380343064600450582 341780996919201926 190492878618825886) (.w4 177821913427910039 221315243399906362 258892582164042270 132648847664418298)) (.seq (.w4 68330170227297618 70722763365748074 378093416535230366 181346505261260182) (.seq (.w4 180498021507077478 149111749102999214 380343064569519718 152354402253607046) (.w4 211297497586714 153620640217114098 248223014 0))))))))
def a23 : List (Nat × Nat) := [(847,2620642488226042160129696337866077042484248607),(2060,42373909244470192757115057929549103150),(2031,212357300988679685222823113786122597294109),(2709,5132048863734916519061723748343947),(206,21103786538512370496821756987556732945),(2493,304927232438848716502919995938627702202385),(400,304927066285421048142582101060288046686225),(950,5132048865548305248483667577528459),(461,1416228001497106810172400521956796521787801605),(1516,85737781903659253252410089593832185882),(2331,42014858051412695095435293),(109,20463331322018652756065219165439614826867562094609),(2884,1427420576919693310207806884017319765663277085),(959,2497962516708063992407753367931794408863932433),(1943,20463253234010124938745123693407694046424364998685),(260,2596462899285767218587434475577373),(2418,179610789498483536364548911529002736238979415915356189),(1520,3310358003697744129087670552600376469424613771000853102641),(1368,2676409326471143025089741494140551013675032605),(365,22016366368013767700463351201807919341306766647325),(1913,22016489054784784992592563458191965202078729986076),(1467,35818550425477798656533522720035822286094076770701558262039349995432372433796847032038332299181490181),(960,14466872607951012183343729967808892719078053664843185928198894290160795672),(72,948300760404864961660043124763),(1074,511843504475768857932726244173395911761945),(1713,3211696618202674545755686036550324012596789270),(466,167634970704948333012646097429513109145526201917718559),(1313,4908868073226183578055171356868614),(335,483219406216347262295094585423501749346335),(2706,599225548046520539919355560021),(2140,4315523627134356165881720729939182160790536282),(527,329430553762287095983681096519647509069853),(2445,1182070177909496838750712907285620341331820551),(1023,91056539789120405993518477374212702272),(1688,6004147900270983846515309342490629),(690,83235338144589255613749404773553942413225521061024920428333382669715512623109),(1893,2620642488225393009117385845362737442371805189)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 38494630355735541 123226801527001306 181346496831498694 204286123135276390) (.w4 185713546213130654 181728457729184930 38494183771539010 3172020290261994)) (.seq (.w4 266491001974627910 253120923466805086 118716716573859430 198938098577772246) (.w4 148841501084948142 341780996956422322 190492878618825886 218085676806741019))) (.seq (.seq (.w4 185427230978544158 38492907969091639 272690366450575486 218075201446021378) (.w4 181346496620205374 198938098577773926 341780996926936750 49751082411299998)) (.seq (.w4 153619510821978114 4433408064197926 260580109199278230 119982473712444558) (.w4 70722759068157870 148836128271304662 118717953635849750 260613459479957206)))) (.seq (.seq (.seq (.w4 149113604697952617 185427712034672870 222583319470702759 329264126646751466) (.w4 260580886689030694 6268700359988258 185849520900866054 70582008694901354)) (.seq (.w4 153626575689023654 71846932473122094 204286535456723978 156824699783023166) (.w4 9506968429076070 49757679511082430 119982756833984866 68330170163068930))) (.seq (.seq (.w4 71289012106111546 70586535669214042 177824077963928758 185849520721170662) (.w4 153619948664984934 185427149270617814 190491006030255638 273804919122466899)) (.seq (.w4 76027548864742 190492878584359482 38080715664556159 181626399705862358) (.seq (.w4 4438017905465894 152916828402548738 123360224972578886 69456061591523002) (.w4 71285709067585430 378093416456587226 181344795864536758 163188740732425298)))))) (.seq (.seq (.seq (.seq (.w4 71850566017028366 204286535456723978 117767906823572030 126601065463228457) (.w4 181201618708409238 150801067143531954 187255895075793358 83234322846710)) (.seq (.w4 73957728517955142 150663074163394594 150520936462751826 192745524558500070) (.w4 198938098577771822 181593230718211758 233699231703309814 9640614897723590))) (.seq (.seq (.w4 150664126458961486 123217773540737786 192745524510403022 204286535456723978) (.w4 364404837180446390 5278405682464358 6264229150529614 270990053155734194)) (.seq (.w4 37800881503151322 152213308119264050 183175426949845126 185849520755250266) (.w4 26815046487577118 198938674139304886 423978492276348198 426654026286695474)))) (.seq (.seq (.seq (.w4 49759057997398106 70559913280162 9650948634640390 148834539081892602) (.w4 185708774674734554 177545029669033122 150665552410908754 145033642161050918)) (.seq (.w4 153054172731869146 153762842127175858 148830708194411570 185427230978545174) (.w4 12457503316577582 153762892944610598 38216990730817790 290701182959555626))) (.seq (.seq (.w4 132648847430199758 68330170227297618 70582008697653222 272970084785654350) (.w4 204562319451171634 183316164356673670 153619948664984934 222580935800460214)) (.seq (.w4 73259521476462578 198938673960259946 58764998110450982 37234808947409262) (.seq (.w4 235529660841011242 70584439767501390 68893167472938510 335452470327578030) (.w4 71567248721510402 148836136695697770 180499451800130594 177545029669033110))))))) (.seq (.seq (.seq (.seq (.seq (.w4 26851747030308946 181210200049917277 181628706131087634 195701024906093410) (.w4 58336069269001674 132653069537445154 120823140195568978 380345147551587910)) (.seq (.w4 71295059165652466 70591388982249434 149254290505016502 181344795864535270) (.w4 118717953558516894 177545029689742346 136025043980981934 382563391972248138))) (.seq (.seq (.w4 262550120385548282 150801084376099770 181206450731159238 4020744633258986) (.w4 341793929060089990 49759058216681802 181344795815510370 185708705955255362)) (.seq (.w4 185427149314266274 136025043938775582 190494261615465406 127871873187091523) (.w4 334467316288002498 301396579304804650 6545708519460206 194428855259432878)))) (.seq (.seq (.seq (.w4 12881240543270282 152918627990316214 44263402836530346 121672345594167298) (.w4 148836141156208870 118717957859906594 153619948727112714 136025043999724470)) (.seq (.w4 204281282704640586 296572786587145750 179375471731609294 121668694737617970) (.w4 177541159917129498 185427149314267218 219099319327461918 179375471848657909))) (.seq (.seq (.w4 198933575844693042 361355971959096059 179800462991626602 223855896818943986) (.w4 179372748860236266 74102099513118950 106473336656957622 192886755899279270)) (.seq (.w4 378378280215713466 198938098577773602 50288474092410542 362610884319182870) (.seq (.w4 185427235273507474 28358763913908406 235677944590439414 54120752069155130) (.w4 6264229151314194 327848647224655878 359939964209014030 183037309282882602)))))) (.seq (.seq (.seq (.seq (.w4 118717743104988246 26814711449063674 130676860423574462 378378984652871150) (.w4 163190651986056202 204321462148339222 235535240082166121 6686450295579490)) (.seq (.w4 635421096083586 130674773112848386 359665717497365170 54401556882593262) (.w4 204708211021255922 180501715395613710 188699600935916694 130681945629855065))) (.seq (.seq (.w4 219066256667906410 318704610220910646 4715085975847242 341792597620228098) (.w4 204708211016799474 351356652380557562 185849520753153106 198938098577773930)) (.seq (.w4 219067771709396262 12174499404255410 183033697085227682 12214790523786326) (.seq (.w4 318703734112197621 130679454496655270 359660679528644622 356844589739344494) (.w4 46656120527198086 193866261724202218 148835651482621334 119138950565401634))))) (.seq (.seq (.seq (.w4 180501715395613710 351392137474675862 132367291088184437 76492918781316522) (.w4 148841883543865474 74104204117611878 132404605593127498 150099222139310621)) (.seq (.w4 179796928279809714 234833317677433634 194433532583543458 181625789782886458) (.w4 180499907052506830 421410391919891606 176943078065899390 371055262165051398))) (.seq (.seq (.w4 190359390966321514 116887172177662138 192745524718669242 204568010433434634) (.w4 387390971657950502 68610395471547834 187255895089417642 71973226882330)) (.seq (.w4 181205059078134290 136026843511197398 192745661975826702 193871823886946578) (.seq (.w4 204568010433434634 150102764592793658 28644865859586158 23020429997707454) (.w4 134615422666350502 71534726 0 0))))))))
def a24 : List (Nat × Nat) := [(1549,473720246891551680039843010966046317428741),(103,39050616148492589765686779080830353413),(1851,39050616148492589839473755375668559877),(1556,4766920916563409642829581146914821),(190,73444390569146009907074075056528531485),(173,212356802183338216282143716149018180689925),(1451,318541518020725446709060212066172243542021),(2496,1373279898141937174636745428309413275437916437340433391621),(940,329432714325722386763593469211375958056976),(202,4612194981814492045317),(878,1563321320023664275410947353196448019144447111627597520901),(1453,39383146296044697767826167820567674885),(545,4572886108942279056868590710040953347788559059436898111972434130859674498370513187700016962445317)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68892437216561285 152915269307542074 150530290999567630 185849426236740642) (.w4 193871823849985386 190494437691560970 163197124610660027 151645784052274154)) (.seq (.w4 198232822020510762 150665015418754746 74139130778686870 181764475243142945) (.w4 81138097814052910 88174388315097014 180501401704668262 92680422891132054))) (.seq (.seq (.w4 38218896644478246 51165883272201582 133351439708003910 185427149384258966) (.w4 179379655116233831 287881940639355050 95915491188476014 68897329377249406)) (.seq (.w4 380495312739305366 156857331761486950 322786031627076386 12737440650692414) (.w4 52570118383009794 200491429488428510 194434756549350414 192886399464182034)))) (.seq (.seq (.seq (.w4 190492788424119306 146160196234941847 110980037435658546 213996235756112450) (.w4 350800621648282034 179805037181338990 290976988596999230 213996235541418266)) (.seq (.w4 408501226642407858 181626708772717934 279439701370145026 71006222857078742) (.w4 130395385411340914 382319415296331394 148835776080060406 190358501990798398))) (.seq (.seq (.w4 73119041698731378 97469453156421670 154046060935844898 180649462111475050) (.w4 111012507345947730 68902539055933921 110974432382748574 148835703047915550)) (.seq (.w4 422569817263117682 154046060935844878 83958313919812902 122657301836269470) (.seq (.w4 156855669864605398 290980321472219714 194011277186765082 180649462111475074) (.w4 92431353543824779 146300186251431945 154885753090280554 62003335612533314)))))) (.seq (.seq (.seq (.seq (.w4 109006637361333782 51163886127877130 65233778101921062 153625166988902410) (.w4 290980321477858882 177546154985328922 76502324983046122 83952422320408514)) (.seq (.w4 68611610867337378 111818857312627522 179374526797914158 71569554847371410) (.w4 194853880974739486 196973782424557298 422569817262069094 290980321473664290))) (.seq (.seq (.w4 200629611293118686 202463002947065126 88175895528808378 151930673885941922) (.w4 50068888388175278 151645775724221397 178669555331793951 392412434738911722)) (.seq (.w4 37227404445026206 193731910922866902 149257640500728062 97501708448369362) (.w4 97465291565499217 333905229529944606 208225183647598426 336152704434120294)))) (.seq (.seq (.seq (.w4 194856599664264766 35958817030080170 52848543932940302 334187477601812778) (.w4 196966803266151718 192746108670120994 190352927076717930 73126021008001010)) (.seq (.w4 290980321477858462 200629611293118686 391993791534535694 182190243157970474) (.w4 37230483049387302 386688281774197434 135887927133678310 206684667889423654))) (.seq (.seq (.w4 192886609925971862 208335350665516510 37232412351343170 151934449128771746) (.w4 111968464009238174 68893631294152266 152916815342938870 126464991121478950)) (.seq (.w4 149824872653984806 97604409723130790 68340083081154750 141098014680623846) (.seq (.w4 200627171777121998 150667807182754022 182893002789162774 200350026100970586) (.w4 334182778860274026 190494308812919970 181201189415064655 150803167358686134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 386406575069402090 190492337459368994 145737236242934727 206679317533761742) (.w4 87480016649524530 181633761250707506 52846937637196878 185854064969191674)) (.seq (.w4 196968001385468962 152213712023785742 272964505710169198 151967116459184350) (.w4 182190243124947685 272825155346436318 190492835682915374 177548100583459951))) (.seq (.seq (.w4 156852770439764834 308854480887811474 213293193541914362 1478540637702006) (.w4 70383990277902 410884199088592122 62005371506860778 187111832955595118)) (.seq (.w4 119984827146899682 151796129410518866 145319816986170338 382184136582956966) (.w4 192746001464366834 113369473582039146 179375471598445490 182195126543780998)))) (.seq (.seq (.seq (.w4 181346376391528678 320359419278990922 150519557985999714 213298480757419202) (.w4 300550509195764478 240318506316798466 36843850849518198 326306513239479325)) (.seq (.w4 36807571514134806 55522878357963774 19211390902011270 348677129548005386) (.w4 181627439198184938 200344502772241770 192746001464366658 68752365583405274))) (.seq (.seq (.w4 376404527942405770 113228774832804842 386398234041319530 182330061341140482) (.w4 200631101757396002 325601630871590182 163195243390243766 148974288757788170)) (.seq (.w4 412009029514364806 59049574774808030 1338614922684526 211129854919674) (.seq (.w4 207518214731006682 326305924971954962 187114796760764694 179096814089470582) (.w4 145315453361001406 151788823713090706 69457612096739058 68339683875293094)))))) (.seq (.seq (.seq (.seq (.w4 352206012181186482 382178214058469834 192886609917580346 153620979600658658) (.w4 190492835682915906 193727732055842379 143206706159618006 209634297934448666)) (.seq (.w4 381621624723542018 70724176458223638 94225833724413870 109289555365268078) (.w4 250588499104434914 152213475782892098 200350026100970566 52565454077362762))) (.seq (.seq (.w4 200485240292058394 72273006099370286 31355088915469238 252980615473080193) (.w4 116884646675814290 72976818106730398 386399191764240958 181346509558191862)) (.seq (.w4 190492917242204430 101685874382247671 324724566340607254 217939158469518214) (.seq (.w4 261987088907569030 123499265691159406 382324878492243618 31324126455600886) (.w4 412295890534207850 181344877571408962 196966755845084518 334608045216831046))))) (.seq (.seq (.seq (.w4 23997526347683390 19775229874472498 185854051822141446 141094054579474702) (.w4 56547099210745414 153058819678601549 149676786546315806 381471047492243442)) (.seq (.w4 183033748782130970 200350026100970582 334182778860274026 154746986770666658) (.w4 190493664510544894 249460765215852795 384432367407270878 80859496079370866))) (.seq (.seq (.w4 196968001385468962 334608045191008486 141095446105232962 80894684837514238) (.w4 143768324487322221 145176145993605546 384436241410105238 152916007851332642)) (.seq (.w4 352292731561254 153620640355386846 190492496337770050 238061320932200439) (.seq (.w4 68895383703456038 381480771263335358 394843411067250458 192745524443291206) (.w4 200490763589325030 141094054579343630 2468618243070 0))))))))
def a25 : List (Nat × Nat) := [(467,7748509380522902042868842672644127),(1381,2642943232261254836132675485500387608047755269),(1985,381672436197902585946982915557371163221158584170717323),(1378,2609492115959104129914761098355888955299725343),(656,4259788097026581366929741272015800813966811167),(1094,2620642488059787231277100813883203223076733000),(2684,348491517778329173069277983472077848494084),(2021,2854842515467923411065136057761452769927618565),(795,348488194343184535577755319669664843890718),(1938,2854842512476795262898292261840197533317709828),(1861,72784035944131775217541728129621606454),(401,12857067688862149807527887311970668192645737689015487681650693),(1021,862823206970644326182568067123711328267280314873074837200213029150725),(574,105325098507158731223268452864815973406798954525740838513979899909)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 80894684745765865 93102248870087285 71991084413161446 236514136074163110) (.w4 177827282273116586 112804535142784582 177543638033434874 14713181730705638)) (.seq (.w4 70998006104074 153620640355386838 141093401701848642 75226727025972202) (.seq (.w4 404412005395531734 120403496476289890 69176042560620518 143204794729959410) (.w4 163187319036513282 177831912139985258 181343696267058758 334608951426487654)))) (.seq (.seq (.w4 352039155603006 153620640355386846 141093401701848642 126457612234102054) (.w4 177826199833483886 190358201516361622 52846937628545014 6408278209799450)) (.seq (.w4 152915926472924742 200344502817334566 394880021360088422 108161740025179901) (.seq (.w4 200344455753699542 334182778860274026 154746986770666658 71567240105208791) (.w4 192886610104756966 334608045188519390 149961907871618626 80013042841654566))))) (.seq (.seq (.seq (.w4 86213551062321374 68893369299045830 203869000398735254 71571225676158658) (.w4 16682179260260946 163198035001934306 181344881673833466 183174486243218790)) (.seq (.w4 200350026100970654 47641252568826218 185854051822534674 6408278223425806) (.seq (.w4 292770782752484310 423268354998210718 153055877766513714 143626513219656302) (.w4 352207373685426086 181346062878840482 183033748754863462 200350026100970582)))) (.seq (.seq (.w4 334182778860274026 154746986770666658 145135924812124326 266350114185351162) (.seq (.w4 384436241467771150 53131698253408882 192745524509081782 154886251125609834) (.w4 153621087032381690 151544903956239934 36557677169154769 145425693298859925))) (.seq (.w4 92262849203343202 36526908163952378 119002228846429766 24001752750953506) (.seq (.w4 185854051822272522 141093401744445710 119034544155857898 56515527006032925) (.w4 113366149422321698 382317018871966454 196968001385468962 200490763589325030)))))) (.seq (.seq (.seq (.seq (.w4 179374234800165134 176948322371834066 179097772083980370 181342871633866382) (.w4 272542872984294410 154922603685679270 363178554267079589 247350513732658198)) (.seq (.w4 325042659137758178 145313576423592242 134901093933453298 177542426831031734) (.seq (.w4 352207373972476958 190353708673074190 272542769918972906 192886609917579430) (.w4 152915926288634042 52846937637201390 334182770270077514 154746540094068290)))) (.seq (.seq (.w4 141094990863732430 99436487097029926 151645792705258626 232291813923296234) (.w4 177550449930601486 106472130117704638 23714896171308114 106508753100410258)) (.seq (.w4 152915166214165517 314199691960199926 185427149383210018 190492642529050626) (.seq (.w4 204853840502498019 68762072424714490 185427149383210018 112388918748615974) (.w4 176978506371109866 314208617070793654 55384318529834386 133353492706300958))))) (.seq (.seq (.seq (.w4 20622347921462282 329114618718126754 153620850561716058 190494983340855567) (.w4 364767516136085687 177828905415283753 261706051972699062 183033744682981514)) (.seq (.w4 181346140352353370 376404510762011994 364269399681734334 251855265324139310) (.seq (.w4 255549907865508958 177548139212249693 16260606722907246 132509939627533498) (.w4 179372027112916902 81428231628326814 192886261932042878 118436847917666530)))) (.seq (.seq (.w4 195978359158669486 218043548712506830 149680312644737274 49751082492170490) (.seq (.w4 28394654048230983 379786797510370437 13300558250838574 181350349287658430) (.w4 46091714409205986 163185498139857898 219069833160922406 300691185816933670))) (.seq (.w4 27658586718667854 68755689921513382 391050598639020914 163191369241790470) (.seq (.w4 177791420157071722 181205063561192314 142078293784464930 284084094323601170) (.w4 41589446196273726 72471142269602 3 0)))))))
def a26 : List (Nat × Nat) := [(2805,191585238111945238821624030359665856900088789241176069),(259,11068339210640257556485),(2021,2854842515467923411065136057693889979424038917),(1423,191585238111945238821624030351202490719070846959755269),(1424,2854842515467781406961716961459195614708752389),(1369,1351898230124852863936584286213),(1091,381650603043554501528075287248519412905615692000518149),(2591,239478555702081086329907600514064842564318967856578566),(1937,47136215702000828016473406979212232045495807647749),(327,3163238431957440341848733707773874497630216280518504357893),(2778,181106362203177020973559014328939202774148446654038021),(1114,131651614421066021806825055012701007121041209636569004137945104389),(0,306320297788424864924728078681151111053742098652294102406545160845712697254137607271229157677830118809605)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 45 then (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e42094411c7f80f6a1abe2c705468a8414fc29f453b8a7414d429a453089e212cc24b0441887210a22140300857e0acc158029e053b07880c0c16682cb058c0ac00f881ca0392070800d0019 else 0x28825100a1d943a287250e0a1b9436286a50d0a199432285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc) else (if page < 3 then 0x290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228de51b4a36146a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a219442 else (if page < 4 then 0x298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486 else 0x2a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6))) else (if page < 8 then (if page < 6 then 0x2a8c5514aa215432a845504aa0153f2a7c54f4a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a839506 else (if page < 7 then 0x2b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65544aa8154f2a9c5534aa6154b2a945524aa41547 else 0x2b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac49588)) else (if page < 9 then 0x2c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c8 else (if page < 10 then 0x2c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb051609 else 0x2d125a20b4396862d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb251649)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a else 0x2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb) else (if page < 14 then 0x2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b else (if page < 15 then 0x2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b else 0x2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b))) else (if page < 19 then (if page < 17 then 0x30166028c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb else (if page < 18 then 0x30ca6190c31986230be6174c2e185b30b46164c2b985530a46144c27984d3098612cc251848308c6114c22184330846104c20183f307c60f4c1e183b307060d0c191831306060bcc17182b3054609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0a18113020603cc07180d else 0x316462c4c5818af315c62b4c5618ab315262a0c5398a6314a6290c5198a231426278c4e989c31366268c4c9898312a6250c4998923122623cc47188d3118622cc449887310a6210c419882310061fcc3f187d30f861ecc3d187830ee61d8c3a187230e261c0c37986e30da61b0c35986a30d261a0c339866)) else (if page < 20 then 0x31e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3 else (if page < 21 then 0x326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863e4c7c18f731ec63d4c7a18f3 else 0x32ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d1939327064dcc9b1935))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc9977 else 0x33f867eccfd19f933f067dccfb19f533e867c8cf899f033de67b8cf699eb33d267a0cf399e633ca6790cf199e233c26780cef99de33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9) else (if page < 25 then 0x347c68f4d1e1a3b347468e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd else (if page < 26 then 0x350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7434e669c8d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6914d221a4334846904d201a3f else 0x35846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a83))) else (if page < 30 then (if page < 28 then 0x36086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b68d6c9ad835ae6b58d6a9ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac3 else (if page < 29 then 0x368a6d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b05 else 0x370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46)) else (if page < 31 then 0x379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61baa37526ea0dd31ba237426e80dcf1b9d37386e6cdcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88 else (if page < 32 then 0x381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd737ac6f54dea1bd337a46f44de81bcf else 0x38a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c163828704ce089c10)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x3930725ce4b1c953928724ce491c913920723ce471c8c39167228e449c88390e7218e429c8439067208e409c8038fc71f4e3e1c7b38f471e4e3c1c7738ec71d0e399c7238e271c0e379c6e38da71ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c55 else (if page < 35 then 0x39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc63988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c99 else 0x3a38746ce8d1d193a30745ce8b1d153a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf839ee73d8e7a9cf439e473c4e781cef39dc73b4e761ceb39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda)) else (if page < 37 then 0x3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d else (if page < 38 then 0x3b3a7670ecd9d9a3b327660ecb9d963b2a764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d else 0x3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e))) else (if page < 42 then (if page < 40 then 0x3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde else (if page < 41 then 0x3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f else 0x3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f)) else (if page < 43 then 0x3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f else (if page < 44 then 0x3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf else 0x3ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f)))))) else (if page < 67 then (if page < 56 then (if page < 50 then (if page < 47 then (if page < 46 then 0x3f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f60 else 0x3fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e98fd29fa43f467e88fd09fa0) else (if page < 48 then 0x4040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe1 else (if page < 49 then 0x40c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d0112021 else 0x4140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d0312061))) else (if page < 53 then (if page < 51 then 0x41c2838106fa0de41ba837106da0da41b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a1 else (if page < 52 then 0x4242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e2 else 0x42c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a122)) else (if page < 54 then 0x4348868d0d121a14340867d0cf219d433886690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a162 else (if page < 55 then 0x43c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a5 else 0x4448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e5)))) else (if page < 61 then (if page < 58 then (if page < 57 then 0x44d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d1132225 else 0x45508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad1352269) else (if page < 59 then 0x45d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a9 else (if page < 60 then 0x46508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e9 else 0x46d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad1952329))) else (if page < 64 then (if page < 62 then 0x47508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b52369 else (if page < 63 then 0x47d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a9 else 0x4850909d21324254848908d21124214840907d20f241d4838906d20d24194830905d20b24154828904d20924114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e9)) else (if page < 65 then 0x48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a442488290fd21f243d487890ed21d2439487090dd21b2435486890cd2192431486090bd217242d485890ad2152429 else (if page < 66 then 0x496492bd25724ac495692a925224a34942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a else 0x49fe93f927ea4fc49f693e927ca4f849ee93d927a24f349e093bd27624ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca4992931d26324c449869309260a4c0497892ed25d24b8496e92d925aa4b4))))) else (if page < 78 then (if page < 72 then (if page < 69 then (if page < 68 then 0x4a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a289449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a500 else 0x4b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac25564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a542) else (if page < 70 then 0x4b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a584 else (if page < 71 then 0x4c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c5 else 0x4c88990d32126414c8098fd31f263d4c7898ed31d26394c7098dd31b26354c6898cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d3032605))) else (if page < 75 then (if page < 73 then 0x4d089a0d34126814d0099fd33f267d4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d32526494c90991d3232645 else (if page < 74 then 0x4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba4d709ad935aa6b34d649ac535826af4d5c9ab535526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d3432685 else 0x4e209c39386a70c4e169c29383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ed4dd89bad37526e84dce9b99372a6e44dc69b89370a6e04dbe9b7936e26db4db49b6536c26d74dac9b55369a6d24da29b41367a6ce4d9a9b31365a6ca)) else (if page < 76 then 0x4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a8a74f4e9a9d313a5a74a4e929d213a3a7454e869d093a0a73f4e7c9cf539e273b4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5c9cb5396272a4e4e9c9939227224e429c8138fa71e4e3a9c7138da71a4e329c6138ba7154e289c4d3892711 else (if page < 77 then 0x4f4c9e953d227a24f429e813cfa79e4f3a9e713cda79a4f329e613cba7964f289e4d3c927914f209e393c6a78b4f149e253c3a7864f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3baa7744ee69dc93b8a7704ede9db93b6a76c4ed69da93b3a7654ec89d8d3b127614ec09d7d3af275d else 0x4fd49fa53f3a7e64fca9f913f1a7e24fc29f813efa7de4fba9f713eda7da4fb29f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd4f989f2d3e527c94f909f1d3e327c44f869f093e0a7c04f7e9ef93dea7bc4f769ee53dc27b74f6c9ed53da27b34f649ec53d827af4f5c9eb53d627ab4f549ea53d427a7)))) else (if page < 84 then (if page < 81 then (if page < 79 then 0x5058a0ad41528295050a09d41328255048a08d41128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280c5016a029404a808500ea019402a8045006a009400a8004ffe9ff93fea7fc4ff69fe93fca7f84fee9fd93faa7f44fe69fc53f827ef4fdc9fb53f627eb else (if page < 80 then 0x5118a22d445288950fca1f143d287950f0a1dd43b287550e8a1c5438286f50dca1b5435a86a50d2a19d433286550c4a185430285e50baa16d42d285850a6a149428a84f509ca129424a848508ea119422a8445086a109420a83f507ca0f541e283b5074a0e541c2837506ca0d541a28325062a0bd417282d else 0x51cca39547228e351c4a38547028df51baa37146da8da51b2a36146ba8d651a6a349468a8ce519aa32546328c45186a30546028bf517aa2ed45d28b95170a2d945aa8b45166a2c5457a8ae5158a2ad45528a95150a29945228a35142a27144da89a5132a26144ba896512aa251449a8925120a23d447288d)) else (if page < 82 then 0x524ea499492a9245244a485490291f523ca47548e291b5234a46548c2917522ca45548a29135224a445488290f521ca435486290b5214a4254842907520ca41548229035204a40548028ff51fca3f547e28fb51f4a3e547c28f751eca3d547a28f351e4a3c547828ef51dca3b547628eb51d4a3a547428e7 else (if page < 83 then 0x52cea5994b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aea5594aaa95452a6a5494a8a950529ea5394a6a94c5296a5294a4a948528ea5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928 else 0x534ea6994d2a9a45346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990531ea6394c6a98c5316a6294c4a988530ea6194c2a9845306a6094c0a98052fea5f94bea97c52f6a5e94bca97852eea5d94baa97452e6a5c94b8a97052dea5b94b6a96c52d6a5a94b4a968))) else (if page < 87 then (if page < 85 then 0x53d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d553a8a74d4e929d153a0a73d4e729cd5398a72d4e529c95390a71d4e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8 else (if page < 86 then 0x5458a8ad5152a295450a89d5132a255448a88d5112a215440a87d50eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea8355062a0b5414a8255042a07540ca8155022a035404a80550029ff53fca7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e9 else 0x6354cc715c92bcb66ecd3297d22b406164b0b5b362e0c636cd34d898330c6d86d18553baa6e54d8a9a9534aa6854cea999532aa6454c4a9855302a5f54bca97552e2a5a54aea95952aaa5454a6a949528aa4d5494a9255242a43547ea8f151daa3a5470a8dd51b2a355468a8cd5192a315460a8bd5172a2d)) else (if page < 88 then 0x5de6b22d792add864c2cf39900aae36640b13da1b30f26830b0c9a4134b55e6cb24557b2e3e6526d66d630b5036bd4afa97702e2768a4b635658aca45caed981aefb50d6024b1796d0af356b0eb7397a5af625f90b30d9f7ae186656b2ed63fafe3583ad8a98bf2f7b5eeeb10d5c333f7623ecef18132bc8 else (if page < 89 then 0x64acb12981ab44f57c2c9d174e36215694cfe1864acaa5d26b1b5a4d2bab6ae4cb31974ae2c5762d7416f3ac7056dcb2655b42b126c58cd55868abd3605cc0bda9ab3615a42c4e5a2532aa5648d279a4dad4a6b3ac0e1608b6986888b7b5714b1435fbcb24d94b2fcb62e2d635a3a2b5b5cb2ce9d7e7af0e else 0x156eaf376b6eb09193734fc5e40c0d9836b06c6584af81ae9322264deb7e1aacaf235adac0fd94f30425960c229725aba75d12d2758442b8a5736c3c590c2b4461d4b63d8baaedc68d4b3b199cb56f5858bff9657b18e5e1eac9574eb098)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10973 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10973)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 50, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5746) : wantedMask i=outRhs i := by
  by_cases he0_45 : i<2880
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
      · by_cases he33_39 : i<2496
        · by_cases he33_36 : i<2304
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
        · by_cases he39_42 : i<2688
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
  · by_cases he45_67 : i<4288
    · by_cases he45_56 : i<3584
      · by_cases he45_50 : i<3200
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
        · by_cases he50_53 : i<3392
          · by_cases he50_51 : i<3264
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
          · by_cases he53_54 : i<3456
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
      · by_cases he56_61 : i<3904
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
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
        · by_cases he61_64 : i<4096
          · by_cases he61_62 : i<3968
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
    · by_cases he67_78 : i<4992
      · by_cases he67_72 : i<4608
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
            · by_cases he70_71 : i<4544
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
        · by_cases he72_75 : i<4800
          · by_cases he72_73 : i<4672
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
          · by_cases he75_76 : i<4864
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
      · by_cases he78_84 : i<5376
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
          · by_cases he81_82 : i<5248
            · have h := outPg81 ⟨i-5184,by omega⟩
              rw [show 5184+(i-5184)=i by omega] at h
              exact h
            · by_cases he82_83 : i<5312
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
        · by_cases he84_87 : i<5568
          · by_cases he84_85 : i<5440
            · have h := outPg84 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases he85_86 : i<5504
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
          · by_cases he87_88 : i<5632
            · have h := outPg87 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2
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
