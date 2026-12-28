import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3400cf03380cc03200c503100c002fc0bb02cc0b202c40af02b80ac029c0a1027c095024c090023808b0228088021c07101bc06d01b0068019c0630188061017c05e017405c016c05a016405701540540134049011804400f803d00ec03000bc02e00ac024006c01a00640180058014 else 0x57815c054014f053814d053014b0514144050c141050013e04ec13a04e013504c413004bc12e04b412c04a81270490123048811c046c118044010f043410c042c10a04241080418104040c102040410003fc0fc03d40eb03a00e603740dc03680d903600d703580d503500d303480d1) else (if page < 3 then 0x8f023908e023508cc231088021c086c21908602160844210083820b081c204080c20208001f907e01f707d81f507d01ef07b81ed07b01eb07a81e807941e4078c1e207801de074c1d107341a706941a4068c198065c190063c18e063418b0614183060818105c016f05b816c05ac164 else (if page < 4 then 0xb1c2c60b142c40b082c10af82bb0ae42b80adc2b50ac82af0ab82ac0aa42a80a982a50a8c2a20a842a00a7c29e0a7429c0a6c2980a5c2960a542940a4c2870a1827009bc26e09b426c09ac26909a02670998264098c262098025f097825d097025b0964258094c2520938248091c241 else 0xe283890e203870e183780dd436e0db036b0da43680d883610d7c35e0d4434e0d3433e0cf43350cd03320cc43270c943240c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be42f60bd42ef0b982df0b742d70b582d50b502d30b482d10b402cf0b382cd0b302cb0b282c8))) else (if page < 7 then (if page < 6 then 0x110c44210f043810d443310c843010bc42d10b042b107c41e106c416103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f30fc83f10fc03e60f803df0f743dc0f2c3ca0f243c80f1c3c60f083c10f003b80edc3b60ec83b10ec03ad0eb03ab0ea839d0e7039a0e643950e5038b else 0x13a04e713904e213344cb13244c213044c012fc4be12f44bb12e84b912e04b712d04b312c84b012bc4ae12a84a612884a1128049b125c4961250493124848e122c488120c47d11f047b11e847911e047411cc46d11a8467118045b11644541144450113844d113044b11284491120444) else (if page < 8 then 0x16985a3168059f1668599165859516505901614581160057f15f857d15f057815ac564158c5621584560157454e1534546150053f14f853d14f053b14e853914e0537148c522148051f147451b14645171454512143850c142c50a1424508141c506141450413fc4ed13b04eb13a84e9 else (if page < 9 then 0x194464c19286491920644190063f18cc63218c463018bc62e18b4628189c6251858615183460118005ff17f85fd17f05fb17e85f917e05f617d45f417cc5f217b45eb17a85e9179c5de17745dc17645d8175c5d517445c817085bb16d85b516d05b316c85b116b85ad16b05aa16a45a8 else 0x1d287481d107431d087401ce07341ccc72d1ca87291ca07271c7c71e1c7471c1c6c7151c507131c487111c3070b1c247081c046cd1b306cb1b206c01afc6be1af46b11ab06ab1a9c6a01a546941a486891a0c67419ac6671990662198465e197065b1964658195c6561954654194c652)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1fe87f91fe07f71fd87f31fc87f11fc07ef1fb87ed1fb07eb1fa87e71f987e51f907e31f887db1f607d51f507d21f3c7cc1f2c7c91f187c51f107c31ef47bc1ec87a61e5c7961e547941e447901e3c78e1e2c78a1e247881e1c7841e0c7821e0477d1dd87731dc076a1d7c7591d5074c else 0x23348cc232c8bb22b08ab22a88a922a08992248891223c88c22248882214884220c882220487521d087221c487021bc8572158854214c851214084f212084620d082b20a882920a0827209882520908232088820207c81e207481a205c815204480c202c808201c80420087fd1ff07fb) else (if page < 13 then 0x26f09b926d49b026b89ad26ac9aa26949a0267c99d267099b26689982654993260097d25f097725cc97225c497025bc96e25b496c25ac96a2598964258095a2554954254c952254094d24f893d24bc92e24b492c24ac92a23e88f823c48f023bc8ee23908e2236c8d723588d5233c8ce else (if page < 14 then 0x2984a60297ca5e2970a5b2968a592960a532944a4f2938a4a2924a432904a3f28f4a3b28e4a3828d8a3528d0a3328c8a3128c0a2f28b8a2c28aca2a28a4a272854a112840a0f2838a0d2830a0a2820a0728189f027b49e4278c9e127809df27789dd27709db27609d727589d527509d0 else 0x4fc53f04fbd3ee4fb53ec4fad3224284f353cd0f333cc0f2f3cb8f2d3ca0f233c78f193c50ed53698d3d3350af62a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a8329fca7e29f4a7c29eca7929e0a7729d8a7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672998a64298ca62))) else (if page < 18 then (if page < 16 then 0x514544f513944d513144b51294475119445511144350f943d50ed43a50e543850dd43550cd43250c543050bd42e50b542c50ad42a50a5428509d4265095424508d422508141e507541a5065418505d4165055414504d411504140d50294065015404500d40250054004fe13f44fcd3f2 else (if page < 17 then 0x52f94bd52e54b852dd4b152c14af52b94aa52954a4528d4a252854a0527d49e527549c526949952614975259495524d48e523548c522d48a5225488520d482520547c51c547051bd46e51b546c51ad46a51a14675195464518d462518145e517545c516945951614575159454514d452 else 0x564558a56255885619585561158355fd57b55e557355c957055b156b55a556755955565551553554954d552d5495521545550554054c552f54ad525548951a5459514544150353ed4fa53e54f753c94ee53b54eb53a54e653894dc53654d253414c753194c553114c353094c153014bf)) else (if page < 19 then 0x5ad56b45ac96b15aad6a55a8d69f5a696975a5168f5a3968a5a0967a59d9668599d662597165b59656545939649592164758fd62c5899624588161c58216065815604580960057cd5ed57a15e757995e257795dd574d5ce57355c8571d5c357095be56e95b856d55b356c95a1565d593 else (if page < 20 then 0x5d957645d8175b5d5d7555d457505d3574b5d257475d157445d0d7415cf973d5ced73a5ce57385cdd7355cd17315cbd72d5cad7275c7171a5c5d7145c4170c5c2d7095c197055c117005bfd6fd5be96f95bdd6f65bd16ef5bb56e95ba16e75b8d6dc5b696d55b396c65b0d6c15afd6b9 else 0x60b582c60a98266095824608d821608181f60618166055814604d80a6025808601980360017fa5fc97ef5fa57e65f917e35f7d7dd5f717db5f697d75f557d25f3d7cc5f2d7c85f057b85ed57a85e9579d5e657985e597955e3d78d5e317875e1977f5df977b5de97745dc176d5da5766))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x64b992c64ad92864899156451911642d90063f98fc63d18e263698d763558d4634d8d1633d8c962dd8b662d58a762958a1627589b62698966255894624988b62298886219885620187361b986a61a5868619d8666195862618585f6171859615984e613584b6129846611583f60c9831 else 0x6a65a966a45a8c6a29a7669cda7269bda6d69b1a5d6971a526915a4368f5a2f6881a1a6821a0468059fc67d99f367c59f067959d167319c8671d9c567019be66f59bb668d9986655994663998d662d9886611981660197b65a1967658d95e655194f652594264f993564d193364c9931) else (if page < 24 then 0x6dd9b676d85b5e6d75b5c6d6db5a6d5db536d45b506d35b496d19b446d05b406cf5b356cbdb2a6c9db256c89b216c71b1b6c69b196c59b136c49b116c3db0e6c35b086c19b036bf9afb6bd9aef6ba9ae96b85ae06b71ad86b45acd6b21ac66b15ac46b05ac06ae1aaf6aa5aa86a79a9c else (if page < 25 then 0x7171c567151c5170f5c3870b1c1f7079c1b7069c0f7035c0c7029c097021c077019c05700dc017001bff6ff1bf86fd9bef6fa5be76f99be16f81bdf6f55bd46f45bd06f39bcb6f15bba6ec9bab6e9dba46e61b976e3db8e6e35b8c6e2db8a6e25b886e1db856e11b806dfdb7d6de1b77 else 0x756dd597559d4b7509d3974d9d3374b5d287471d177455d14744dd127445d097411d0373b5cec73adcea73a5ce77399ce5738dce27379cdd7369cd0733dccb7329cc17301cbc72e5cb872ddcb672d1caf72a5ca8729dca37289c9d726dc957231c897221c877219c8471ddc7471adc66))) else (if page < 29 then (if page < 27 then 0x792de49791de467905e3d78dde3678d1e3378c1e2f78b9e2c78a1e257889e1f7879e1a7855e147849e0f7829e087809dfb77e5df877d9df477c5deb779dde5778dde2777dddd775ddd47725dbb76e5db676cdda77691d987631d8a7625d88761dd837609d7f75ddd6c75a5d61757dd5d else (if page < 28 then 0x7c31f0b7c15f037bfdef77bd1ef07bb9eeb7ba5ee57b8dee27b81edf7b79ed67b55ed17b3dece7b35ecc7b2dec47b05ec07af1eba7ae5eb67ac1eae7ab5eab7a99ea37a85e9c7a69e997a61e977a41e8b7a25e887a11e7d79f1e7b79e5e7479c1e6e79b1e687975e5c795de567951e52 else 0x7f99fdf7f61fd47f4dfd17f35fca7f21fc77f15fc47f0dfc27f05fbf7eedfb77ed5fac7ea9fa87e9dfa67e91fa37e85fa07e79f9c7e69f977e55f8b7e1df7a7dd9f747dcdf707db1f667d91f5f7d51f497d01f3f7cf9f3c7cedf387cb9f277c8df207c6df1a7c5df167c4df117c41f0d)) else (if page < 30 then 0x83de0f483ce0e583920d8835e0d1833a0cc832a0c082ca0a38256092823e08e8226088820a08181f207a81d607181a605b8166055814e051813e04e812a04780f203a80d603380be02c80a6027808a018805e016804a00e802a009801dfff7ff1ffa7fe1ff27fc5fee7fb5fec7fa5fe8 else (if page < 31 then 0x87ce1eb87aa1e1877e1dc87661d587521d0873e1ce870e1c186f61bb86ea1b486be1a5867219b865e195863a18985ee17885b216b858a15f856a1598562157853a14b851e141850213b84de13384c212f84b612a84a6128849a123848a120846e111844210d842a10784120fb83e60f8 else 0x8b6e2d98b622d78b5a2d58b4e2d28b262c88b1a2bf8ae22b58ab62ab8aaa2a98a9a2a08a7a29b8a662988a5e2968a4a2918a3a28c8a2a2898a222858a1228289fa27d89ee27889ce2708982254894e250892624888fa23a88de23588c622a889e21b886a2198862214881e1fe87da1f5)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x929e48c922248491e647391b2452911a445910243f90f643c90ee43790da426905a40e8fe23f38fc63e18f5a3cf8f1e3c68efa3bb8eca3ad8ea63a08e723988e363868e0637d8dee36b8daa3618d7e35c8d6a3598d523508d223478d1a3458cf23208c663118c423048bc22eb8ba62e0 else 0x98025f697d25f397c25eb97925dc96f25b2969659d96665929646590963e58d961e5869616584960658095fe57e95f657c95e657895de57695d6568958e55f95765599556550953e54d951254194d6521947e51c943a50d942a507941650394064f993924e193764d4934e4cc92ba4a9) else (if page < 35 then 0x9d9a7629d8675d9d427439d0673e9cd672f9cba7289c6670c9c1e6f99bc26e89b6a6d29b466cb9b266bb9aba6a49a7a69b9a4e68e9a2a6899a226869a0e68099fa67d99ee67899de67399ca67099be66e99b666b99a6667998a661996a658995e655995264b98fa63898d6622981a602 else (if page < 36 then 0xa42a8fea3e68f4a3a68e5a3928e1a37e8dba36a8d4a3168b9a27a89ca26a897a25a895a1fa86fa156851a13a846a0fe83ea0f283ba0d682da0b282aa08e81ba06a815a0368069ff27fa9fe67f29f427b49ec67af9e9e7909e3e7859e127839dfe77b9de27779dd27739dc276f9db6768 else 0xaa7aa9daa4aa7ba9d6a71a976a59a956a52a93ea4aa91ea43a90aa39a8c6a2ea8b2a2aa856a0ca82ea0aa7d29eea7a29e7a78a9e0a7769b9a6b699ea66e990a63e98ea62a988a61297ea5b2968a592963a58a961a58295da57295ba566957a55a954a53693da48e920a47a918a45a910))) else (if page < 40 then (if page < 38 then 0xae0eb82ae06b7fadf6b79addeb75add2b72adc6b6cada2b67ad9ab61ad82b5ead72b5bad6ab53ad32b4bad26b48ad1eb46ad16b3aace6b38acbeb2dacb2b27ac86b1bac6aafcabe6aecabaeaeaaba2ae7ab9aae5ab92ad9ab56aceab1eac4ab0eabdaad6aafaab6aa9aa9eaa6aa8eaa1 else (if page < 39 then 0xb146c50b136c4bb0c6c2fb0a6c26b086c20b07ac1ab066c18b056c10b03ec0eb032c0bb02ac05b012c02b006c00aff6bfbafe2bf4afcebf0afaabe9af96bdfaf5abd3aefebbaaee2bb7aedabb1aeb6babaea6ba8ae9eba1ae82b9fae72b9bae5eb96ae4ab90ae3eb8bae2ab89ae16b84 else 0xb4fad3cb4dad2db4b2d29b49ed23b486d20b472d1bb462d13b422cfeb3eacf9b3e2cf0b3bacecb3aeceab396cdcb366cd8b35ecd5b31acbdb2cacafb2bacacb2aecaab2a6ca2b262c94b246c8db232c87b21ac85b202c7ab1d6c74b1cac70b1bec6eb1b6c67b19ac65b176c5bb166c57)) else (if page < 41 then 0xb84ae10b83ee0cb7e6df8b79ade5b77adddb76edd4b73edc5b70edc2b6f2db5b6cadafb6b6dabb6aada7b696da3b682d9fb67ad9db672d9bb662d96b656d94b646d90b63ad8db632d8bb62ad89b622d86b616d82b606d80b5dad61b582d5eb576d5cb566d58b54ed52b53ed4eb52ad43 else (if page < 42 then 0xbda6f68bd9ef64bd86f5ebd72f5bbd66f58bd5ef56bd56f54bd4af51bd42f4fbd3af4dbd32f4bbd2af44bcb6f26bc92f1fbc76f09bc22f00bbd6ef4bbceee4bb8eeddbb4eecabb0aebebaeeeb0bab2ea9ba9aea4ba86e9dba66e98ba5ae94ba4ee83b972e3fb8f2e38b8d6e25b856e13 else 0x2fdabdcef72bdc6f70bdbaf6a))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2695 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 7, refAt (2688+i.val)<12251 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2695) : refAt i<12251 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7197, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2695) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7197, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132656333794905801 142501219175435982 379263752384090070 122797476694789841) (.w4 231730392871274798 94649446398757054 339390495488673994 305195254622660474)) (.seq (.w4 126315901151809490 108864297743093026 379228022321777306 378517544453607382) (.w4 378946938187613538 133071832997629690 49722590846980202 353383511168294))) (.seq (.seq (.w4 231728224071648502 43418994898571042 133634173064908930 15985256367064934) (.w4 378946938201247434 67774915932950018 103663539261869090 231728911135868870)) (.seq (.w4 142641956434813410 108128648519557958 108441604279961470 340102476569971746) (.w4 321835804587527042 156994182291853669 52004235003111742 23859090974770578)))) (.seq (.seq (.seq (.w4 48484066937078794 364866472037647570 131810478411425974 118301432036268474) (.w4 133350804007227094 133212085044849158 231771023491928170 132510463559142769)) (.seq (.w4 294778549969554834 131804719076149118 353472198871950766 141938097143482514) (.w4 305200494289033658 317719228969062094 379228726690516626 147848779648404770))) (.seq (.seq (.w4 67487110174452094 333065623816836674 141938097143490366 67487355081952682) (.w4 142507558510726522 74948065265290898 92401224365968198 142641793295000998)) (.seq (.w4 101650471775178306 37650020491922978 203157384210359802 102811460488333870) (.seq (.w4 231165050621986678 144195338932523286 43283819399810426 12464096066469902) (.w4 131808601631031298 120127317035389382 79168120810441990 4296653197740882)))))) (.seq (.seq (.seq (.seq (.w4 132226957033539098 148690481489978634 133078155375087738 95212667131470778) (.w4 118296930745912018 368665916217560790 147856282956009146 126321591820423122)) (.seq (.w4 118336448973580818 44691357360784793 129414582593195682 132656333565796834) (.w4 378940199612387022 200625311029497122 44689858534644494 68609536443749694))) (.seq (.seq (.w4 327991398868655946 200490883824420802 122241239755853430 67485723864272190) (.w4 79171909194687918 125055439686010906 317719228900776106 66080251897777670)) (.seq (.w4 142649017568922914 133209357864079482 136315808910878958 133071832997629734) (.seq (.w4 147848779614719554 212464826689918 236094942865989746 236126858845815226) (.w4 353156066646429 156290713891045378 132226901187823042 305193128378304970))))) (.seq (.seq (.seq (.w4 147848796748973266 133915884267841774 230039454708109442 214697269883113118) (.w4 132224921207375334 351358829864748622 129408122769313734 340806627945680898)) (.seq (.w4 255800562073143930 123360482408466742 305196023195182346 66087823868104378) (.w4 236091158998090962 133360334526287558 147855982308174342 356985975832749323))) (.seq (.seq (.w4 156715228690714290 158687030856581798 52151178927605258 261005701596775866) (.w4 131810839188406726 133915837023197750 148552956632434018 305195254429192314)) (.seq (.w4 66087815278169786 133360021007568162 366947998945847814 311812213139538954) (.seq (.w4 50184483093156758 13863009034273210 70375198233114 136450378989640622) (.w4 134197307703627554 13902424875273698 132508376263888593 83108208042251262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 34414333932408498 19500030047882810 21603206863716598 133921235808230970) (.w4 131247021668237706 158685570513045334 131811908635656634 222165676807622318)) (.seq (.w4 272370534165319354 148978871338995486 133921235808096374 27485655139553386) (.w4 28504317122773378 70392366694754 317581751149334738 125050642380169802))) (.seq (.seq (.w4 134900995144749162 329227869564899106 291260263129088842 52151908846862850) (.w4 70383777292622 272539677403055530 150945498329453310 127440516690942978)) (.seq (.w4 128142533354655410 218217588253204810 66080256124067386 15556335162559186) (.w4 132226892890050250 132651862733295310 262975875289288810 44404238935588886)))) (.seq (.seq (.seq (.w4 186266068110475350 34419466571419382 37651322039242418 158685570513051194) (.w4 107738569693528506 102248673756390326 166846351945174646 127019618465287238)) (.seq (.w4 338688715060349986 103663539291367326 128849807148124102 305196023220872458) (.w4 317718807842590394 118291875802982930 378517544756514506 15562772431868010))) (.seq (.seq (.w4 77205299296014022 333622062421708746 133219597280939298 317719391948843246) (.w4 59322648810007059 314630056269126518 128142550577647146 199783962493656906)) (.seq (.w4 148552467249961130 315185726318511634 148415539333238486 58758981597725410) (.seq (.w4 13166950243436350 47784537217761302 44684163337225602 148693243319492722) (.w4 15555553399866578 378939769824284322 147848797056339662 13723860738353390)))))) (.seq (.seq (.seq (.seq (.w4 54680802881639978 38070609701541419 156156216992007962 50455903891166762) (.w4 44684167585531086 292249299505841982 261989738999644178 222158147899294138)) (.seq (.w4 43419183813561930 133209508402106062 136315821796174062 147848792547331806) (.w4 97182137299411711 50140697040325058 48350055655474994 266205378227640443))) (.seq (.seq (.w4 13761253595749318 13300103167674141 13721907308859746 148415466227961714) (.w4 132476946743362910 78743112553539730 133633210957237950 46805224373160578)) (.seq (.w4 132224912629632610 4302893974229598 252564849735173286 65663734490662686) (.seq (.w4 378517544453604882 133782233472632158 148693243234429458 147848779595845122) (.w4 220472260539158110 61576875557591422 54678518035187398 133360021007566034))))) (.seq (.seq (.seq (.w4 148693243235864682 324084984379671234 132226922916940489 132654396446934034) (.w4 147856295841309510 128714322603055227 220473206165799158 133360334540703562)) (.seq (.w4 133212570485991942 281801526638743658 64110210307266974 492591986968378) (.w4 251999391441552630 255093426012105218 125054877100476562 65657966188894378))) (.seq (.seq (.w4 133350095265009786 368665915978361350 148693243461701338 190462625907543750) (.w4 59040903272137054 63969472832806146 54678518051571486 249851543798351058)) (.seq (.w4 140389954814280286 193480608065717458 49621395712180705 59076362531046798) (.seq (.w4 156148894148664253 373589632136712538 227928414769976698 58483742923621390) (.w4 7144413964468426 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2286,631425893818060558474646077579),(862,348491517940618168922615990641051097874590),(656,7650185206610908431130335138576467420813530411678302771375980751264293747411792379962),(1677,42014784426586880717611037),(1817,272257964752561475100888469232888695848991),(1127,170159960388125831402256782339964972277776),(2176,2164013916009407068789192104791983728954590445653488541706),(98,956381239697723380600245456107593423528514015404501475333),(1550,167632595162588601600774068526993252574801551692128260),(2692,77076585066317323606376492),(690,34065524351810578480594739451311259787),(1812,1557169631088816324969037154593523054792280875724718555141),(1566,4158389196753909736122332188344351),(2239,510093261013304248043322048543),(1703,10547108723555759007450134502502802213058309243320016081579451555319971902),(419,1186356143744836400809072061622555914231521472454373691242601626337288),(50,26906451047490891504748423049169028279805204027639449429602012319963450493011327201657583150711347436059111512957759454806881766740200164562643907051526)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50454924343312585 70375235192410 44404036933713930 251999391441552630) (.w4 65663352161244638 43419183890763898 368665915978354382 136449154761952986)) (.seq (.w4 147848758187593438 80715468693733579 131943523608888334 195807987731861610) (.w4 131771378043914538 156722074610637378 132513667676572266 366834726764482526))) (.seq (.seq (.w4 19494240293687422 23856728754029678 54685828042788542 227932293048632910) (.w4 81277374948905954 7111192700454782 332355614224748106 131943764303482338)) (.seq (.w4 148693243402325690 43429079481648970 133360021007568582 366878853193607686) (.w4 126455135360454305 259871774442334394 109988827660097870 7111192700454782)))) (.seq (.seq (.seq (.w4 77628254977199790 48347414204976806 125049319433766098 317718807833289186) (.w4 133360334540703562 368666362733996550 167164261221966591 131803159977338145)) (.seq (.w4 132790920661379578 338407240074729382 73115837572385798 350517531686668166) (.w4 125049285007845822 132656333565794474 128708786183023110 147856295841309510))) (.seq (.seq (.w4 70021541310434894 305198862176553858 337569651907078526 103656474034378814) (.w4 105317523452528854 356849310031480694 131810298022012010 368665916049794794)) (.seq (.w4 128856734913340230 315184768699402182 132647464454793662 132761454188105834) (.seq (.w4 308851100402919582 353184693492324550 132232880063456050 368665916049793810) (.w4 128856734913340230 305198862176552902 132647464454793662 327999494099538026)))))) (.seq (.seq (.seq (.seq (.w4 166428997148151466 132789730845859186 131806797705847546 125056075413661854) (.w4 133772986579881546 133219584167062034 315184841494833390 132647464684429794)) (.seq (.w4 133887353821007978 305902077308904454 640612928032874 127019618423216186) (.w4 60879750856378142 324474245935465990 131807385988042398 65663734326300346))) (.seq (.seq (.w4 70020832851857102 375981684336698110 378939770106482378 192289322723250282) (.w4 317157047581609534 78643102555314 69041163697063822 356844933400169786)) (.seq (.w4 126459361647726254 222157941535614810 133350774114815562 305191380364765702) (.w4 375981684345998210 378939770106482378 147848779596631646 338687370688629383)))) (.seq (.seq (.seq (.w4 354486364976383910 11191166656777917 15277690741657246 157842313784000530) (.w4 54818735909840142 50174132348849674 38071494444384258 368666362733989594)) (.seq (.w4 267195505607220203 259871774629766078 65657897549106978 368665915978616398) (.w4 54828038643060318 132224032451006158 108442162681423774 354449432537927382))) (.seq (.seq (.w4 78043290384010114 305198862142999494 133782456810414918 101514226869545490) (.w4 123781475137686214 173459626684645890 74528472898522 131808404047072990)) (.seq (.w4 127301089163807378 72414521164109186 174448087736848842 73257060375005078) (.seq (.w4 38078821479417710 132226239814239766 353473092209413658 94790776579756698) (.w4 354449432523770718 222160136296138922 317718807842590394 128856722028037962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 106048860784365794 375981684336698110 378939770106482378 15096478607282282) (.w4 311812128385074782 12460363992075998 126034374354086422 354458048276791298)) (.seq (.w4 54818413803018938 365991113503737734 340102790297226862 375984054919694506) (.w4 152068993010699206 65663657017020638 128714129342533338 305193059709685718))) (.seq (.seq (.w4 133352818566696650 339505571696028166 367540591693605314 378939744300633766) (.w4 376160634217369294 206817774562643625 145877011895621266 133219558334206174)) (.seq (.w4 131662572569700590 81141138626251470 70020927338907510 132936627425976802) (.w4 367540463055605454 61016952260110866 128144388817360506 16118494797834678)))) (.seq (.seq (.seq (.w4 273528323193376266 135752523949344086 67212220363375834 50174304064580034) (.w4 65662587450230526 133360334539925998 368666362733996550 215064341678459)) (.seq (.w4 228917180666025406 54255927529768178 85364981473024782 280137972741899854) (.w4 294075124537956522 305200459870831834 133219558334205586 133358839890389230))) (.seq (.seq (.w4 136026869295557126 81139674252906178 131627342306019190 180648057612080886) (.w4 72114695378582 44402692685365258 54255927529768182 377538635694021826)) (.seq (.w4 43703132914523134 377671053946065118 378517544720469670 136026869295681674) (.seq (.w4 47228905705900150 378939744336678602 68189517692768362 376547035015614110) (.w4 56793784979362830 70018234251019666 377671053888006350 133916271040466638)))))) (.seq (.seq (.seq (.seq (.w4 368665915977305882 250904269581520578 282112313365175177 132505511389763382) (.w4 41597529556321746 64676591929067222 38352526846396026 131239041712324610)) (.seq (.w4 133916270826686282 377670516800950042 80717603512192714 131943764291815366) (.w4 378517544536974498 81139077037231802 203267774763051214 305193755484824682))) (.seq (.seq (.w4 23580759999947883 53275317888944786 54818405146758838 135886097614179870) (.w4 86909550270032366 70019363762932566 329963068053201378 132656634213633730)) (.seq (.w4 367538427008061546 212670979877394 164314984104008722 43710206564968922) (.seq (.w4 378939744345065290 147848797056339662 82552545619060974 206815206220566206) (.w4 368665916217559418 132936627425323502 147856282956016146 72517597196781430))))) (.seq (.seq (.seq (.w4 152500487087523910 231026525016100914 354594722727011806 131802773192518110) (.w4 67204382000744826 70021537080879554 377671053888006350 131943764350930634)) (.seq (.w4 133360334539924642 376160633988393478 92115591789742913 127023887683361358) (.w4 311949958028403318 114353094209637546 162766785907722578 67767688476828846))) (.seq (.seq (.w4 51582035648910998 353042474240246410 377950540010946562 44405647622870950) (.w4 54255927447848182 109431091857133246 359101256044317582 77628203262217822)) (.seq (.w4 147989993892417678 133915725288246950 43709059826780102 367540102052260334) (.seq (.w4 378517544766082754 305196023220866746 373739651132100298 133631681918315015) (.w4 352949070 0 0 0))))))))
def a1 : List (Nat × Nat) := [(50,345766765688454840472316972334287168045086),(1374,1025081455032568952538782588958),(1187,1173643629881237388020818600095),(2490,751380356680675431082932242329097408184459),(2305,12698222894885981635325815371571962524589271253017),(2518,11155894803342715052994885665783947),(1786,190083635620159151008589587628948171802186602938343429),(2689,900814492802695212),(2692,184315594035391522026768037885817575654967161846230764715967479852)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 228919061915970065 308148611348236690 71989413866704410 378517381411311074) (.w4 152076169869463230 53280390133384410 367540608869666510 81137212963491402)) (.seq (.w4 80996466869078866 81418705118497198 87899964588009854 85648169857781274) (.w4 140949888798534014 69317235295857106 84805901285264870 67204193049315354))) (.seq (.seq (.w4 222157941522893054 69739478134230582 43703248714277346 133350396205141706) (.w4 20345197083332714 234683844318400174 378517987049801974 77766776017849862)) (.seq (.w4 109427913589203110 44824905193433294 136026869295553294 308252653744885342) (.w4 376693291536680882 125049293576274498 139552771138068962 133350395941555262)))) (.seq (.seq (.seq (.w4 72667225265213546 86345556646765234 152641370440141202 128715649549670570) (.w4 87189101040307026 127158805430733138 84805832305347010 81137212959164270)) (.seq (.w4 147848784103147454 54258384468781438 53280634940889450 133214812458386650) (.w4 305191371998171242 81137213003606222 376721543771130218 133771603339321189))) (.seq (.seq (.w4 147852868531326638 367544925526630882 133916266530803274 36803692138696474) (.w4 113931040558878382 95782385831186098 133497159280823582 66361808250415402)) (.seq (.w4 376687896996153174 105627224121085646 68049940826361178 81559425411123078) (.seq (.w4 77619200952043786 63403778276001406 24982207754208858 44543430097174534) (.w4 146160346317260022 109434356032285058 148271490346847118 133922936607150194)))))) (.seq (.seq (.seq (.seq (.w4 128708575888481278 378524725722550042 144049219663367870 52189829165813342) (.w4 375419309700356621 316740053500759106 317719233264029238 85227425425101026)) (.seq (.w4 133632240330244895 159109045708720874 147848796841250906 128848338192640238) (.w4 109433063304399814 18090308907534498 128286264466148982 217513819287791030))) (.seq (.seq (.w4 353182821113333614 222157941742577414 128854866542923270 147848766923279302) (.w4 278594923368524158 133772848876557110 128285220794994338 174166595458108430)) (.seq (.w4 147567751296127402 5137624873248566 317574144622003966 109433063141220938) (.w4 378517291130096582 305191371775348734 147848788210550946 61714864314032939)))) (.seq (.seq (.seq (.w4 98308127185505966 378524725736181450 127159003081778999 67767714211897910) (.w4 80715425696253814 77655785544027654 85642839847803065 132232274476990666)) (.seq (.w4 77619724953915098 128011996450065946 69739280347507206 320534085830255074) (.w4 65095145093795838 133076213781168138 373732349687702314 132228705029491075))) (.seq (.seq (.w4 66929031663126554 85648436405412470 69739280333737442 103803593623151074) (.w4 147854397465104066 333903768200522110 353184762210353354 368665916217559778)) (.seq (.w4 132929725407629314 44684163350862842 133774932028104818 333903768449683562) (.seq (.w4 133217346371528726 103798298208577774 44684163350859458 133774932028104818) (.w4 140534982016340074 133352706615346370 66922902831567294 4576650658908578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55109505206783662 129694012995342042 351996232534402 154038548993605646) (.w4 320537320140378402 317724545909985410 69737016889249750 305196023220866566)) (.seq (.w4 147848784162262730 52189829213917182 73396603957612237 55099871363008286) (.w4 305193326179452634 368665915978492422 317722570238791334 65095020749196166))) (.seq (.seq (.w4 129417039083929610 337739226664734738 43419175211966281 207380758695448278) (.w4 67768835328904574 337703608457045818 368665916140228642 362476243846602)) (.seq (.w4 340941266654659830 144189506277150318 127160253113896918 147848783900772290) (.w4 281802042039542242 133631570241455590 131382214328127182 133214812425626570)))) (.seq (.seq (.seq (.w4 129975002881009902 147848783900773918 133323424888988130 133632248896627986) (.w4 55099871646123806 378522788692821722 147848796748976130 148693243343481070)) (.seq (.w4 65095020749196166 129417039083929610 144195961678505235 292242758222289914) (.w4 52147266278461022 79140058597494462 182472473797528970 313637167239435331))) (.seq (.seq (.w4 131662838855441122 372610895134265010 368665916057782102 74880730999302) (.w4 44684163337225454 92685984024078718 116463361954613854 79729863865470314)) (.seq (.w4 123078539384654502 131803971704131214 141236857877758226 132082882333710750) (.seq (.w4 233554521364827682 4293114069062114 333910095804433442 24982224899474334) (.w4 492591963898506 44826253826138950 251999391524530382 148552956711994722)))))) (.seq (.seq (.seq (.seq (.w4 128011996450068650 129412516565428742 340976261824581286 347414533807999813) (.w4 128142181191326094 12455729597186062 134902266330160602 253548444670562038)) (.seq (.w4 132086107848376898 166568437556383266 105491554514569226 110129144137189410) (.w4 129975324976680002 152071252419483818 132789576334249618 120685946150522838))) (.seq (.seq (.w4 118153070797065726 108304719399682490 104078609222666118 108447930950682566) (.w4 340940626552228898 52147266310835914 59992905623736426 133491532952307066)) (.seq (.w4 261423954224683426 33572172538515122 229617823040081466 136452436207802834) (.seq (.w4 368665916217560866 128708189171952134 47499282562223778 60167039408866810) (.w4 151402169464324098 133917404725189777 128711212957241550 368665916056076730))))) (.seq (.seq (.seq (.w4 12455347314036390 15414571340988418 132192306544574486 128283356767653030) (.w4 236653932921032910 108301180337851382 108448918572043102 378517402975144902)) (.seq (.w4 70018491865042526 109286664861852130 132789576529678022 132191370055979114) (.w4 15557988823008290 313918255696777162 274088300909759482 378524725722554850))) (.seq (.seq (.w4 109285835956752382 133915325909765774 373732912314519322 101973426664278435) (.w4 133493577248868190 323491278412260422 132226914103397542 238061376450397210)) (.seq (.w4 86767979556045242 359095788548198458 120686452987994818 133217346479525150) (.seq (.w4 129412173196896494 131242348652072614 147855136199478306 376406481126533502) (.w4 378517987098171342 199724766 0 0))))))))
def a2 : List (Nat × Nat) := [(2683,3322749669509286497796946544018928668292124189951510315018),(199,39050372759587019086354715901407928459),(551,2576038273243592282904404922239208358663037070),(370,542278189844377916581519818796),(2372,5152274317518143482882475533107231),(1296,347130055597961142409902122293603956113548),(2422,542278189844377905582377009196),(857,5172640912787122456763185337204780),(1523,28685337363681477520653348375945913523274648903684)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 228880885020956621 43708973825331110 125056745453194958 136034033286322346) (.w4 326547453500526274 220888521035679570 214414858559488442 42715573650392842)) (.seq (.w4 351931789017798 243688329075949582 53413963549315210 135750861908280634) (.w4 368665916057128730 133634194539489798 105172632978002026 173745946328108426))) (.seq (.seq (.w4 110133100055135415 110166622101113774 68759383542925213 110413883289571358) (.w4 152070672561804994 298895593940912070 309947890109587417 67210906103254030)) (.seq (.w4 207245377007058946 66085371266927922 104501014813281998 42435713613367322) (.w4 214417491552832454 125048593558212310 128011996450068650 131945344679225862)))) (.seq (.seq (.seq (.w4 104084686340556234 373732912508243654 132224543359929703 128146424835539822) (.w4 23155837425356918 778143008620982 133076609172315250 61154366472914278)) (.seq (.w4 133775060814080518 40895491171749578 173713065412331262 127017634419378206) (.w4 106047834552477870 308850396266801327 125049238032158318 133078846673723874))) (.seq (.seq (.w4 338657401712611434 67205515894002790 256216667210450974 152070805462387726) (.w4 133070471652509638 317718807842590826 256220670064630899 378524725722549974)) (.seq (.w4 256251709808250586 191202063506804429 15413003642543578 70392462247142) (.seq (.w4 308858110142516138 222157941568378162 48627978420293214 106055393484276778) (.w4 133208507606437574 378513769480261738 333337362122967087 127301028975808550)))))) (.seq (.seq (.seq (.seq (.w4 174448186421092722 104784894955423754 338688135191791650 128011996450068650) (.w4 104077509526628870 317718807842590426 305193755485604806 207069224432634890)) (.seq (.w4 131803795390400734 301254420016335786 305198939485969522 147848814007618446) (.w4 376262149988846479 133774158933861058 52147266285014374 132797371921141450))) (.seq (.seq (.w4 186373211661733994 211181907794011710 141654500550976178 119277652237948870) (.w4 83811826552999310 113929086393321590 144328345218124226 340236913344188430)) (.seq (.w4 338266635749238194 129974985393505306 238067419672552534 133214812348686470) (.seq (.w4 135752858952476910 367538087727796446 136026869295555042 255414762416180930) (.w4 173883458393542869 70021537057409042 40892844330428798 20341413958320130))))) (.seq (.seq (.seq (.w4 221420101773231630 300971162593854258 12737604039413406 187251238994644610) (.w4 252838872870487482 88176067429342242 95775900312473122 282956798757113402)) (.seq (.w4 212869520817852078 142360309667665834 197246053297229310 109004614374460734) (.w4 81138278133730702 67485715236063294 340243454518560622 128007525581268658))) (.seq (.seq (.w4 152075830628657670 151936072550516678 148975156309987442 126175309521162382) (.w4 132937808542500158 255372199254756074 131635313757327466 132365804876272038)) (.seq (.w4 128144405966427250 67767422240492474 118012101394106222 70020901333440406) (.seq (.w4 368665915977310690 104220561962897042 252131522115996826 51439562743163398) (.w4 147848788234935314 33849382661688251 133351993714087546 368665916217559510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147848788387768838 66083626413821550 72377323488482938 106196139604905910) (.w4 72376451401453790 105205591197550618 109707009113789270 131379478544421719)) (.seq (.w4 344883428009383546 96619552174050714 73537388575919166 128011996450064414) (.w4 152070913038428678 133352736741199362 145884815631910910 346569245603991774))) (.seq (.seq (.w4 255372199244139566 305190835126210238 241684401584674986 133636423535363926) (.w4 378524725736181450 141513835153825958 81700382064183542 66923813281531798)) (.seq (.w4 344883698581310878 105625682010639034 129974251025147358 98308483865972786) (.w4 151930175483088530 131950709311997894 147848783867485274 80717268231300731)))) (.seq (.seq (.seq (.w4 68330543894304230 122654763454368594 172442326040513926 92257463157064634) (.w4 197290325754317390 141547860691322657 358249958897689153 116885278117275118)) (.seq (.w4 68049300871776594 76633613366003590 151928444475476094 188203542039695586) (.w4 128145518332152666 338403645255257062 68191726304038570 74100622004262946))) (.seq (.seq (.w4 197247908643015386 272686530999553842 32582470175360826 633333850377886) (.w4 51581816358109194 10211815222609342 305196938167911766 126182374759140918)) (.seq (.w4 237924517405721918 149115915261909806 125049409614326278 65658094955073298) (.seq (.w4 368666362733989594 372886915524366131 119281689516778922 67486952223214934) (.w4 129981707299522414 152070762562785074 126182374759146550 244824111784985918)))))) (.seq (.seq (.seq (.seq (.w4 148974778341461722 136026869295688198 136906371222539970 63549961757196997) (.w4 33853325448119814 133640340702570058 130394616609705778 52147292089817258)) (.seq (.w4 136026869295681302 132937808542500158 136906903983558362 129976231020535185) (.w4 111678841605924254 313354670061193078 193307267567524350 113372544525338650))) (.seq (.seq (.w4 33857461393230562 151930025076787010 47228643715518690 255372199495929546) (.w4 135886187627617070 133916271040467082 88598760906624794 237039111196582370)) (.seq (.w4 101405773767708922 92256406542948210 131663865407277114 306462750815752118) (.seq (.w4 47228643769523782 125052519283756710 65376345343986134 637371126714062) (.w4 51439562791912894 51580304747990830 48062163707042834 244824111784991742))))) (.seq (.seq (.seq (.w4 135886187825794778 133916271040467082 250622794375696154 348546721518130421) (.w4 33572519308398818 92959965187739294 378524725736181450 117166942227565139)) (.seq (.w4 116745343712430914 102810777563630438 144329827026144466 112804509585968318) (.w4 65517374733226034 51439562743159762 378521169601036578 151936072407912214))) (.seq (.seq (.w4 47221578553823374 131945452273077962 106189138770599002 65376345402057186) (.w4 136871276955641466 32693930071232190 20345197996867598 132226909761382834)) (.seq (.w4 179939289220319906 119280920834674618 67485856982832374 348546773057996654) (.seq (.w4 123927005807191474 136871276967956110 131951971814677294 132797371697011802) (.w4 255407503910176202 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1523,347129889383584729621214812452186667450399),(782,162609931577558696248057998),(2123,368200129432497637137543233779058066531452024123392139),(2038,85737802186070670292751379891717644304),(2603,12656108469378465794457285385321616773502607156349300064223371),(370,66196068096237537302413356),(533,22499621691735574997903022666508247154952548902554642238496784),(1128,21376401764622137684668741554916863665407032344590),(714,343037860045084565061878408203781863342139),(511,22016522503182317837234313218514215940722615476240),(1237,2843668996190090033343996145365585035747483664),(865,3132720224177672500201083156820643710970961272792351490064),(1005,7748509380825207325296035864469559),(543,306073339030064208498822481767834546734116654925619254),(971,23386713755631390731194981082103933677260292014180),(1814,6350327902785771261584199470009042357727883366962055672672681398609616910)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152071492859010137 147994782984505286 136026869295681674 132195480367337154) (.w4 131946293941574734 216954112061673418 87330964061621870 129692015833195954)) (.seq (.w4 317998405849122670 193305171560040474 151930265823029486 136026869222019298) (.w4 305193755484424114 323663042748779571 128144410261393109 378524725736181450))) (.seq (.seq (.w4 15702269691598871 43707964594920718 128286256061685007 48202909887568974) (.w4 67204626910744230 323629937041548334 14990082308768242 51441130394681362)) (.seq (.w4 222161820038268206 70021537000532486 133916270825771122 305193265799958298) (.w4 255371524966909146 133212085078534350 216986534658779374 215261903608549037)))) (.seq (.seq (.seq (.w4 10489884545712574 131948020624852314 56938190441616526 17381769196668310) (.w4 41595347365200294 125050002510120238 70021043305257130 149115915273179250)) (.seq (.w4 131802773242842846 368665915974033890 255371524966909418 81139674023792318) (.w4 152071492901341046 129981707044980938 41634328536750102 241998126262063873))) (.seq (.seq (.w4 61293192724285198 128144410292192570 43705610876028062 255372194959920846) (.w4 367540102050549898 133214812450655938 147848784171444462 125326872130979274)) (.seq (.w4 52573455719011046 62980028190885150 238481136493468258 66077872389169266) (.seq (.w4 95635201532167886 222157941566671526 148411940051823110 133209357864210142) (.w4 147848792459520238 292246589545945699 52573090523317850 63542978140374254)))))) (.seq (.seq (.seq (.seq (.w4 54399018657580798 133774828979001707 143204309355661502 69878845324338438) (.w4 131810354017671338 159845018386632810 272686883120419157 211125560346194)) (.seq (.w4 170229437540926942 41874279844217410 66924934525551954 148693243235739094) (.w4 54406290040227026 129981449505935046 186379065491787426 361065907003135554))) (.seq (.seq (.w4 211117030448970 243696794557809910 61299558034646414 132789726660470334) (.w4 114213001163771858 339390512719531326 130397820718878498 133209357938918922)) (.seq (.w4 129981449408555246 378517987032630730 233525664739694762 4296803744028850) (.w4 231305942633874466 43277235113631562 492591963898506 139545126018811126)))) (.seq (.seq (.seq (.w4 48485724783710338 170222007247343535 159812226366506282 141238988103157474) (.w4 126032763849737570 133214812547389182 79174533441071342 133068955562215278)) (.seq (.w4 255372139339782754 147848783867481762 231302077184645483 159812226366506282) (.w4 54405439574977030 133209512467307106 129981449408555246 208653674285600874))) (.seq (.seq (.w4 215266065247309470 351845915362574 159814854804964590 372886318424982882) (.w4 140389722807277310 228913495556689818 142641793455033910 116040475206296390)) (.seq (.w4 119285421706775894 133915880162002814 368665915973767298 129981449505935046) (.seq (.w4 132787411671391322 93382412892213354 21749239911616170 131942531355974818) (.w4 207099249308140098 133775060877513982 131380449043482462 139410178457149922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 340797870383106898 43422052915285794 133068955588169418 255372139339782754) (.w4 189120511964284362 127301089131170621 4300363942662982 378517355453547554)) (.seq (.w4 66923787546595006 148693243235739094 52147206154686150 72663600102448218) (.w4 132225552709131970 305196023219690658 101974006339800766 66922902717138998))) (.seq (.seq (.w4 255369764027180502 50179465737775486 208650960913760258 372888715209674458) (.w4 72694827731721922 133497314118669506 305196023226506402 142641793455033910)) (.seq (.w4 68330307696791674 119278687243798554 148693243424868222 141936155796243666) (.w4 78744967762347362 317720650463907426 66923091755735650 368665916056085974)))) (.seq (.seq (.seq (.w4 52147206154686150 257948037206580314 133631866675075705 126032763849743522) (.w4 189087801490344126 368665916140231266 131810353857112582 147855110429675642)) (.seq (.w4 129981470821779658 171882911017797066 46513754955121350 250451279250002302) (.w4 133637029094556918 55240084836910434 141937792251008878 191198163732072382))) (.seq (.seq (.w4 136311509648607702 148691383461678814 340799889006334074 222158091901019586) (.w4 378524725722554850 255377868557979326 31567635027398306 299000833459028686)) (.seq (.w4 15692657423488518 148411588089807906 7389712437546718 150100386112274450) (.seq (.w4 378523785057869602 133209495208267906 46380692895371370 206012437875064842) (.w4 312795495367648661 132225002852519058 317719233027970782 136449528582703574)))))) (.seq (.seq (.seq (.seq (.w4 371762157972033094 337842215811354790 353830186452274 148693243351074230) (.w4 368665916168013138 312835657665161734 66924204244805077 115653275244365710)) (.seq (.w4 67768624879970265 191196209696540886 371762157972032726 61433342004891814) (.w4 133352015146984262 251991935461302754 46384253217607370 260154817035700026))) (.seq (.seq (.w4 371797797848163714 104363691757996957 128285392574155914 114777269519721878) (.w4 112100336806340450 371762153663434178 142648995881881094 106329876430261834)) (.seq (.w4 148557732733325006 371797797620354854 69737768705004857 142506020734045862) (.seq (.w4 115626495292711750 133069432319055222 106337366674975046 147855982308297174) (.w4 334085309004849634 172763000096887349 66080762770689834 55980258037925002))))) (.seq (.seq (.seq (.w4 178248072911851217 132088143753976214 139824401071444074 62982042663850798) (.w4 178247793665148471 19493849512483222 155023372068130402 146863608834235514)) (.seq (.w4 68618650355699226 133214043651512174 142641793455040750 305191380540657226) (.w4 132086168067181442 123363440623063146 127583973088890578 132086485903545822))) (.seq (.seq (.w4 101513947684737130 143626002222222702 143660709855300174 311808426151969165) (.w4 265962523490324190 331091974364922409 143626646314753414 142226152061863766)) (.seq (.w4 345444123124895230 368665916049788058 102256164175154762 104782459611187410) (.seq (.w4 127305865157086434 70022091137157130 66924062393440426 237645443314289630) (.w4 173744464531099298 338406561430833186 10543119536350 0))))))))
def a4 : List (Nat × Nat) := [(1859,37187684856811866776049632169129290014846845609454450529391137434728560998109333457438432248457322512),(1814,61662596272682677897265196),(1688,495228005427979701777590485020),(1463,2525702326745929105231274095148339827103539311063861657631),(821,8133877673330179733002026847961200),(2373,296760289479410146184517967986189524615212),(1637,1698682342965895701256615891851088294041907146733900573985243855683589),(1020,13528932766222641609936657166922912858749560513959606945263141611282890780),(1889,1550076036640836002613697445648410345304440836),(2454,7040495797478211069497324644827153373278712980603080154480822516782981148)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133071347674326617 147854045391692614 176530538188712454 74455640637994) (.w4 54826067382049826 345444247579854666 378524725722547234 173744464717751574)) (.seq (.w4 132091828777586210 107173656887628514 142498298386654610 106052477204367302) (.w4 132795134137667270 19497529421697130 253397850055973894 37367476286987642))) (.seq (.seq (.w4 158544863116986186 132092674941593470 72414628349939234 67485861260890954) (.w4 103656396746722278 125049319436781510 368665916217563306 334050124632762886)) (.seq (.w4 52151032776563298 16928874654142142 46802097609834738 64114526652799358) (.w4 54678518056295454 128715984622391002 334041753747132538 132787411786469026)))) (.seq (.seq (.seq (.w4 133215722911895366 133915884484235370 54114099043045506 260154817035700026) (.w4 338650117373498082 87190247925289310 206570444355078082 264660886477147805)) (.seq (.w4 46799241666303974 338407368994654038 81419761702216754 87893557409941382) (.w4 305196023227549634 43421868239694342 52151032776566038 251991935464705726))) (.seq (.seq (.w4 63413489308602058 45952359758890394 260154825625896190 281862539748381410) (.w4 131668319373168305 371902891065018198 185572710063215918 107316069660168422)) (.seq (.w4 142508258350140254 255372195168718806 137575428328981962 147848796938503506) (.seq (.w4 148693243235870958 51439562778281738 51721046339814682 17529069510925538) (.w4 18091945313148746 198376510083891870 4292972470144670 378522788914594850)))))) (.seq (.seq (.seq (.seq (.w4 47925652542656634 368666362733992954 51439562752459178 260154825625895122) (.w4 102811227584824858 342354061687590302 308149186919993434 200203103864950298)) (.seq (.w4 73396702643819838 222157941542684550 142508258393530850 237645443488747478) (.w4 132787411786469026 148693243228786794 281830700950819554 118019775408351614))) (.seq (.seq (.w4 128142512045231830 229898726668698498 340798158392727090 116182466782367130) (.w4 68048617939602402 73257880747968374 138839763566528538 231308171900294242)) (.seq (.w4 355577308045452674 98308178691690150 133217346460257854 142508258393532654) (.w4 132789842811233094 344040480562024554 14990134033059406 51439562771465118)))) (.seq (.seq (.seq (.w4 17529069510925538 198337431475265354 15699409160438274 371899949001811330) (.w4 99749157446684794 228074224752463537 116041639299323758 345019995033766994)) (.seq (.w4 99716537103092458 102390407658540714 368665916217563306 130402978982603270) (.w4 14993080267512826 7390287949529734 70963645317138 54958524168471982))) (.seq (.seq (.w4 131807910208151370 147848783867485274 132050074459902690 305193128378567442) (.w4 378524725736181450 14993080267512826 7390287949529734 316913578699325458)) (.seq (.w4 79732526713080673 229614176663703098 132093417873410650 128708339466574366) (.seq (.w4 136446320096256838 22730098701959170 138841863753369090 37225523254990342) (.w4 43139865023156078 148411613561159690 260154825625895122 47932464250687134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 378518012689325050 131951065795333834 54967302934693822 52151032776566038) (.w4 132793072473939786 76211657710735466 79315579877134598 205973391511103870)) (.seq (.w4 68190158829328238 131669590497234602 37230668469439990 186692304964626762) (.w4 102390347511828418 352301175086922 260157333930837430 170085792430365690))) (.seq (.seq (.w4 305193265956726038 132797371921141450 255377868557979754 344178220095150691) (.w4 67486892060124562 125891914637576054 243686984751548539 316174818633384374)) (.seq (.w4 48485200881979258 132227399491329254 125328870191730374 133208507674730978) (.w4 133040163201159274 338407257294183654 67204193046308310 147848796771911706)))) (.seq (.seq (.seq (.w4 239712504784693486 132229293558006826 14990529051566874 52004234966925658) (.w4 101964690462279058 251148090227098870 364450126601192758 133634357750206242)) (.seq (.w4 48488151520841594 148412219346065974 368665915947814402 191195947764744466) (.w4 128712484301374722 133876908524118854 129689975795946122 174450286537018978))) (.seq (.seq (.w4 127020065176231034 104782279416285086 37227125170833582 129975105717734946) (.w4 340097443062941706 133071931753696198 9648568910545242 222157941564965306)) (.seq (.w4 368666362733994466 128708782107856438 176521372497945414 133919423194006058) (.seq (.w4 37373905850145530 132226755168896534 173746371584921294 67485861351986490) (.w4 338407257277271014 103656396748302206 222157941571260638 142508258617659082)))))) (.seq (.seq (.seq (.seq (.w4 147848758114067270 117729143627817442 115900897398951182 131380449106267854) (.w4 305193991820084854 133215722911900486 51439562791921902 147848814111694050)) (.seq (.w4 148693243235864354 155625011439407226 37376577259114157 274935259934690878) (.w4 153338177397919450 305193270095318994 255512988300551730 353259031956994))) (.seq (.seq (.w4 132366440571405750 128704744781710266 46947074199326366 378518012689325050) (.w4 368665915975340874 230283131934937194 133494440598112706 132514719864261854)) (.seq (.w4 310543309051727530 89582205421820298 81278448672639862 68048626534910378) (.w4 154320715480762246 106893397418511330 46383329979993062 19496181676575310)))) (.seq (.seq (.seq (.w4 74279343161802 51162155384252534 260161044747453750 128011996450069498) (.w4 317718807842466310 147848758114061826 344037328042271202 373729777026403918)) (.seq (.w4 127156941625924703 42858596154409090 22871162774427130 16114457571688590) (.w4 171781226440754474 47922392581474190 338413614028753902 69746977001508322))) (.seq (.seq (.w4 128849699916549798 129975608253812514 368666362733987026 46941000126924298) (.w4 48345210654360742 98309170862555338 185568015658454590 107457756164330470)) (.seq (.w4 81281734362465802 339390495488673818 344040587918779862 131943523651227214) (.seq (.w4 128714129210934530 52151032786522070 378524725722554850 52189829231087294) (.w4 101686591508909785 255407400795441714 0 0))))))))
def a5 : List (Nat × Nat) := [(1467,1361811120647503323555561562158),(708,226009356612374147165429847248351213730812201709854725),(2329,8377174963781759682919463723794456),(542,121202857151646998939771016),(1874,495228004800790386227693215773),(370,7379472336589987250220),(1814,16836105672346578780495113950855045077181961963980719871625136652370816468202188779439047477881974068564967473196)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132791302795238489 139411733006845282 91834313429847674 36947673183096234) (.w4 72843201657898026 132787411625512614 223111356679004642 132507590225241062)) (.seq (.w4 179659197109964494 132373256565365346 204140184334044730 56792221558838058) (.w4 12456717317637574 80691739691858 259591729876895598 131662143341405654))) (.seq (.seq (.w4 317719233044220218 128849699752189258 133215976391378274 126463914143328494) (.w4 378515994052854034 305190834861182626 136308370041015998 102010900109659870)) (.seq (.w4 206538506959523221 352301429362350 243690717179610358 129418310651153694) (.w4 133634405200628562 48495345594732142 148412219223645414 9644377323802314)))) (.seq (.seq (.seq (.w4 131812209236184742 132795133948397878 373732753409642602 640613887941863) (.w4 72359469581450 54256305593059102 37510619052183246 133772466839291610)) (.seq (.w4 378524725722554638 82546563520073226 83109504892997282 128708485686822346) (.w4 340096399200553858 338688135191792566 260298045746384494 8628244759384170))) (.seq (.seq (.w4 176424305201709058 37234254877495034 340096090079432366 131663779567963758) (.w4 82546563461220666 52145771441629702 133071223111229922 201720078787747046)) (.seq (.w4 230883923485197574 112101479190695198 133211711465395038 133070458603251950) (.seq (.w4 132365444139129882 83109505005853622 133635341292734058 308848420354855474) (.w4 126456449612058206 378515994052854034 82968866237124258 147848784103146954)))))) (.seq (.seq (.seq (.seq (.w4 317155939472153527 68050658098742630 190919836947388162 110418895563858114) (.w4 129552936334985086 172619625599143482 129417545848521058 9651768743235042)) (.seq (.w4 128712484313042902 103657800963133090 131942531475901382 134900995372288298) (.w4 264524053141590150 52145775736458762 373732912314393058 133491533028561547))) (.seq (.seq (.w4 132508414859221546 147567751230068254 179655482231819994 14717171751913374) (.w4 115338101886361274 67484005835016366 107173068452600002 166995409037239694)) (.seq (.w4 9644424460832902 151934169891672018 131812226463107970 133211960718330166) (.w4 264525255613163758 37228924775501470 132787411625512614 379123160709407202)))) (.seq (.seq (.seq (.w4 323063580997784085 186272772487316338 2604023934682674 48210902670966798) (.w4 149119381429358174 311813094671847562 132224006681726686 368665916140228066)) (.seq (.w4 378515994052854034 260297912538042018 83109505062084934 126457145274081762) (.w4 98175046778586570 127160669724288722 68049240842217171 113929039179094214))) (.seq (.seq (.w4 133774343617057810 257346312271496218 317726431285683286 264525255595461506) (.w4 129411979648241310 260298045957809874 82968771742211402 52145758501801638)) (.seq (.w4 368671164521057982 67768835230048583 206535260015758622 133775060854967462) (.seq (.w4 168397672791999426 5137319918767838 129417812137156934 264527677976684242) (.w4 128712484259565254 133214812450656214 9642740715694318 131812209236184742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132795133948397878 327435032222601322 118158362284461774 146160346576784810) (.w4 83107709853833166 125053094692596098 327288987102154978 36947634531411002)) (.seq (.w4 238058597695032486 368665916060012254 132935635289581774 378516006937632074) (.w4 305193295877050022 373732912239283722 133498778590025679 133355730516126158))) (.seq (.seq (.w4 209634658745912266 105345401020028834 214423925180533158 129693630764616870) (.w4 327286165223572882 326307132037201922 133915802657561894 47222063902033862)) (.seq (.w4 136026925268409474 131667971396413646 72834186524954274 52147098540640566) (.w4 133217346481360574 52189975465627754 129982592096472781 133919655426071150)))) (.seq (.seq (.seq (.w4 15985256276234010 52154490240175818 65795796115168479 109286080773951190) (.w4 357272768171150950 148697976286678690 126321209551949534 133208520559625210)) (.seq (.w4 132936253688850670 164426529864228062 65795796208387890 109286080773951190) (.w4 357272768171150950 128432271967718990 15985256276233758 317716471590883018))) (.seq (.seq (.w4 147848801240944322 55106198130829679 368666362733989594 136449154684889606) (.w4 295731913555906682 15974798028638042 40181920872989382 114737000853733386)) (.seq (.w4 133633996951725046 65098353406968518 292249084750397450 127167571519936682) (.seq (.w4 293650361091294202 260016566617312206 114811118113203258 133078473239891617) (.w4 35821545823472830 147848801047357958 133078142504969275 293658727456119802)))))) (.seq (.seq (.seq (.seq (.w4 317724193942081230 326339563229220546 256926041112645337 142500664934209846) (.w4 103663118117446470 50180849674555078 168400632114642946 127165634430697618)) (.seq (.w4 133208520414006754 774526828220522 35821545640633154 308250441758878214) (.w4 174727951975779678 85220021685004450 317724193663815138 260016566457011074))) (.seq (.seq (.w4 378514568341950114 373732912308356554 133917104150839443 50181068740568150) (.w4 131098454622011394 193030551473557210 67486823367773310 5147297428868162)) (.seq (.w4 366273954253442722 35821545803812550 132930910715849222 326301900540288222) (.w4 368666362733987274 246362792321384595 222863626080037214 12738200983373186)))) (.seq (.seq (.seq (.w4 351845906056602 139400501670248462 133913088158794990 251991797948293058) (.w4 148552956637159538 128432916067975314 133208520559625210 260014101365198954)) (.seq (.w4 280419447738377275 33426581771063874 5173994669149762 293652014405590953) (.w4 12781240842522318 297168437223817777 132091351975926318 127729039802963462))) (.seq (.seq (.w4 15977585783803446 137713223984418506 128855669775339230 129412632648027842) (.w4 91693211822269498 82689640900831614 6696388860513970 378514568120443362)) (.seq (.w4 52154490226540998 260016566434472774 343154640335212194 297172921212013646) (.seq (.w4 130394741226015490 238062029296959850 18227478521385970 137575247830384838) (.w4 355583763515772638 79169185971899982 122240908962237638 372641651511199614))))))))
def a6 : List (Nat × Nat) := [(2484,304929226423012403929887899207655996113035),(370,900814492802744364),(1847,7379472325040954245151),(1691,63475789025997065108516789830629556229),(177,56328571899914154222495121172657856528),(2318,60452748115852815084388383),(36,17677103218111696029148603088000424612003884673304893503782928),(90,82417308379573340002137667116559368236),(2111,28022784569569793624898432558853286130642062559963386281713687),(339,4594297909886821170137592914256232085998198789),(2647,35135652006714424703135848503601738800956883859196947354173949901973685414102884322184006529072726042)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129416055841820353 48202909741551318 127157413813101626 368665916285846986) (.w4 372649090216171690 133212063836481853 371513376514707562 67767830179947401)) (.seq (.w4 83679241146536210 373732280922871622 132369975209797455 132515703667890458) (.w4 43428851805398862 128006756477767290 35827004488093250 142639035748395526))) (.seq (.seq (.w4 368665915978228550 133915837016254002 66924186922455170 339390512686769622) (.w4 132929880212704862 8659867519753438 208647343700945278 15979716075395354)) (.seq (.w4 317716471590883018 131808592920644630 114495080677085290 127304469530743970) (.w4 374998914038696502 174866563386248914 132510399271210490 128142494735607954)))) (.seq (.seq (.seq (.w4 149675832962262302 15270243120780274 211125590098650 133778247679412030) (.w4 8656573199493438 131803980348981250 305191376069006814 128855669765115398)) (.seq (.w4 61999401378189050 66924341576796362 119278506828178902 132930524469987198) (.w4 5140996516945118 15983662854897962 378515066335462394 147851511466495690))) (.seq (.seq (.w4 46947073115400574 297311974243143262 297170353069293798 102810786174011950) (.w4 187261701637737534 132510399135288826 133630634009363790 179656212323173682)) (.seq (.w4 18226911404032254 70379495293126 196962271766316442 305191376068218422) (.seq (.w4 48206792520041466 128856022144581930 364443842954989062 52143727052918494) (.w4 41880653576612358 340797870416529610 339390512719530410 147852666593152622)))))) (.seq (.seq (.seq (.seq (.w4 5183508286606942 66221070649462485 115053053558064998 133211999448008558) (.w4 260016566381652206 5182060699258986 12739987648358241 65796809597718222)) (.seq (.w4 52154490226549218 349497194634874562 85225553703931162 371478668676631434) (.w4 156018657849051350 31174365258783542 261139923748201758 233135727633442658))) (.seq (.seq (.w4 9219093856850930 20760765961667866 14989536841761910 351863048306702) (.w4 51159651262075058 260161268124157374 134908004529143954 128004561876094686)) (.seq (.w4 52143726947798558 137719567431569366 147848796748713798 378523432823105774) (.seq (.w4 221029945748914323 39900609163237450 33433488154230786 348960636377304790) (.w4 365991908070590838 133070458816112066 326303816019148946 15981640004210642))))) (.seq (.seq (.seq (.w4 305193059694609402 378524725736181450 122519320795121098 105768648578762638) (.w4 355724655825454958 109708349051573206 378524725695024070 305191375998357058)) (.seq (.w4 326303893376274066 105809102879658090 198517707043838005 10918315844245442) (.w4 70388189823902 54403434096820234 44685507656877774 77766381050597430))) (.seq (.seq (.w4 147848547716244374 128708786183013302 148693243247141702 131773869408060626) (.w4 197388186522819782 368665916217566606 134760657086261766 127301831183666978)) (.seq (.w4 248618436439516650 81281923260426762 53138759230622122 305191376068218478) (.seq (.w4 52144259794276006 148411609351006726 148693243235864702 133078546030855378) (.w4 260968512896307306 45952162208229442 633320845542810 51159651245424650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47932674737374654 275077444916813026 368665916140225746 326303893332240902) (.w4 133915879984139990 275111117349654658 260158313199109549 197424049548103462)) (.seq (.w4 81283044335757017 373730532897261994 61433341927526347 117737265432992762) (.w4 131776154115313610 81427797760084250 353322819641344002 144189506366939250))) (.seq (.seq (.w4 113229333194548954 133075689877741722 222158478438108094 69880043814719178) (.w4 52147317538234850 326303893376281094 353777628450922 377389445524692742)) (.seq (.w4 135742327808269070 279473618712203402 242565079164456657 208087186250074402) (.w4 10208417972162358 238342958781898502 66923091739221402 106197398127453006)))) (.seq (.seq (.seq (.w4 127163100459114650 99435040864274370 151937369470469434 113936954828196910) (.w4 50317794810341582 136026869382053894 133631265346621122 244155909287514218)) (.seq (.w4 67487265971967265 100560884773365190 113934446565861866 367540587398761518) (.w4 131240742384242370 128426864740339402 133631265552010918 105810958234226794))) (.seq (.seq (.w4 348508656284928809 129980307016846730 133357731717647306 48070414411963162) (.w4 368665916217560670 133772080164310594 149120343588932542 241857380241573422)) (.seq (.w4 33429210207686366 378515066354732758 72290800404015 55669371358479854) (.seq (.w4 133212089451349306 52144336830933230 378516702724163274 133033810738876118) (.w4 133359608881424466 140246528572590214 361767627348053618 133214812392859802)))))) (.seq (.seq (.seq (.seq (.w4 131950709034789102 52144336830932026 378516702724163274 317718807847440086) (.w4 142641698738081390 127020562306401838 332496377334015214 32300608900112498)) (.seq (.w4 133214812450652466 35968386279352558 105768304922396106 142501218947377670) (.w4 105447892910016046 86066035851070738 321525171246015898 128849811398003654))) (.seq (.seq (.w4 321554329601904746 369514064659023669 321518853177542174 10766420347260578) (.w4 368665916217563306 35959448633413286 105768304922396106 128708945088555526)) (.seq (.w4 247874231125607982 134056518550095390 129409587317646786 368665916054372658) (.seq (.w4 105768304898936534 55663268282437738 365998483667190067 260157196604346054) (.w4 32300815028263394 378522788684694086 326303893402093002 28086939725041770))))) (.seq (.seq (.seq (.w4 321552319557208962 321518853386737129 81529553620642 55665604402152006) (.w4 33428381276898302 133217346571800278 131942986971031790 372992757393073210)) (.seq (.w4 165272380708029438 375139806319280974 132369206411468226 335176801913214762) (.w4 66923336548157642 99441625086232454 355155121693593306 378520254772219486))) (.seq (.seq (.w4 142641793220937162 136449116006458182 305191745455460062 108870405247404166) (.w4 132480000475860642 81279939121583198 66922735239243062 378523875511052182)) (.seq (.w4 317719228681618890 81983647997038302 326303893355176418 373732912313469974) (.seq (.w4 309977992522671415 99434379265122474 35965692412275070 353830417272538) (.w4 288720118 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2515,4795007346576729102530457082938160841980453006),(2589,29319808788892980928028677),(2520,5131994383793906300432427891916844),(2318,7379485853985938964511),(1010,50059118642364886960564244472895045327509569806475),(1402,2810083113281050068708905477068477689993060396),(2486,22016522519515871429164380524171368892177507819659),(1985,343027723789193162024197974707180858204189),(145,85407057118378505991572794325961506860),(2284,4198966396268374163570121106489360),(751,76169706121575623946141740),(2650,38387564214350130228715525),(2523,702384846318572884214043275816607219548188),(2381,3434659165213380905617171908997122624913244188),(2090,347130055557396322294908143935419797586059),(2202,76674013143655239746009791293148701215921539978267577754788655549257733210117)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129411288369799281 108871285713872182 52154790872942874 326303893567899586) (.w4 133071832997626614 35965692469022826 52154790887886554 122061852925562590)) (.seq (.w4 187254516154830174 320534330673007902 373732753409641350 322642751567072543) (.w4 99434641463125422 129973061544909422 259312775812681214 364446819581762002))) (.seq (.seq (.w4 355154902333850066 148412219228360482 378524725722549958 131950709034780106) (.w4 142500707859506234 373729849890639830 127720183593215855 213713894197893918)) (.seq (.w4 16398427918900926 131803121083417522 313216342221457806 81278169448908506) (.w4 133352852680674230 366130635488955930 110841752495662786 77760801754385474)))) (.seq (.seq (.seq (.w4 139410861319851614 128011996450066030 69877754373417478 142501219126808230) (.w4 8665051542392790 151930050760213614 355154288219066594 188345327500075490)) (.seq (.w4 133779269854627182 109434051203632846 28079111369598402 249320414256234502) (.w4 16401391545686482 368665916050834354 326303893332240902 142641793224609898))) (.seq (.seq (.w4 47499282720427594 103657800938751482 110840086047165382 179409277378694078) (.w4 305196023403843233 232608396046306982 293368186030196517 320393953982484086)) (.seq (.w4 107736782964723338 67768470145795966 108439091949807002 132086017691814950) (.seq (.w4 226666153906349454 133772080202981590 326303893348748866 24849862716231634) (.w4 152071492705125486 149120682647817090 58758904274817430 633956717365054)))))) (.seq (.seq (.seq (.seq (.w4 16400004193524894 186277316642803402 222154204945650666 378524313498223538) (.w4 127159548500182474 108449407164714466 106049079864665982 52154791080954754)) (.seq (.w4 326303893567899586 366104231106515050 378516823189949450 326303893348746698) (.w4 305192479852925034 255653618586396839 67487501998558114 110413385342461634))) (.seq (.seq (.w4 77760801754392562 129981449600044638 33295589478040134 128849811398007250) (.w4 69877754606325218 147854689521836514 317718807842590674 42187666352440494)) (.seq (.w4 12738067744228545 66922138188319942 292249334038593666 42154938792486730) (.w4 42996657802381102 125056096753746054 368666362733992106 326309180453490206)))) (.seq (.seq (.seq (.w4 30617599192042430 224550693622062514 357693747830787618 305191376068225542) (.w4 109707906841250750 87049613627690662 83819557461888402 129412087261235062)) (.seq (.w4 53280355791081698 377247337947798546 133916266434337550 355155108587704090) (.w4 52154490240175818 35543694499621246 83813050726679418 218506330277088810))) (.seq (.seq (.w4 213572989048389922 128426864518441442 25547081926510026 368665915976778646) (.w4 109004129283802850 359375218884152442 119284975106723606 243690910626547582)) (.seq (.w4 136026869295547630 252838864374140690 152071368154875310 234092596110502094) (.seq (.w4 359377246095742578 340234937616894902 243694677116522094 127165634406974894) (.w4 148975272277774098 99435092246335198 147854689521830958 359419199579688102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 357686377600063089 115061600585852338 106197398127445870 69880043595571354) (.w4 132935532184281570 109707906709000414 113931508990676646 132475332039485646)) (.seq (.w4 133490712551949298 127584599877550306 218501468631796398 109145356156998858) (.w4 67487351662774974 133218394653788022 128434509557999854 135745458726700490))) (.seq (.seq (.w4 326163770113330882 368073671424020702 131663964130445642 303087288935456490) (.w4 161221001407172130 145878373305094486 11753090086544438 126172174085587282)) (.seq (.w4 377250786802336034 202173381350337002 12456485389403726 113937964022694074) (.w4 196966120102890542 378524725722554850 326303893402093002 294075129051679678)))) (.seq (.seq (.seq (.w4 136026869295681650 105803919065026242 377539825188282677 147848796820276442) (.w4 149118840056654062 148982182865080086 316424026594283230 279865624770318134)) (.seq (.w4 35967402639950290 135745454448515886 279893146741444746 343894103716993653) (.w4 81981930020997150 64818144415811506 33284916620366402 113375009923600034))) (.seq (.seq (.w4 359377246270327754 105768304898939694 135886131807195278 132937774185385746) (.w4 133214812450662254 52147158945835246 131950709034782238 357659981844390970)) (.seq (.w4 321095992235986874 66922761026740138 106197398127453006 294082198367046702) (.seq (.w4 293650902023081546 133491528611602914 326303893376272226 133773016472947858) (.w4 133209624344463182 355260061493569774 108448768486738294 366131820908580834)))))) (.seq (.seq (.seq (.seq (.w4 113227366308839786 66221070761791190 355155061277919078 368666362733994466) (.w4 364415381495809482 99298352277586386 68051933705604790 166565306729434794)) (.seq (.w4 81981930191915258 222157941570209726 317725718435275234 342348632819050034) (.w4 19496490924445750 131808597139456002 133915686807080082 378515066340970626))) (.seq (.seq (.w4 373732912534064842 260153735049944291 133211999365301586 132224461947742446) (.w4 133071832997635950 66223011131396202 322510835990335034 371902839575742598)) (.seq (.w4 259310284872814242 368665916168021398 355155087035017734 136449528594370518) (.seq (.w4 260157308254883550 132930627517352910 198063163453673578 288584434061477958) (.w4 81981930019297058 66923091700026850 81279256106182102 373730528799950718))))) (.seq (.seq (.seq (.w4 119704374318892963 53695275309010570 122935839000561122 74322262166642) (.w4 259598215390760662 133212054996199682 52147158712527086 133358083952288582)) (.seq (.w4 133915884267835514 120122635414343810 20340623981348718 355155087037901318) (.w4 68754288631582826 305196023242107118 22876968372118342 292242762517381646))) (.seq (.seq (.w4 131666820558160170 302515233561182454 48484196080622806 55248868122233526) (.w4 133214043850342978 132223959203260654 317716471600064366 133915879971557502)) (.seq (.w4 66922902777434242 339390512685589974 133358083952286946 308119947856645826) (.seq (.w4 15977727255055898 67486243766338002 368665916175623598 355152643502575158) (.w4 242322382 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1691,945862964183048384018492547116),(839,23295503724103286645141483593367007444152074584143),(1988,11249351042572769322865179499344265368829696589753537102168071),(1139,36225682138896891951059161218089574430),(2523,900816144285392940),(804,29319808788896281274851333),(488,1434583462865533544578231074098860288743020772552297660432),(685,2609483949016144540301852784596159280240230430),(1848,23295369881518143933298780552724559757134396981292)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133358084095545025 126321556496420970 131810061725665974 170230382464274034) (.w4 52713832346229518 362201076008226 129971691169054726 253257112503387962)) (.seq (.w4 65803393886005510 136452934332122662 148552956716715810 368665916057260154) (.w4 355155087019675190 132929802647972358 260192943584256482 49756223375740629))) (.seq (.seq (.w4 50180008012222114 133214812345795814 128846762227214574 305191380577619558) (.w4 129552128711527330 338406565726070306 260156410600952030 147848788409781966)) (.seq (.w4 127019468339321295 108871367357042338 247068739007480106 305337074125448386) (.w4 355155087019675106 340096107132955142 129552128711527630 338406565726070306)))) (.seq (.seq (.seq (.w4 15983400913539294 126322545218883274 260155384095254446 147848788246602210) (.w4 171633444263536878 265651022465404450 44263643089806146 492604850766474)) (.seq (.w4 14848266744823814 311808430338151250 348962607650508510 222157941564965318) (.w4 52154791093538506 129693527892758190 305191380368959406 67487145708818030))) (.seq (.seq (.w4 260157883957185510 348998298736070610 365288169176501969 176277735110419346) (.w4 33284916609882410 35683733005340322 128856722234609326 73264769900809830)) (.seq (.w4 343473111011626190 151936446028384134 133772990874849234 103663809667999614) (.seq (.w4 70020957177580494 133209624297938146 256467086517669994 127300453389110810) (.w4 207809460764876142 133916266643132118 132223959203647030 152915213493151598)))))) (.seq (.seq (.seq (.seq (.w4 340095557378189230 119278420947306350 343473793948387198 151936446028384134) (.w4 133772990874849234 103663809667999614 70020957177580494 133209624297938146)) (.seq (.w4 163716155364020330 268606140272280502 148839229097314046 305337911879073794) (.w4 65798046548692774 348962629240164058 107314403217575522 340102467980299886))) (.seq (.seq (.w4 151928255522351022 368665916175617614 378524313404769270 106336868473832906) (.w4 147848801283018434 356279311978765539 74335165425818 131239574296664930)) (.seq (.w4 35680859855067306 129412177470099118 66228539616857798 368666362733987274) (.w4 131773405330607906 308854308743489690 110278158086245486 105344052353502106)))) (.seq (.seq (.seq (.w4 125048593714449466 142648695239022762 132929725410511822 305191380386386026) (.w4 288488218119439286 259881863334144041 66225790931240650 52154791093538506)) (.seq (.w4 133071244793155246 299426846133686378 15981858934030774 366269315592947534) (.w4 317578100410748582 306039993052635722 108448996106243694 70025703116704882))) (.seq (.seq (.w4 368665916049788614 378524313404769270 305192488642217418 147848788210552414) (.w4 323916298511952254 153900899649523110 229191826785341719 48484196084424854)) (.seq (.w4 131807308946145734 33427174607101910 65098353444851414 22870299302101302) (.seq (.w4 492591946727950 44826253734645538 292245481250162210 148552956890520570) (.w4 142645383815695238 222157941571129298 35688204088975842 52154791080955566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 260199837020262094 127297717616191457 129415815238058562 136026869294895214) (.w4 131801158448480871 280846552128884534 157698269228631826 222157941497071310)) (.seq (.w4 21604641251201162 133919101071590018 133210053541564186 305191380343662830) (.w4 128715649650200230 52144328334056674 378524313419321006 157732040677950959))) (.seq (.seq (.w4 88454720710053545 157700378088377890 72303680757506 51162266758086674) (.w4 241437036074698174 21604834637454354 241857380202120306 133212033521485658)) (.seq (.w4 132223959203653870 135742899156625262 148978566499077910 106188571837009630) (.w4 305197182865451214 162453628046872270 233272930484552154 132082135278879230)))) (.seq (.seq (.seq (.w4 222158010249190210 35680872799080138 52154791080955566 136026869283360462) (.w4 260016536391059738 17847790423317730 243687650488419569 148974774040592998)) (.seq (.w4 233237863054773982 33143680965083646 88454054973345450 135886067393302050) (.w4 106187094368259806 260016536552540102 133356709583595726 147848766687609846))) (.seq (.seq (.w4 214238186388531054 109710586972016646 133774012889762958 131380453401235126) (.w4 11897697556308190 127860207898395758 245523830562422786 133915867087445802)) (.seq (.w4 241861451951574810 305191380343652966 128715649650200230 355155087019675342) (.seq (.w4 16407468738940418 133208576085657034 296084430717915242 369085572900262265) (.w4 135741666159562550 6545734185324034 50174304057753954 11470902247588175)))))) (.seq (.seq (.seq (.seq (.w4 137012907778185930 377388264397407626 320670373660402006 243687582053631222) (.w4 38914274169527294 135742396412137578 133916266530807974 16396933270671130)) (.seq (.w4 45529795117778238 67213099671324050 183884397058264346 133775056563538990) (.w4 133212042141566818 21610585488304366 131950709034912714 133352698306567390))) (.seq (.seq (.w4 355155563850957814 52152274181630470 219315214064866 269056111023816706) (.w4 140812162813728821 51165578404502546 38913917707814126 296048687907275874)) (.seq (.w4 148971174768476626 135745454551797470 368665916175617818 355155087019675202) (.seq (.w4 260190023234818154 134197741543166337 211190022078482 125326867600737394) (.w4 136456318882750518 2748467906678522 40039821996007218 39337345618608262))))) (.seq (.seq (.seq (.w4 66643119916123126 172061683638763655 130397485840798354 39899080134558334) (.w4 40039821929809038 136446225469081178 66650713747660363 147848796752387298)) (.seq (.w4 146869328689604846 125048494978312250 76776159045554282 179239517933119870) (.w4 371303164441594858 72011622062462 308148697493871398 264942683432095258))) (.seq (.seq (.w4 81418705104472458 148690833756852006 222157941784776390 378514563825471030) (.w4 132230809579097722 16681410429790062 76781613599360946 142500729211522726)) (.seq (.w4 133208533443350210 362368360054597870 108306381649677069 67767529537342234) (.seq (.w4 109431482685524214 370073286620685678 377250894470515726 131943510669461638) (.w4 126453133665832610 337481186 0 0))))))))
def a9 : List (Nat × Nat) := [(1093,77078356138428424468439179),(1120,1312245761266761493793688756236),(153,22016310627045291418201509177725155536310217695279),(83,5753897175491277448334215789541183388643467290),(276,5753897177318965942536359273216139564836700189),(1911,53337240937550264479075883627760058397),(1848,900814492803137580),(19,436938677557557959410630214453187210985479),(33,1940354048045485250243125214120686370104254480),(1938,132060479235364725565992514923673444129706039086984233577787506693),(2680,7379472325040954245148),(578,1366751697650368971393394130974),(2574,808880684885153826596434701762134343098265785154012262471995144544272)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133217346571806777 35680872574953710 260153975343229446 147855569990387146) (.w4 129971691468531771 129419414389329606 74391100269026 23856093087073390)) (.seq (.w4 377250894195134018 132230809894322310 133219584091432814 370108922072475886) (.w4 68613491994468917 264942258299542922 81418705104472458 69737768461084950))) (.seq (.seq (.w4 130397189350428326 51167390776494002 494327150608386 23856093087073402) (.w4 132930906468060738 260164304622528994 378515066547801774 147851511466495690)) (.seq (.w4 22457914034530583 362329864251310082 132223598659306486 260155281011451758) (.w4 368666362733987274 126041254117353750 247074524321219138 332219167122067566)))) (.seq (.seq (.seq (.w4 370079510053461378 377246839748497090 39336271913881250 305196023220873274) (.w4 378514563825471030 23866255067121510 355155087035014370 77346082949009514)) (.seq (.w4 236660413161383362 106893414824874666 68048617989279194 295061468046625690) (.w4 151928255522350530 108862562651941102 371199211222568914 219068226912751746))) (.seq (.seq (.w4 102810777564941278 295061468046756762 103656362190120806 69317725019637702) (.w4 371302816606129174 72011622062462 23858983582374706 229624543545755162)) (.seq (.w4 244531388215002702 244568247596420730 356534571441006901 131943523560925458) (.seq (.w4 103660622800431414 133071832997629734 132365723193378758 33147701095894742) (.w4 125049169002431414 260157226574086822 128433796597351414 133219584162072010)))))) (.seq (.seq (.seq (.seq (.w4 368666362816831970 214555826922563966 47922135048324402 148556023446444414) (.w4 136446083854311590 66643970418878778 214805362288428242 363317848626266578)) (.seq (.w4 56792346233611706 71586414134778 136453381213589146 128856387034091298) (.w4 368665915995390966 131530270448849243 339811655883494366 129975354726219778))) (.seq (.seq (.w4 289997057282867838 20204563398860746 43422285007366374 147848710866535962) (.w4 294075519894752970 132223959204047054 133772458273837403 122241557564433802)) (.seq (.w4 68049953674299262 294082232709351306 103094142437107918 147854109640820598) (.seq (.w4 373730086106104822 133633589156947339 122232516595486426 368665915996047230) (.w4 67063464144213190 110700370573731258 147854109641607054 290880609686327254))))) (.seq (.seq (.seq (.w4 237364092829106817 339814700759582242 133357646108889194 291087554946994522) (.w4 133631265520553482 55384284136286086 249034992108245286 363457877515770458)) (.seq (.w4 338695136069095006 67487355935590610 67907914851223418 103095920653176374) (.w4 147854109640820598 128426890509094870 131805427530138614 148698611821773374))) (.seq (.seq (.w4 342179111738740398 211180361630156850 16681294472220318 292524078892125706) (.w4 133781868400804790 40040492038293030 67487355862581890 117308237815547770)) (.seq (.w4 68049953673774958 148559669749942154 67205296927482022 142501219109111666) (.seq (.w4 128426890509094870 309833707334599670 22212744196853890 67487356177682137) (.w4 67907914851223418 67205296927484110 373732912476915570 55387831967197083))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137572357428160410 22166161090357298 128849699975663306 309833707349024934) (.w4 133595738475532418 22168162374854554 152353672257016074 363459019827257966)) (.seq (.w4 107314381485443954 147854109641344902 133352702602579658 363501153458131290) (.w4 48351056101188593 53695434293708622 112100731960757142 104781106695048918))) (.seq (.seq (.w4 67344947728682190 307302378208955466 133352015097700518 133216418774452150) (.w4 353743679178746094 128856387034091302 291084235165339426 73823257561336846)) (.seq (.w4 29770022622136378 131666274883535674 176274913213877810 128567696405759834) (.w4 106329292095161454 274800741536563202 131811749724753702 67486578530388002)))) (.seq (.seq (.seq (.w4 66781980552398714 307302369618758634 128011996450066538 35680872575740110) (.w4 373733170012950190 294073002973104831 352769566859821522 70375306764358)) (.seq (.w4 39337345655840034 115336418321702834 110692089796169106 128849708285495182) (.w4 126172247204372646 362234515955450802 65798858492684185 96765954753243190))) (.seq (.seq (.w4 67768375701212878 133212544877660034 128856387029117166 156335570599478262) (.w4 226942445149294293 212637510867878 133349223335796846 54964442608897754)) (.seq (.w4 10348768848447010 48495393003218978 67206920373731782 67487355952891762) (.seq (.w4 67907914851223418 368665916071027230 367544925312585854 373732435482578510) (.w4 233554757690757467 148552948234918886 48344416361324710 309833707334600230)))))) (.seq (.seq (.seq (.seq (.w4 38778664125960322 361910606941198482 71899948451502 55381677219978270) (.w4 133775056731180654 112108175151015766 122234028424759158 68049953674299262)) (.seq (.w4 133212544877660042 35681306385787118 106336404506349090 23859073779830426) (.w4 128856387019542874 129981439642675582 361773502976429662 247911067865382918))) (.seq (.seq (.w4 55381677046048790 35685927770459794 183849385512993718 16682822397300142) (.w4 131802777605050014 67485861234026650 294075494067799930 128856387018886094)) (.seq (.w4 373739651118466906 291401129644959899 245067285466914198 33429072801239814) (.seq (.w4 131662040116663047 171348392451837602 244961134032133526 365706365662593942) (.w4 133781791081696978 133631265309796394 131523252448592534 156289704542806422))))) (.seq (.seq (.seq (.w4 67487145460302838 67907914851223418 368665916071027230 148552948121276078) (.w4 373732332712431574 131666322128408923 15551971375648418 98308122888834742)) (.seq (.w4 307302343848167950 127449046496645226 250303221863262590 63542991267761774) (.w4 133350447646317438 133771693791972790 246932760550900614 51159681247681330))) (.seq (.seq (.w4 368665915963409646 367540484316139062 67205296873215174 373732912476915570) (.w4 92678554656867223 132367638743551650 203019339695331462 307302361028561754)) (.seq (.w4 132797071054147690 203060416734498446 131945344738338193 203015448617360298) (.seq (.w4 123501215564498130 67486106031694578 67626431281432442 187115028744703690) (.w4 142498753574275954 5579 0 0))))))))
def a10 : List (Nat × Nat) := [(2416,318538693370743871537756157276210192277546),(858,3529483442244995269340521570762783),(736,168798831366707084426416112983483630321707),(1737,15895213106001122281789328002961321464128988348458),(2637,3529379455281695297397430044319749),(1050,109962706640940),(1526,792315780876008607573877317661),(2534,5132046383925792118535935415091244),(2079,37782510887127570213896221),(2570,343038690122984959496744656573105802010671),(875,1228113597179661712383215476881),(2598,386139056668446862695254277906380384055920590468775952),(1217,53175326565685785780627151708303548448),(1110,495228610333341131642178592812),(165,347128559770188495984817798122814809931809),(229,3150993432767738690508010145474074129478559003877705089057),(1442,1280748865915687826784102074846889426137502581380155316749743298142252),(1394,1775380729682333468271981675450263152977070562422009718100751760161484475788057278368557680705540028142673925)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131107456748424893 66781980589624966 128856387034096158 196305017286626826) (.w4 221476551597141 361069755229736558 368665916071022298 128856387170275450)) (.seq (.w4 196265081695342222 220889221112202118 40886162638967610 131107456595722242) (.w4 66781980589624966 128856387034096158 339782223634828990 243412922967461470))) (.seq (.seq (.w4 492600584635646 131766477451756454 45251120662255282 153757031148881294) (.w4 46805542390797118 249179672400171566 136305260552716866 107314656461919034)) (.seq (.w4 148411746720221062 234261898295709822 12459127090908146 62981668910728330) (.w4 131107456595722242 66781980589624966 128856387034096158 252945733030710974)))) (.seq (.seq (.seq (.w4 361344998301828670 163329924982969494 68049953732896594 148418932261586826) (.w4 103095920653176958 147854109640820598 131100902787846102 60167009337934986)) (.seq (.w4 148698611821776602 23301659273308542 133359080400683914 129700086242283174) (.w4 20196824193766578 309833591372711550 249042590121525254 61152313500700378))) (.seq (.seq (.w4 32299255886188170 107314390075641234 368665915996309382 148693689923604022) (.w4 67205296927482022 343614630253889394 66924217035329166 367540462989281130)) (.seq (.w4 14250657812778574 314762392864236930 48771116854349238 139687229528933754) (.seq (.w4 4159184182775686 62980479212520894 211125848442542 286057670540328962) (.w4 61298711823457190 368665915990279890 294075519689756794 103094142437107918)))))) (.seq (.seq (.seq (.seq (.w4 147854109640820598 61197028470230662 774380486727733 309839029046411838) (.w4 178564689386737794 46805585197732461 131105944857680138 25269505738900882)) (.seq (.w4 209775284568260730 127441641859129030 31742958676282382 44684713067095482) (.w4 215072653772322 166007656670370574 232009771867899830 353744679978467330))) (.seq (.seq (.w4 134338092438068770 79447297928532946 90566830824687486 128004781124292298) (.w4 294075519689756794 343615347504386002 66924217035329166 367540462989281130)) (.seq (.w4 14250657812778574 78742755776466430 355157411037610 129972434464745130) (.w4 67486050407488270 148412193620035450 271416260004876066 128856387239743178)))) (.seq (.seq (.seq (.w4 131626101058244258 49896131915880838 129409583022679442 72900674127094) (.w4 136453278134374042 67768375626501922 234261898145892226 66781980581760646)) (.seq (.w4 367547201644470814 49938029402459726 251286787664581201 339819223477323038) (.w4 10626962463196466 294075515376963398 348294637228854926 45251120760822149))) (.seq (.seq (.w4 243409757585612662 339820993003852050 67626431281432690 132790169055989450) (.w4 66923959337294338 368666362896123754 61197028468140238 176142443600480353)) (.seq (.w4 200068847421032498 182751646883974862 165023353059214598 139967686464704386) (.seq (.w4 67344947722258642 132789885527591026 343621828586576386 66924217035329166) (.w4 147854161404168042 367539973133765646 221276383651761742 252977321142850374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61158322329559278 60589432270432278 23012157795272326 348263644722561042) (.w4 49900895011274870 148411588086795978 367544925312585854 67205296873215174)) (.seq (.w4 132790332412594034 131485522483678862 173605968984607190 115338441394818486) (.w4 147854109641082750 23014511730954366 202987291918927310 283378912131089894))) (.seq (.seq (.w4 368665915986872082 338686451520704190 67907914851225198 367540303926993438) (.w4 63509736514850382 131106022283085406 254000519869178470 131522182917459621)) (.seq (.w4 133352539228938994 67487145513256422 187121741559302010 338686812341603186) (.w4 67907914851225198 367540303926993438 123502846791100798 154464970674081314)))) (.seq (.seq (.seq (.w4 63685313495896214 492600595252702 56929682028691458 218543297856130) (.w4 115343019923938354 132790349368985470 348678813193932298 68049953927008538)) (.seq (.w4 129412473778276234 367540462824138170 131492647834422862 53136805081847110) (.w4 44553248619040370 64950353023665554 133772458339277702 338695136046161782))) (.seq (.seq (.w4 67487145513125410 67907914851223418 368665916071027230 128856387029241978) (.w4 131626423180791486 131951770078353226 314766829534120670 133357413953380590)) (.seq (.w4 67907914831563278 103095920722644682 131107456628098934 66781980589624966) (.seq (.w4 373739616772366878 131664612822261619 262127521326376338 67768375626504974) (.w4 142501236126844802 66923959337294338 368666362896123754 123543735809550542)))))) (.seq (.seq (.seq (.seq (.w4 252985090741572129 43423710762962722 133779626424862234 60167065462053498) (.w4 57070703003632894 494516139000454 51580300220235778 243407055969256878)) (.seq (.w4 128011996450063906 294075519689756794 67205296873215174 132790332412594034) (.w4 61116941514771978 62980041407661498 56930098654807862 243686967529768186))) (.seq (.seq (.w4 136174148180450178 55243628280090502 32021800960984458 32303164176794558) (.w4 132234121100726378 128856387034615350 61724822950613338 90152876491771538)) (.seq (.w4 204707068565589318 120544547215845286 142641793165231998 95492750339148822) (.seq (.w4 131941878639404967 210756787623102390 307302361028561106 126463884078157930) (.w4 210800978571234818 131945409051826029 67486050190033366 133212544877660026))))) (.seq (.seq (.seq (.w4 309804644693911790 351077419390410882 196409681230892750 211040242641997466) (.w4 79448358791091966 147854109641082750 142641793445859018 148693234620239434)) (.seq (.w4 133743554294910662 72101982311602 54959314318730598 112101423246152898) (.w4 344596223543021546 145738108163528290 131662173303408782 308993856722114234))) (.seq (.seq (.w4 70722823563316830 133210087933021586 142641793220290798 187114526014639126) (.w4 307302352438365042 133072064924815466 126323248661899646 125891936059991710)) (.seq (.w4 142500557515727390 132192126208255418 184719909947507750 262127598722549898) (.seq (.w4 145456212165067198 44826434346228494 260864620511035894 133350095265007434) (.w4 125469590620801210 264341714 0 0))))))))
def a11 : List (Nat × Nat) := [(233,95210472081275098806009940),(317,18270866970825803183255206564540762006468551737349),(2474,279054472654554780991826504567303828889604),(1804,4746400797687981291508918859194415),(877,26516549813919989272815219172525619905234156726640886713745452),(229,272254807734550494952476044865233626816556),(354,945824880326213129721224847407),(2537,64306536288007451526692205082761732220),(1497,2821342389033070921309142878956754877949509665),(1805,10747661100725153737102199260866757544869644203957545811173420),(1454,20006600916786957735684537873364411475220255572001),(1033,215530298060690609324257349604686018237879968912908304),(2016,759781562792669359445207552160695956162008717885047739475969188838008440479935542657941302546186301478966246654470605597514014138396)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67344947690545025 129974392770858506 129131337960726722 67626431281440146) (.w4 48346254389874814 307304384075861722 133078546030863802 373732749119661542)) (.seq (.w4 157143629988793943 196128039070404230 67344947727109570 117308237815547798) (.w4 132473957381375854 78328098406733858 133356009434974026 344599736842391922))) (.seq (.seq (.w4 5844623831538054 129130659228352962 95918514756191582 66922997205501822) (.w4 126463884078155626 133633567470456790 339819670153930294 107322662263001358)) (.seq (.w4 148557797083121542 142501219140832966 503654828976510 172480945277963982) (.w4 66781980603519058 368665916071027230 373730520014983222 162483408476738343)))) (.seq (.seq (.seq (.w4 132091880530972366 344598135005317010 132508260175909670 210342911772528346) (.w4 132368377390237642 76915157146865338 17103631489502878 132786307757703642)) (.seq (.w4 115336796333608534 76070667660757254 110692072615775314 368665915996571534) (.w4 108864800309710346 339819670168866518 107322662263001354 133076673364035462))) (.seq (.seq (.w4 373732749119661542 81418778200280663 15976619186523834 211037983478843582) (.w4 67486050238400390 368665916219524986 133070617514675722 373732749119661542)) (.seq (.w4 314196926059943771 153478171879870106 339820993200721974 67486106072450934) (.seq (.w4 67626431281432442 368665916071027230 373732749099732694 251717933891489367) (.w4 133355030250065386 148412219226788450 133776117602002606 133076725077317070)))))) (.seq (.seq (.seq (.seq (.w4 342636129307528486 217654904594703938 131663946977580798 16537138071015102) (.w4 67063464170684894 85781657454708946 307302361028562094 126463884078157930)) (.seq (.w4 128708786183015938 129412520861174806 363000653628247638 133352814266746674) (.w4 312374013295267390 133072064866493094 115337028459898322 67344947694733574))) (.seq (.seq (.w4 107314407256034378 147854109641344902 131945443472642002 350933575733324158) (.w4 17109137651081410 132792011714265542 79449797739087798 66922932780992382)) (.seq (.w4 67063464144209770 368665916071027230 108864796014743050 373732341094354646) (.w4 309845007564704943 123787556738895570 206395351466053302 43422053094197974)))) (.seq (.seq (.seq (.w4 277046446860212774 348399722029061818 347135764856382874 344600114937007218) (.w4 95919030092367922 15837019864239770 132645570268299678 77056139389767334)) (.seq (.w4 108864388009626798 102250134077378122 104781218382678050 73959605335427462) (.w4 110692072615774102 147854109641607054 126456711702056650 95916649662359934))) (.seq (.seq (.w4 145737696029639110 67344947727108238 307302343848168302 367547201630834794) (.w4 133317072632352766 297030551655752730 15977757319307958 368665916071027230)) (.seq (.w4 152071492708929238 77522577117620430 74210608480737 125469616512900838) (.seq (.w4 132226866901487254 328420470623641242 81279951916176790 126454679901767742) (.w4 152071492859006466 328696452181069822 66781980577437486 67487304429669394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114212983949690746 77480013973360342 194475429940897998 99577444843982281) (.w4 35968815722727502 217512195657500922 114211811462155962 79455866432595070)) (.seq (.w4 115338175012997910 117306751748868358 67907914856991818 102955844433415690) (.w4 151935496802862958 131660442314543330 16822143570870746 297030496049106634))) (.seq (.seq (.w4 133775039416051918 307868655717951870 124203150891616482 184158244132685814) (.w4 144609914762892642 114255061564067358 39628175064895153 211185893728128562)) (.seq (.w4 114213125472065150 124625702444148974 83530020844407734 68049141924956014) (.w4 70302393494996874 71586502086298 192462563366084990 307302361028561106)))) (.seq (.seq (.seq (.w4 373732482815037546 80152183679914223 112809311213261962 375843532233320218) (.w4 72101905501870 192181088389374334 189225966351881298 338413794228768366)) (.seq (.w4 73257945148368414 67486844856633554 68049953682425722 67626431281432458) (.w4 66923817675984394 151935093299939178 16681410327941346 133208546099398606))) (.seq (.seq (.w4 297028833676306670 129130702300326094 75895739296714454 187256848295987190) (.w4 192183558098587722 338970653917123666 109714057266402182 99856999961267618)) (.seq (.w4 105486426235805946 67487355950270726 66923817552381818 68050142693230442) (.seq (.w4 67626431281432458 126456711496409630 131664561210068674 16822143570870746) (.w4 129137862216453834 99899837718007462 199074025554648913 51166931320899162)))))) (.seq (.seq (.seq (.seq (.w4 70383783052058 23856213460845690 133499852328603310 122234260404899534) (.w4 135893295797964026 67768375874883138 110694675445122946 132505429829027726)) (.seq (.w4 67344947690545514 109708890252583454 373732426981902286 493811754246199) (.w4 132224204138021542 313784750934789742 349386542302177050 35536986783031350))) (.seq (.seq (.w4 342769501096709814 122232989092482706 116885862133598078 67768375618897806) (.w4 133641495984277378 66781980577437486 132935532223472158 131663839655694558)) (.seq (.w4 131952611762702286 195141698713921918 195171858894362406 127862832395391497) (.w4 74100682197768050 195136571496015630 56794558370746030 6544840841692270)))) (.seq (.seq (.seq (.w4 67486106270892034 66781980552398714 307302369618758634 126182409101447274) (.w4 131950369793707802 132367518488530498 192927317573305342 64816547875327661)) (.seq (.w4 132091425010946570 133352011097513442 300971201247778154 96055747550187186) (.w4 70301422832126618 16677914331123358 67485861316461022 67907914851223418))) (.seq (.seq (.w4 368665916071027230 135745158074666710 367540591675903766 373730764829953622) (.w4 71500748980699 16965500939865782 66781980552400542 131945254498935326)) (.seq (.w4 266170302407315134 44411884066374546 119530519448456978 324861790505078882) (.seq (.w4 87050017142017186 67205296815933310 324939081667512178 355801593877033) (.w4 132512795682611294 173885068926589634 47942490 0))))))))
def a12 : List (Nat × Nat) := [(2219,1434579720233782666926534498646366209637958384451158638622),(917,507615868744373738839512285217),(550,495228005317231664098126864415),(1381,4442342931205033054508547500769313),(811,4272444680621006848731170180472190393304550104601864280544074532668021284059170769518871249420312),(1386,239480565422967577393107734316339525410742660715872276),(118,495228005317231664099536240673),(122,88867290512589435522821734431095511264900252720925070248955281424),(2143,1272679131897854949851841273915),(1043,1257823553475106559434400555132),(2308,7849874411000951314774279207510161),(365,1382034617441596109225884040348170715216807122432319878156676887785214564613746947678140842940474969953458480752399581214)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67344947690538421 307302352438364222 133775009355075690 84479248617639634) (.w4 339960815749900570 127298628118973222 54822824779386538 146869484153930790)) (.seq (.w4 301670808490018478 43699516385067250 133494230145764846 123782402850755966) (.w4 227648473144299158 297030435710898186 343339430412231350 16681444852828838))) (.seq (.seq (.w4 151930759463898790 132937774253154470 120544083402886742 83529754543589306) (.w4 110974651421100394 84093383101187950 67768375618897806 133212544877660034)) (.seq (.w4 373732259480152302 245940738786233943 132224543369659442 131382223106019026) (.w4 312657395046616794 102955844440362338 133353411055390482 309418388396250486)))) (.seq (.seq (.seq (.w4 16259193617451042 67344947716495426 144614402985492830 367540587393000926) (.w4 344175565797263474 67768375679460034 131945907482462082 131660420843766202)) (.seq (.w4 133211973483561418 218541540447168750 87893553028598161 72101933551278) (.w4 350227243498807678 132653550472597210 307869923802679986 341087806506342434))) (.seq (.seq (.w4 87050588402426562 84092970797828270 67768375618897806 208788120696194946) (.w4 133353411070331758 131666940692860586 66781980584903114 67485861485024630)) (.seq (.w4 132790332412594042 367538096293872082 15555519010246298 368665916053589666) (.seq (.w4 98026303320598910 67486282226796994 373732912476915578 95774693562157471) (.w4 280710376175898290 339954046696621078 308008921864020526 129414621077638842)))))) (.seq (.seq (.seq (.seq (.w4 133352801245931110 152069001684130186 367545393452228774 73255900713258690) (.w4 67344947694733574 67907914826451442 126456711496409630 15555519010377406)) (.seq (.w4 16259193566989982 368665916053589666 244954269751159166 249148015343764094) (.w4 163326527687295554 336121292066328706 292810608857647850 20340727031726198))) (.seq (.seq (.w4 212465821621006 1060468379681410 23574081430945794 148693685610942026) (.w4 222721144927749658 67063464189961682 132646205923987098 85783379945002830)) (.seq (.w4 67344947702992598 154324696976532922 15555519010377406 129130667817897630) (.w4 154180712712834762 67907914851231130 193307293343097374 88181516664809854)))) (.seq (.seq (.seq (.w4 87893553002878799 132086838081292234 338689475302201166 67486282165847918) (.w4 67907914851223418 16399969832739358 16118460373077670 129130667818028698)) (.seq (.w4 193307293548744394 307868655768545662 132225011442329358 67344947690539434) (.w4 107314407256033622 147854109641344902 351819941937876646 118440026200675741))) (.seq (.seq (.w4 67344947727108130 307909845571019294 94227818053703369 181061684349699622) (.w4 310259875564948778 190773726473948638 341369170002252042 342066539510834578)) (.seq (.w4 306177260246339254 67207457207683662 78182563242116978 67344947728681222) (.seq (.w4 66924216984340534 67907914831562602 307302369618758634 142641471104421994) (.w4 154181790733897782 16259193732009938 16399969710050974 133211973483561402))))))) (.seq (.seq (.seq (.seq (.seq (.w4 306220995692538094 252558179548734053 33566661973444422 160092932545253002) (.w4 100419030559565458 67344947727108894 307302343848168674 16118460483047530)) (.seq (.w4 129976969766571986 97324021323862302 48347864974036662 131944395492361766) (.w4 131801158332121530 373739651118468694 133357706184657695 101264632339045406))) (.seq (.seq (.w4 211180434793106082 308993693637610270 125329183724736198 73959605335427930) (.w4 107314372895246450 147854109641344902 16118460476362454 128708781770477210)) (.seq (.w4 154181885031552374 98309218073251514 16399969709526694 368665916053589666) (.w4 40745355158333822 51862346482778682 126878919556269682 20101527253616458)))) (.seq (.seq (.seq (.w4 72101916382673 132367518646608458 20058869622311742 130253264941026814) (.w4 133352590925172190 130544622643647082 106055449380326438 129417902618518062)) (.seq (.w4 18087217850291518 97746233794039478 351782695936133866 67486844812594010) (.w4 66781980589623162 126456711496409630 131941895820476766 131519674764427706))) (.seq (.seq (.w4 133211973483561422 128708786183022830 154181885031552374 180471381136182806) (.w4 12597257215348622 125189842035475194 80716860163037446 199499042736907914)) (.seq (.w4 195557976393059366 28784125751272342 232713476727443690 81279097240620254) (.seq (.w4 103093790138238846 67768375618111350 12318389383661442 146019071930732198) (.w4 88601209057779906 347414473705458770 66924216928505502 142641956597466986)))))) (.seq (.seq (.seq (.seq (.w4 132223422393159634 16399970022656450 129130667818028698 12361120232181450) (.w4 59883846430295741 29486275532755446 18085143187620410 87894596718232010)) (.seq (.w4 351776055950247754 16259193567252158 368665916053589666 109433723382894206) (.w4 74102975750152286 67486106101028346 67907914833397626 107314381485443954))) (.seq (.seq (.w4 197993867092494214 106056153722594953 67344947712429410 318106790707274270) (.w4 175017570429503466 67486106082812494 66922997211662202 67063464144209770)) (.seq (.w4 307302369618758634 64810465182067070 58059151217721374 123782694803669830) (.w4 133352655049785694 197951321100323286 68049141980930694 130536702779787146)))) (.seq (.seq (.seq (.w4 199504286885548482 342634419912248330 109423897683627734 146025879756547558) (.w4 131665819626705182 15555519112872394 129130667818028698 67486106353340106)) (.seq (.w4 373732912476915578 199506301232649767 340517589399053798 131945254498936590) (.w4 131519674764427706 133211973483561422 146021043438954734 70305411807285534))) (.seq (.seq (.w4 154181949402195318 131945413397517686 15551984252161726 126456574042505682) (.w4 307302361028560930 373739651118469226 334605356434361943 37369855521265626)) (.seq (.w4 132649152338530010 319546673109470894 82263207492522626 133211333478911654) (.seq (.w4 342627496429562094 108442167066954622 69457972872947174 67486823368304266) (.w4 147848809874917242 155298174 0 0))))))))
def a13 : List (Nat × Nat) := [(1740,1272635608760275144160424878118),(1491,1337045066306878028634874126481),(1406,526792332592460862611915371832154076094494),(1136,626471411991274302030583251068),(2419,21011450196048678328361577766551130523762793103384),(917,7379472316794281492513),(1184,281787865334836859403526826108197594824734)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 315614016097027473 132789890077757146 87611786190456806 368665916051884490) (.w4 264801550841613994 142507124523470414 126314015488020586 60735555825731559)) (.seq (.w4 774058333766898 14707525068587014 129835055338160566 90286936619549082) (.w4 132794309562401802 131383751936121346 119700882507631838 277755734835799618))) (.seq (.seq (.w4 132226265581817342 125328883154227454 120543894402041862 73959936088804354) (.w4 110974793149646962 68049141924956014 67063464117340042 68191142414847690)) (.seq (.w4 342629343281483998 264800743563791982 341362087398673998 71146655161454546) (.w4 347133045977846402 67344947712428998 129131157553619486 227089580879358334)))) (.seq (.seq (.seq (.w4 240205192208390826 316065069474718281 207943545436054057 127165952317397674) (.w4 67344947694734430 129137896356913694 129975148886691402 341362727348280678)) (.seq (.w4 50176769469517778 26112869951449470 295485196567122974 9647319302210482) (.w4 297874289399238170 227089569048628386 12456025818334610 36671760065691834))) (.seq (.seq (.w4 357547671594403174 153195292319092414 131805745351165926 103516372024362934) (.w4 341369371663737026 128707669677907302 67486823373279186 133212544877660026)) (.seq (.w4 132086073578432750 373732332486987422 2181721255350915 278141492731381054) (.seq (.w4 313080952020209678 66781980552400946 107314381485443134 278214235455031174) (.w4 324611332822080653 92541570943879610 132364619457171126 328696452383179770)))))) (.seq (.seq (.seq (.seq (.w4 343333460223527954 228771310873945498 211559627165346 120549254658204262) (.w4 68049953674299262 133641495984277386 131663951246724694 208788704828788302)) (.seq (.w4 307302343848168302 6548148068094058 136023330383659766 373733487840136982) (.w4 131809688252613119 129418598374508846 133212544877658622 132084213853399278))) (.seq (.seq (.w4 132931198605266590 17990619540689538 84802473632015009 68049141924956014) (.w4 311991232730302346 346429238349467313 209632511447994038 342769629731031482)) (.seq (.w4 35821773275995934 325183967938285110 146446876552930466 17947996483031002) (.w4 87046516689536590 110692089796169058 67768375618897806 133641495984277378)))) (.seq (.seq (.seq (.w4 131663951246724694 132931198605266510 66923817636796206 373732912476915562) (.w4 325597272686494207 343338622758358734 67907914851231130 368665916071027230)) (.seq (.w4 132931198605266602 106190503675144574 87617425465876278 132233330929502162) (.w4 41735268934164258 309420823528808418 46655948554964642 278175129941510446))) (.seq (.seq (.w4 51159973548461678 17944031926486302 110692072615775810 67768375618897806) (.w4 133212544877660034 125471411625732334 128849188654221202 135886196234588382)) (.seq (.w4 373732255215980226 76071148936659455 269135173914134890 27909422330612682) (.seq (.w4 39482416766060338 35543575267056530 189369573017557703 87618992876886274) (.w4 309412405682179618 241157734482775714 125750975340940978 133493409768999510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144617048709990510 129980624968558134 107314656374755378 129130723700443014) (.w4 136027419032618898 43701135547109142 17948056547823310 66781980784004798)) (.seq (.w4 67485861319872158 133212544877660026 373733487840143598 98879293411337695) (.w4 77905267350900286 70300430638188806 129419371333617510 307304946855775270))) (.seq (.seq (.w4 231630126887932010 276201403383096429 280983123755470498 775295404019414) (.w4 152077333861178686 129131282120909342 133212102250530662 276103173193148654)) (.seq (.w4 93099053316247217 132225544130596402 102955844379418278 112526139615151982) (.w4 146441713940760446 67907914851231130 129416158574740610 147854109719995934)))) (.seq (.seq (.seq (.w4 132787854050529502 368665916057519322 276103173190520594 35545112903487157) (.w4 231587585352470078 133359179389668390 17948056373763554 166707611855949502)) (.seq (.w4 66781980623048930 67344947690539042 132086073591669278 369476180115394206) (.w4 131947247350645774 243409770471432470 634020972922686 286057670578734666))) (.seq (.seq (.w4 132647116482348570 88463417918951118 310681954885372346 66931011868234010) (.w4 67344947728680810 307302378208955466 132093383612371050 310724595334975614)) (.seq (.w4 79448822779945809 76070869524088702 290451340309890926 318147677442877085) (.seq (.w4 66781980552398902 67768375876194258 149540708079601538 50173483703272838) (.w4 291826365437640722 48488602509709434 127019618396340338 251148919360915838)))))) (.seq (.seq (.seq (.seq (.w4 44554541266045414 75787144038784694 4011308414605602 371626346984705718) (.w4 298014155008450250 118580196727260514 67486011608862394 66922997211662202)) (.seq (.w4 133641495984277354 148411699476106838 295060110871957634 67626431281440310) (.w4 277369810599617054 82687107750895285 351916402551228958 73961593928616266))) (.seq (.seq (.w4 66781980560525426 68189385493252650 67205296927477406 142501219109111666) (.w4 373732431235983566 293512187626039059 125330807218835582 127862866590895794)) (.seq (.w4 75648803219507218 131803181239437238 131952749393813694 67344947688835106) (.seq (.w4 133210070752626802 125471411625732334 142501244715337618 67626431281440310) (.w4 87612992911647262 320362709394592090 294917548102455278 277327990446958354))))) (.seq (.seq (.seq (.w4 129980534619579958 67485861486202934 67626431281432442 133071313304882774) (.w4 103095297783310542 147854109640820598 88182332854348158 147849819195379390)) (.seq (.w4 166750144737250986 310715704711123789 311244977811822333 15129295231454694) (.w4 372049860570710422 67344947688836662 131663861113365022 48488413433368706))) (.seq (.seq (.w4 131941509493100234 129975131542982298 373739616772367802 133782405271431503) (.w4 132654538426230434 338407257499180266 67487355957749178 67626431281432442)) (.seq (.w4 129130723775160862 43567227118620798 367540299837673162 166707568726704234) (.seq (.w4 307976758152335046 320539093835784478 203862132465535402 307302361028560858) (.w4 97607230420265342 5784370612951 0 0))))))))
def a14 : List (Nat × Nat) := [(1706,1739008718732308274738753629985195274870246575716492006089177356820496),(2245,1272640747691290329346134777887),(2242,3163226459336027327094685711913413021371766396007594827792),(1976,526796154406929718514750998001552227672088),(2216,64306292923848892835335455709647142952),(2307,10953006325961342649220044555616280),(1912,120901474224444487744299153),(1713,11249743402588578699649996984493313671477975930418802226102294),(2063,526799145210487525733801113420543122538520),(2117,35352892218474433325694028108235636857569184546840),(1184,495228004874509806329097682968),(2207,1109270746879063323157007163545),(2643,19915257057646965565823544250733427243322502873112),(1850,19915257057646965626705445660576415817670366396440),(1114,2542583075214634340136903582646529120500006991),(693,1084509830473166887908183031862),(1346,596215584663314392633273395155310555349036)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 338411238730568969 67486746249466218 67907914833397626 133632308988283882) (.w4 103095920503231106 147854109640820598 93249802475343826 260481311982292638)) (.seq (.w4 123085647453821501 103092265424981394 373737778451122038 82404782608779999) (.w4 360505353639764558 360784621010226626 97887005562577026 133632300398087374))) (.seq (.seq (.w4 67063464144213190 43567227117838878 309833699068153810 129137896356912674) (.w4 309035745465798786 311249255611436705 123930360256335526 246224305488986114)) (.seq (.w4 48345017592391694 307302361028561754 43567227104596074 271421701667360446) (.w4 129130659556298442 360545666203848834 139400935393926053 372050556585971294)))) (.seq (.seq (.seq (.w4 97464737341441378 271421701937629930 166707568947171018 372078795869458006) (.w4 133774738957605438 186134758074034182 122232667100221102 131523261002221438)) (.seq (.w4 103095920721597058 147854109640820598 132086150887049818 372043593347869054) (.w4 123085647582792414 271421701936451290 87472418617491566 122234561180797390))) (.seq (.seq (.w4 368665915996047230 131523213815123670 103095920721597058 147854109640820598) (.w4 373732461493031042 84375936252681451 133351478538343122 122797210326995246)) (.seq (.w4 98453086707715734 67487355928382022 110974097363765114 68049369558222702) (.seq (.w4 187114508833326986 307302352438365042 351073583900598438 3874359343517802) (.w4 129137896356912674 166707568726966946 260438783238672058 79277671819646)))))) (.seq (.seq (.seq (.seq (.w4 23723241348072986 242741520926581350 242705868476981357 132648087227925506) (.w4 67487355968622938 67626431281432442 131523123843894986 187121707199435394)) (.seq (.w4 307302352438365042 98492463004848234 356701842294777721 142641793226451182) (.w4 67205296927483622 67907914851223410 133773046476639210 67344947728689358))) (.seq (.seq (.w4 36145755558584862 198937595898953761 169527760220520598 289428678492494178) (.w4 48484178588667598 133773987337670310 110692089796169106 67768375618897806)) (.seq (.w4 132086073578424194 67205296927484110 148693668596746098 133212093660471462) (.w4 260439809712793838 3457003162151294 278730598174368358 133210040899408002)))) (.seq (.seq (.seq (.w4 99019806632683758 132646970544819894 147854109641607054 296289486419988114) (.w4 229757993485534834 131947470621969974 338412660345868562 129412319050278330)) (.seq (.w4 246230473153384054 18226284304598830 67487145473147078 67626431281432442) (.w4 103095920502312534 147854109640820598 65799124501074050 112108660265911646))) (.seq (.seq (.w4 260437726800711374 134337813262575822 133072382751211618 33150508603255166) (.w4 208647374616724478 94648385504220862 147854109641082750 373732422684708566)) (.seq (.w4 132648971896785175 92537452160682526 64247653478239926 36669024437207046) (.seq (.w4 153758203674564258 138425690311167114 129554671415922270 49613785144828558) (.w4 168960588444668258 45530027081144302 70400962004078 87050236097266390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 91551791379843034 67768375618897806 187114508830574466 307302352438365042) (.w4 43567227118620778 65798781205417938 87761074780439902 260437726800711374)) (.seq (.w4 132087220332728006 129418489691351422 252553442302042050 35969739299161918) (.w4 65798781001470074 370671524053583198 156440054250936077 150389317227580146))) (.seq (.seq (.w4 369233624833396202 127158998664946278 110692089796168106 147854109641607054) (.w4 132086073797316298 133359986656612482 133075243168636962 25590443949493914)) (.seq (.w4 1055713856132133 55389657310232578 132231153176347662 43566200574640854) (.w4 368665916057260162 260474994084875862 103516243159749733 133353926330230246)))) (.seq (.seq (.seq (.w4 1055713831492966 279715760377503746 23715381334974542 307302361028561826) (.w4 131523123625005162 131245655848325762 134345183426053966 313496780772714878)) (.seq (.w4 341362598572523682 133353119117682314 128987246000934594 67486844841955802) (.w4 133212544877660026 131523123625011438 5746458061246030 129415823738215489))) (.seq (.seq (.w4 142500635025284558 81811858952621646 313496893635369262 2045102585086110) (.w4 193589047481533662 145878373332618946 102951527936624570 147854109640558446)) (.seq (.w4 368665915994607190 131519356836974314 294465220535848658 135749538850873810) (.seq (.w4 267897865801502390 236238210289837598 352199024382381778 168955528739491534) (.w4 42574621433464494 1055713735935114 68330105801215182 110692072615774570)))))) (.seq (.seq (.seq (.seq (.w4 147854109641607054 131663951303478998 151930050877394586 133210040868081890) (.w4 373728501382457582 264803277443865147 131945452198234070 129697062365368082)) (.seq (.w4 236227876393263098 307302361028561846 128850258100555882 133210040747760874) (.w4 3311366223243502 275925201436256638 50177713407889042 131951040024084482))) (.seq (.seq (.w4 192743763650088658 112806923210526302 103515654966152814 132930906725096806) (.w4 115337569411073978 352197572569139070 131523115167583950 110694675646975690)) (.seq (.w4 147854109641607054 324337115357882750 3311946178566798 131948157882532870) (.w4 269727221393329838 42574621584073438 67344947695911082 65798716576309790)))) (.seq (.seq (.seq (.w4 135885977306599118 2051944372045022 132090080783575234 373733487838826198) (.w4 29345538202305723 221595249315349510 131944855106291670 307024906299575982)) (.seq (.w4 6967061897879318 367117880910479362 67487145473150698 352199595556276090) (.w4 131523115167583950 133641495984280194 68049953854132450 373732912476915594))) (.seq (.seq (.w4 64957216520176827 219260350825622 192747598954699282 129976896739803138) (.w4 103515654966159170 142501060228226406 136026942298328770 108158883702055526)) (.seq (.w4 307302361028561826 65798716563066986 260438654501064398 368665916088585882) (.seq (.w4 300408194392238462 14988875487320594 190910413811946854 103515654967731686) (.w4 69599036965199206 67344947712429058 275919915539833374 5827319369294))))))))
def a15 : List (Nat × Nat) := [(695,631425893670355997646680154250),(1724,37220676034447103642989580661844869137),(256,344405802496034352880415638640626588254252),(2056,4056907810491412348353107554828305),(2633,34064266678983792191228723175346143237),(1850,510091748822795852012425904152),(40,3033183134034225026495040642968255004835667976),(1907,2305115761701494176605764707915590955095628313992678653956),(1960,67704531880374045451493393),(2608,23112303039677425680334849960780055475782714179588),(302,33234188783548974245426643544918130694),(1356,852700471999986240862038815298972937942197304728690583366470725648394)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 373739651172208329 221450461575943475 36240798806252862 50176958434711710) (.w4 70586612941788442 349807053962149890 43847559775067918 190914459677036310)) (.seq (.w4 134479195010306190 352196863974772846 87048144701951694 110692089796168910) (.w4 147854109641607054 129130723980807882 128850258100555434 42619680127783138))) (.seq (.seq (.w4 318418947728286309 131800660036223042 128144410228760958 128989981980823226) (.w4 168818674062136570 129974513090368598 352198259884369362 67487145513520578)) (.seq (.w4 66781980577433466 103092282605374538 147854109640820598 129130723980807882) (.w4 373732405526204638 24005223028004151 67344947710070306 168861207077659166)))) (.seq (.seq (.seq (.w4 247492072381292285 325177993534054134 65655380615302870 247533308435828430) (.w4 297872378177326777 168818652526873762 148978772774421162 307302361028562014)) (.seq (.w4 65655380615302870 264800743632342730 142507124523470414 297917483899489986) (.w4 212637654391725 188385917874667522 288058459489111926 331798255976522341))) (.seq (.seq (.w4 128846315466333250 48629151199071838 239473738050348247 132224032120832102) (.w4 131951520842060446 307302361028562014 368665915994473698 132934638853622654)) (.seq (.w4 3635395748499022 372330523881578485 168817956742040566 297871003743361554) (.seq (.w4 341367782525307914 142507163304266622 43982468943777474 132788665857019598) (.w4 67344947715572922 368665916071027230 131663951303478998 260438654399352474)))))) (.seq (.seq (.seq (.seq (.w4 195563215153637758 120545414923097478 109285947619215534 67626431281440270) (.w4 68049953753207006 108441393846749066 67486926481466854 247533463216785274)) (.seq (.w4 278740390360712429 127299736276868851 133354008043785154 129415673366388466) (.w4 264808002058521754 89019981234245586 147854109641082750 131523261282848458))) (.seq (.seq (.w4 171675956831653454 75367220819332773 159535450124787378 308436550282578534) (.w4 91272146078077174 224834140035026974 122937647381288270 122232989087632738)) (.seq (.w4 117307284324681598 342770085010279674 151928182474476522 133209370737316066) (.w4 66923817675991278 348681209868519274 67907914851230402 146441821389922846)))) (.seq (.seq (.seq (.w4 93707388278089694 132232325837684897 1477935046267626 66639946158374934) (.w4 133634194503044814 135745458727226966 260436021588985054 131530433658949290)) (.seq (.w4 147713800600261250 109708907466263306 311667194787204586 24429166486948818) (.w4 105485404081031014 67344947714263522 135885972892361246 131530433658946782))) (.seq (.seq (.w4 373731864339746494 133359518668990667 343339430226241738 67487304429537894) (.w4 67907914851223418 133632308988283882 133775623535398486 42578328059975470)) (.seq (.w4 102953503713991914 147854109640558446 221883608014760318 327007623757375130) (.seq (.w4 131810375496827162 128144388782231226 93664717772759734 171633518255080670) (.w4 152068155520132622 166707568846377182 67344947722259810 107314407256034378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147854109641344902 129130723980807882 196650544415051434 260474371307538894) (.w4 282671548461420249 129136362931692134 368665915974029082 128715649684672058)) (.seq (.w4 42612296960905322 70300894523364801 349384850268294822 67486106122264870) (.w4 67907914851223418 133210096523217898 102955844436175086 313079920969713518))) (.seq (.seq (.w4 132648993677054014 297029396316883602 133634757176404174 82551677771819390) (.w4 270712585500690382 350227243677322962 42577103961657050 131810100453639486)) (.seq (.w4 95211837981789882 67486106286624314 67063464117340026 374013816061234890) (.w4 294074265764302330 66781980577437486 128715649549668574 110699589070949954)))) (.seq (.seq (.seq (.w4 147854109641607054 145174367065713022 100989890934050862 84796422034887802) (.w4 68049953673774958 131489628472412042 125328878839735442 270714187665316366)) (.seq (.w4 133780906326559782 350229249213926826 146304567106536666 115338050638260190) (.w4 74241080312137990 368665915995785078 125893714280910550 66923817675985538))) (.seq (.seq (.w4 151930630828918634 146343208922982606 70583864363912877 128715649524762574) (.w4 329442526658626778 132229005748539061 127297790628397898 161367021844110854)) (.seq (.w4 778078428661054 131525090845333394 69597112563206006 132086073516689278) (.seq (.w4 343333069518999034 338407699668996322 128715649549537342 131380509174598634) (.w4 66781980584907054 133490888674714142 133209366470921662 133780906326567150)))))) (.seq (.seq (.seq (.seq (.w4 133634027036282282 126602756550666622 308436580302919846 102251091813272270) (.w4 84796885859895166 89581449362475534 97357229954894166 276909682146353245)) (.seq (.w4 127863072715775494 88181951463492302 325175300555216786 154744950937289990) (.w4 123078715422215890 120545668218031550 110973564772878598 133210079342823486))) (.seq (.seq (.w4 132086073578432750 102955844471164410 129975522291943278 144471445017273886) (.w4 367540587393394066 67626431281434186 212349090979455518 125469616281821505)) (.seq (.w4 67486106072188782 67063464117340026 191060862225391939 120542958128146202) (.seq (.w4 68049953674299262 67626431281432458 66781980577437486 95916517613445662) (.w4 147848659607167226 316275292098203350 41739125994755982 296893215705861850))))) (.seq (.seq (.seq (.w4 12455660709019662 256775841832707102 299563770800578694 132365048850353818) (.w4 132649105299939022 202032575191124642 129975479477805306 128427423062500754)) (.seq (.w4 67344947687656802 107314407256034378 368665915996309382 125893714280910550) (.w4 66923817675985538 151930630828918634 373732328417464546 109707906680262719))) (.seq (.seq (.w4 209632532891373222 87050219233414310 110692089796169106 67768375618897806) (.w4 151930630828918658 187782695374229730 261565172675839494 273247264882762342)) (.seq (.w4 12456485389403590 248050920851308546 132225020022558070 133350103866089266) (.seq (.w4 166707585903955670 47221355433103130 132786836366364362 112811908536176702) (.w4 88456752128136662 183215898 0 0))))))))
def a16 : List (Nat × Nat) := [(1357,328066599543135431052448564098766198898705),(2046,11693429340264169392749096965555501711045804949510),(2357,11249835369534414606614332692823766050616758687938500119109638),(25,187093769035905586871178253422677501074471249663631366),(1758,347130055881954491546856262212757148909692),(1980,279803768650386852709617115153),(1219,34397831298757884488750144739162521644),(2610,2843664912635391480977852406365146027192057888),(1184,60452637219178753986723864),(1850,149916136770208732867469481),(302,2854767639887022785204488304904226416504438801),(665,348491517311749568332391511271919388786732),(1923,1257823553475111062484271980668),(1310,958243272524771625232156074143),(2340,33234188862782881223585677808715005984),(2128,7849805084242872741602318456332428),(1039,495234352731186965863238828072),(861,2854822089718352691156312622721432392627978269),(1397,416093906028026446011645384284025204004682314403594352)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 115338071942960597 68049953674299262 133634757342726026 367540591693598378) (.w4 309802097778298442 304212703466291262 133490605111313258 133633996962467546)) (.seq (.w4 131802098932977238 257096216548413130 261569875736470993 150526107772194486) (.w4 304768248699094418 124209382727811074 67487428982146046 66781980560525178))) (.seq (.seq (.w4 367540093473595934 131379461183442506 133357345242023130 373739651118468798) (.w4 294640316463618763 209632236387640738 241298506470853798 67344947728681386)) (.seq (.w4 67907914856991818 307302369618758634 132086073578426474 367540591693599362) (.w4 133357345242025546 368665916069580478 132225020022565246 121253191100079922)))) (.seq (.seq (.seq (.w4 132093383612370594 132789748353143426 267762813768536126 248061292102124806) (.w4 257061096371850970 127299732136854518 166707585903955670 146300671720886034)) (.seq (.w4 368665915974028950 133778552911602699 23862849158319522 135745248275661814) (.w4 133209366438027430 48068420385351918 132336999528465710 128144414671438674))) (.seq (.seq (.w4 132790907772276438 299319417200482531 129693592269563589 137156278252413854) (.w4 251014443850860010 492600584640738 280989832279033086 24841384360347026)) (.seq (.w4 304771057565372598 325175064440151834 73257854975413978 67344947690540034) (.seq (.w4 307302352438364222 132086073578426474 128715649534594834 43702999599222254) (.w4 132232776995245770 166708019699057654 142788516985416062 128151510054538862)))))) (.seq (.seq (.seq (.seq (.w4 132514419291530410 113933394426796590 124202214334211598 132225020224802514) (.w4 133350104106337270 81279702831008170 66923817544255358 67907914851223402)) (.seq (.w4 307302369618758634 133641495984279658 166707396928147030 367540591693598482) (.w4 121249810960289354 8207866460573334 178393363150873042 125889715583255954))) (.seq (.seq (.w4 172298122711469850 8233145497224922 45248041239912286 123641966010893310) (.w4 133212042382609830 166707495713843438 125471935610953894 282530510181278731)) (.seq (.w4 296754277806180058 135745389918623958 133209413834182422 160661005404973294) (.w4 270437110738260726 112242216565933274 349386542302177050 45253929478989326)))) (.seq (.seq (.seq (.w4 67487059604999814 67907914851223418 133210096523217898 102955844436175086) (.w4 151935496802862958 367545015487762658 373732478536715850 210899041199888599)) (.seq (.w4 328551681720779898 43702956642344118 349384884522520178 115338050468914086) (.w4 67344947728682110 107314407256034378 368665915996309382 102955844589784662))) (.seq (.seq (.w4 132795198386538350 128715649684672058 349427404624302186 346293646157883061) (.w4 223706311842664154 68050142693231878 132086073578030986 107605060631734662)) (.seq (.w4 102955844442459922 151935496802862958 29909128018989282 324620081509502642) (.seq (.w4 133634757176404174 146300671602265462 321096652498381182 66641230232882894) (.w4 67344947722258254 368665916071027230 310824928921364862 113930460849313882))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116606354514585082 293229905007412050 95493295812316850 122797528348173474) (.w4 115337260416050086 67487355947125126 67907914831562618 307302352438365042)) (.seq (.w4 121249394553459330 132086597563647842 133634757176404174 113792595784870270) (.w4 77906650227707043 338695243582213158 132225544018791586 248053850108135374))) (.seq (.seq (.w4 378236069477164058 81278556261519066 117307284324681598 67907914856991818) (.w4 133210079342823486 125901097329692374 294074265764303490 66781980577437486)) (.seq (.w4 152071492722827806 132787849748221626 132086060911366206 303369991214049662) (.w4 131942501393174198 67486282406502170 67907914851223418 66503104097755678)))) (.seq (.seq (.seq (.w4 87613014591080402 368665916194098862 287319608196442494 280142040381066402) (.w4 280001268270303674 282530759417462786 67487145473155526 133212544877660026)) (.seq (.w4 125476445329631470 132086060911363938 113087289102150014 133359518454713766) (.w4 307302378208955466 373733041181233258 325459988370329899 50181167378403198))) (.seq (.seq (.w4 319126277126564302 154601464852975270 45248041217363674 121249394523836114) (.w4 67344947690538850 368665916071027230 166707585903955670 128715649534594834)) (.seq (.w4 66545053041888958 83256032254960177 357969626406259466 297596770087014054) (.seq (.w4 263390233085158110 24429166561529438 120544315335051110 89019079244975106) (.w4 66923817544255358 133634757342725994 152071492711550550 43843780044204238)))))) (.seq (.seq (.seq (.seq (.w4 373739651118468762 132513336923431179 131803198402928358 145175381604243702) (.w4 347697555016584210 352199316368466782 131248168561348302 81279419363174638)) (.seq (.w4 67344947728681282 74241097492532298 67768375618111350 132086073578424194) (.w4 102955844471164410 147854109640558446 128715649549668574 373730429835873982))) (.seq (.seq (.w4 36662212605288715 65796113962307078 270391997339869798 129417408729255534) (.w4 58060972218196434 70586612959609862 237498546724343462 6263391636497118)) (.seq (.w4 268184567633616734 378236073773564778 65803196338081486 66502477171986138) (.seq (.w4 151930759527993022 128713407777412910 102951527936625066 67907914856992006) (.w4 132086073578426058 368666938252798342 307302343848168434 133318051884896362))))) (.seq (.seq (.seq (.w4 264806941244725002 67344947713085126 368665916071027230 373732482817789906) (.w4 297632856325261155 170645585491467781 129974517384416978 133352191239857502)) (.seq (.w4 66499792585302050 83529754543590606 67907914851223914 142641475395194582) (.w4 200343828457000642 307302343848167318 65799863312126058 373739651118468826))) (.seq (.seq (.w4 128142292781148671 39908529182278746 291959921746183142 3878563825787494) (.w4 129131183239532890 368665915994607170 132223984976331426 155166390472049315)) (.seq (.w4 234829503816208078 306601255118382566 378232723780869478 102951527936625666) (.seq (.w4 67205296815409006 133212544877660018 132930906530457838 373732414099099710) (.w4 270153982278674943 270181057452770154 0 0))))))))
def a17 : List (Nat × Nat) := [(1826,174244678729109211116479574493291948015641),(1996,58493009280390992461878940244546003016),(2126,10791153071701656660635325603381325),(58,386142618275799766834166677209033561218401361224474640),(808,8722018023957493451096900160831534),(1098,42374274327841546222995423383205249068),(22,345747988253690960501595965749060805206022),(1039,60452637219181504644874280),(472,345760119041415681845847055402684631056401),(2114,337597328965900976197143104986497304428576),(168,33234229459788831742957369055882256428),(2687,42207045773991242927501938858077290536),(1919,64158886845443808307553808781899187258804771811615199091785805965411307380474800121258001)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74442526760445 183179485561032122 129411429920088662 295059303409586490) (.w4 306601255117196910 67487145516014950 66781980577433466 307302352438365042)) (.seq (.w4 132086073578426474 146300675874689666 133212115156012698 373739943175071982) (.w4 133491039060795915 112950740196851714 309837001869168238 23725534758767038))) (.seq (.seq (.w4 306601156055605282 378236026520929638 67344947722258254 68049953690552646) (.w4 133641495984277386 132930910823976534 200343828445335614 307302343848167318)) (.seq (.w4 373733487833583722 131945310457866751 271978299487617134 97604371126357678) (.w4 132364056669920130 29626166864318134 284228439488663090 175011033233163526)))) (.seq (.seq (.seq (.w4 185287180827954898 115337492116343246 84796885859895166 68049369599118598) (.w4 132086073578424202 132930910801176966 66922761106165822 132790907769259882)) (.seq (.w4 48347340937564286 128850881091669706 307302352438365042 373555174980915306) (.w4 284224136111656798 44826434136514138 148415642427129870 65655706957582462))) (.seq (.seq (.w4 127301007710127747 283525942022578790 54678517882883694 43559728049491662) (.w4 110692622387056770 368665915996571534 132930910823976534 200343828445335614)) (.seq (.w4 307302343848167318 378237087460954218 273668810381699454 74910812800590) (.seq (.w4 287710070082444314 131800664404599438 109430563396062198 139268766309751094) (.w4 67486926487621766 264800743575193466 147848792726769246 133210036454363090)))))) (.seq (.seq (.seq (.seq (.w4 224660568772913390 50743769758897446 633333730313546 57493009950507014) (.w4 257624127973557842 166707495816994402 264806588860540426 133077712784133726)) (.seq (.w4 132930635955769450 133209374966747198 60028611741198574 311250720229235106) (.w4 234820510181033654 184014375834813850 120546205139407038 307302361028561922))) (.seq (.seq (.w4 108448691030920790 133634593985471974 43982468849536706 133212063733059278) (.w4 132471007024720110 219482666571465526 133489853530184098 284224135950437090)) (.seq (.w4 125186071176873114 204290452294665626 254525115638025966 13160800076637718) (.w4 774148533584138 136166189429497150 132225466747916162 54820647121788058)))) (.seq (.seq (.seq (.w4 87054488232988874 67344947718589794 342630502910075422 264800743563791982) (.w4 147855149061443166 146300675866431442 191055209964832586 368665916056342214)) (.seq (.w4 29629314256447870 132365555772103074 780200294941482 148134244555621974) (.w4 343055395441278986 166707495701650586 126035018645835374 132646214570544802))) (.seq (.seq (.w4 108442192690481318 342633496478420574 67344947715575510 147848792726774302) (.w4 131945860075425746 373739651118466406 169377573724923415 139268766596276210)) (.seq (.w4 83672480858443918 87471340622384658 111256861039463966 309281993139097842) (.seq (.w4 126032772389342882 129691079530974886 65655380749914298 103516372008767182) (.w4 341364608545005762 88316835081168394 87050150546968254 67486243552693250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133212544877660026 132086073578432750 133775447424045010 57218075434396030) (.w4 50595133506651646 148838915672311190 9646072557703310 131945353269023799)) (.seq (.w4 225677624359457438 169946094325403310 51582035542875530 493051531560090) (.w4 136171558256312342 149119230980329346 368665916031568990 129981526710881878))) (.seq (.seq (.w4 131805006817070686 295059303384162214 146300675865910630 67344947712429782) (.w4 139869284476461598 139830419320544033 264801550898105942 147848792726769246)) (.seq (.w4 139862343795412946 131942333828768009 187537764894576318 365568325494968018) (.w4 115337590915403470 133217410852128638 132086073578432750 142507124527534722)))) (.seq (.seq (.seq (.w4 103516389439900614 146300675879673190 308817502295494342 74421168709606) (.w4 112802443563700842 105486817278888402 307302361028562126 106049526782430922)) (.seq (.w4 129416201620098670 142501218946852326 269275014006509250 220049864399586874) (.w4 132227987886907414 39900609398509942 48634446575894882 67487025250632722))) (.seq (.seq (.w4 368665916219524986 133640701415853654 264800743563791982 147848792726769246) (.w4 157320733018623954 334609934832436333 236794872287659006 108161559549907598)) (.seq (.w4 133782233472633782 131805006817070574 295059303384162214 133634301913931110) (.seq (.w4 307302361028561826 59712680482508906 45251146245539442 230882957180078810) (.w4 204143766365342282 120544779081680558 147854109641082750 129130723980807882)))))) (.seq (.seq (.seq (.seq (.w4 132789842655383210 6831816763091326 8801214778510838 137856525492879366) (.w4 281550162385899354 6968479540388426 124905661419290626 132649057890274814)) (.seq (.w4 109430623812257798 70300894630187626 81279118671416998 142642531954134614) (.w4 129412087264120302 131805006817070090 264806588835897254 104782296661691878))) (.seq (.seq (.w4 88181414578423678 157278195687689854 139826725632417994 146300675865913854) (.w4 213052778421227222 38073538762968749 67344947718587434 358153128915575326)) (.seq (.w4 54826883238927033 368665915978616430 342634419896395714 133071807349722838) (.w4 254529372184552203 133490888724913178 178107331235223970 70748904822706)))) (.seq (.seq (.seq (.w4 167692765391035926 48635731064983214 132790701615159206 120545926101406070) (.w4 129137896356908126 125471553390448298 108442184121263626 285067805033309670)) (.seq (.w4 125194077147827070 132938100574987914 67344947712430142 147848792533312030) (.w4 365569698835966334 115336375370452686 147854109641082750 295384209314746058))) (.seq (.seq (.w4 211855718164713 262694122196116070 262722868314441014 132793527847823621) (.w4 131806471268667230 125471506026011946 106329872169373294 142640865452820366)) (.seq (.w4 264665189870404290 50181588424396958 133500758495921502 67487145516279958) (.seq (.w4 129131157715355514 378241013074039426 132086597563780826 39168284242677462) (.w4 123923410827150354 264660727531766462 7523 0))))))))
def a18 : List (Nat × Nat) := [(416,5152046510253568325022476436504601),(1736,11693395898675441127628753330503778331027826745349),(2687,628933992594282458984470642728),(1059,167628393178105268160814796849661316911983917114064900),(1293,86441664383098256839909398),(2544,2787914415420972593759562380563870867580616735),(993,5152227267331771608193725213540392),(2098,42040993755894718833067936268862160940),(1880,302400813750741540145933436396992438089574671119098608093564996511354758097794515063027048173363987161104)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 66921433811852641 125472558377797482 365569699904037066 354308682139241678) (.w4 378235244925749714 147854109641607054 142641522643766386 24886756488711874)) (.seq (.w4 132789855475928757 291820300979209270 51165505290183270 91553590931423234) (.w4 187115028539706966 67907915078110830 112102801969450966 115338441271086030))) (.seq (.seq (.w4 67205296815933310 128849682738644850 133782525681405830 133634276156444354) (.w4 80630517967230 273390240092589962 297597672158335130 132789868298568702)) (.seq (.w4 70161084828423950 148550899383733790 179092420458775814 133775047913316974) (.w4 67344947717279310 131952646137651742 139971099825121662 45251636095558998)))) (.seq (.seq (.seq (.w4 310228845427498586 199357171422268122 30752045419925174 67486746022578038) (.w4 131945907482462074 138423614544128382 148697392047266690 132791345862188591)) (.seq (.w4 336441261676758054 70161673157942790 175012532138872486 176697297583153774) (.w4 112100654447142742 68050645441776082 115337728319358858 67205296815933310))) (.seq (.seq (.w4 129131157715355506 48347259425460866 132938100751273862 133212110922780734) (.w4 176742506412452078 29636663881438721 178389888527433966 1196541508390746)) (.seq (.w4 492591953160006 50174458686406658 148411523361087374 284255867148112002) (.seq (.w4 162070618962596181 52285770133610382 129416850330026002 58621130432128442) (.w4 48348719621932562 295341886501884030 147848814235946478 129130723980807882)))))) (.seq (.seq (.seq (.seq (.w4 146300675897233066 179514577001687551 127862858002796222 43419175307906622) (.w4 122797528364685746 120545732703758486 117306751748869326 125901097332444886)) (.seq (.w4 66781980581761666 128850880886680062 139402528830458738 67907914851231414) (.w4 52285211993383454 368665916199731218 129981440815205974 373732865069879402))) (.seq (.seq (.w4 231866491840532991 70598533645714 361351539713048598 339814614986199162) (.w4 7566300044398190 125752998334107317 8377782563570506 1196541547582114)) (.seq (.w4 50596666809974794 91553895979753050 148692998358894478 67205296873215174) (.w4 45251614655580018 138321172310200010 7533525207557929 67205979803946842)))) (.seq (.seq (.seq (.w4 67487355952891762 133641495984277370 128856713469169238 110694001309192482) (.w4 147854109641607054 373732865069879254 131948368295137791 283519641034238322)) (.seq (.w4 221313679776616998 89020140146072598 116040114353671570 133641788244954770) (.w4 103094142437101694 338689466631260022 60589281934516158 309696865629175826))) (.seq (.seq (.w4 273384115171426478 3452322768034990 336577588470030950 142642531954136638) (.w4 68049953734592406 66923224855021450 339814615142565738 146300675879669358)) (.seq (.w4 131520512280694914 373733346325761738 93380519795794531 314766455899885106) (.seq (.w4 127306509417254306 40466973743588702 83529784811913234 133634310489180522) (.w4 125901097332444758 66923959558804098 187122033625859946 67063464144211534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67907914851231414 129981440815211038 373732865069879402 132225548346102271) (.w4 77883125466634 336581750287180390 131525296794566762 66923263508547478)) (.seq (.w4 67907914851223402 142648695239025182 139404414396993658 147848698236046942) (.w4 133323858680680130 88174735965226854 231410307442347722 66361778185505374))) (.seq (.seq (.w4 88178313673508710 129700086099944798 154042126782107010 115338338424923830) (.w4 117306751748869522 107314407256034378 129130710815541126 166707397153459882)) (.seq (.w4 66781980581767406 351073669892214738 133634709935696382 67205296873215174) (.w4 373732912476915570 14293533338014207 54958120513907018 98167372515839674)))) (.seq (.seq (.seq (.w4 66648806554275390 128850880886804118 307302352438365042 368665915973767274) (.w4 269979998528409094 54958120545623314 97460914820157114 314763436537875174)) (.seq (.w4 166707633142958814 67205296873215174 43422027306960754 337844195873459914) (.w4 146300676094235134 132199036810628694 188518301795287162 156577892651700066))) (.seq (.seq (.w4 15130647992409690 67344947728682038 148411686871043786 67205296873215174) (.w4 126316407948248946 6685461442963838 99153509892168854 54964807586489746)) (.seq (.w4 500542052438194 122240114450437358 67768375618373502 187115019944134530) (.seq (.w4 67063464144211534 133209357863428638 373738710514215150 45248041233716463) (.w4 132791573486309074 166707495904029002 132931069967017722 43422460936917054)))))) (.seq (.seq (.seq (.seq (.w4 225930204050558666 231865014263028094 136445216159770438 260866390037565218) (.w4 148693689923608478 7284842247556730 66648806522162877 350370012389117590)) (.seq (.w4 67487356191837862 67907914851223418 133210096523217898 166707495713843438) (.w4 187122033629269698 67063464144211534 373733346120114718 132649852459723083))) (.seq (.seq (.w4 122803064557472490 350365979609075410 47925141547588522 122231833980372322) (.w4 68049953674299262 67626431281432458 129130723980807882 378236464697250434)) (.seq (.w4 67205296873215174 162063729990502258 185284954798664062 131523218305654894) (.w4 355577681979444562 112100654356440618 133359655925786410 120545590993162750)))) (.seq (.seq (.seq (.w4 67344947728682190 68049953720831202 67063464144209802 132084196616375274) (.w4 368666938252798342 307302343848168434 351073669892214738 146300675879676414)) (.seq (.w4 133465738630336214 75868486968178 23856114792605050 132789846918242006) (.w4 208930133765721578 109288984312748922 111257702686985226 129980075000793982))) (.seq (.seq (.w4 264802822371085254 131248422035590854 146300675874695678 108160438563574402) (.w4 105485945198283870 147854109641082750 166750144734891734 30610405920802469)) (.seq (.w4 130678582941779394 207237061973839570 131950361245195598 167136068988505030) (.seq (.w4 278732629641334426 107738599755943422 113508119631170650 111397022827875986) (.w4 67487355925367734 368665916219524986 103648842 0))))))))
def a19 : List (Nat × Nat) := [(1917,47134855224497874191398482666829143029296107094041),(2019,153411818722135584881986492133966209646511221194825744),(53,20463308936872626886465554387975491574717149872153),(982,190831924458479377122522045726039755334691266677121040),(2400,23294968443598589203114026254452369008840461778975),(1184,7379472316794281492520),(790,2127901052699134846685301425975836201207374218496425497882195236424155779820207224361480435892265)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 295060111058340953 108442184246823806 133071807235827174 166707590100618966) (.w4 148980850328709502 130394925839099178 20204575517935126 334744118488275642)) (.seq (.w4 131946495730320422 307302361028561922 264800743410044630 147849080489578078) (.w4 65659125728480966 133772655914847946 286658484816514138 358113885722060073))) (.seq (.seq (.w4 65655711474451814 132223589820468954 342630503133155018 103521427205328598) (.w4 111292229946252646 194011178256633497 288164824334146626 307302361028561846)) (.seq (.w4 111256143613202006 368665916057913162 134479023402190638 142507124523475530) (.w4 147848792655466094 287601078885656958 108156869363702290 128713811224758142)))) (.seq (.seq (.seq (.w4 134485920914409290 142507124523475530 147848792655466094 236794849619323262) (.w4 67486844866861742 142507124689143674 240355851142893674 275782442111533157)) (.seq (.w4 129135439652395998 295060222727492226 134476231468715098 142507124523475530) (.w4 147848792655466094 128986649227599871 309274644425155214 234827725703679650))) (.seq (.seq (.w4 288170936074701862 108167551194042094 307302361028561846 128708786205560406) (.w4 103521427205334538 341362087398677862 133634306222657490 133212115155881050)) (.seq (.w4 246475321849620718 266774628899951726 129023096074601698 220191864504392541) (.seq (.w4 150948259025356618 134339320898715654 176594235650939822 213432475082362545) (.w4 18514090187757942 150808424321843214 139686207396581558 220047115509632910)))))) (.seq (.seq (.seq (.seq (.w4 1059411766611298 60166493913284962 104782296661691878 194010585721674898) (.w4 9651446617147210 341361997304368806 131529892491759570 71899952909906)) (.seq (.w4 128708399627837438 368665916053590658 111397117361065658 342634793524856702) (.w4 264806588835892950 347175604810092650 358396232569001069 358425202198253430))) (.seq (.seq (.w4 4855896681026621 240598345003106310 9648371623339978 129693622262769602) (.w4 350934848046960290 50174647738109594 133772986552352770 129137896356907958)) (.seq (.w4 129412087064892034 132648963410568678 67487025236611742 133640701577463674) (.w4 147852812773034878 131489117371305670 247495959399833330 129411515870547602)))) (.seq (.seq (.seq (.w4 264808002058521470 67486844877082186 133212544877660026 373732461343615214) (.w4 327717298525604955 178671861554679274 105486761268413106 307302361028561882)) (.seq (.w4 130398370470236266 368665916057126106 131627986548886694 30473688589084278) (.w4 132793016685888334 133640280503689510 166707427159117398 307302343848167750))) (.seq (.seq (.w4 229306031170064490 82265135842788614 228498236756528770 40612242358733578) (.w4 122238546950553622 166707495652099966 368665915974029074 67768375874883218)) (.seq (.w4 133634886047041410 307302378208955466 373731877205381226 66642059160625587) (.seq (.w4 310583703219015318 303082233589467749 126878924112994738 30611594779660930) (.w4 128145535573499318 188662612606913954 106468650957610606 67487304588529306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132931645260629882 67768375874885422 133634886047041410 145876479065394250) (.w4 66781980577435866 341362113151574558 303546983419940970 133497674613851221)) (.seq (.w4 123078681045044926 120550023400853142 166707495652099966 67768375874883266) (.w4 133071936093620098 67907914851225302 66781980577435866 373731795636920862))) (.seq (.seq (.w4 172897630311060723 494155368045962 43703132751731906 95210210223496387) (.w4 310546332708179610 131808562854430566 132223589892557842 133212544909386162)) (.seq (.w4 133072382753188078 131915474235363010 66649193101334422 307302361028562322) (.w4 133641495984279658 327472356438642262 130115860400772317 248336158140473766)))) (.seq (.seq (.seq (.w4 249316467116942426 142787757687118754 67487304625103282 67907914851223418) (.w4 307302369618758634 126878786509279338 133071936093622914 132927891465506578)) (.seq (.w4 373739651118468186 146862509178921395 132226884259352674 195414722011008626) (.w4 144474627677691638 120551234547289710 166707633091053438 102955844437348038))) (.seq (.seq (.w4 147854109640558446 43702930827975562 325177993720172234 111257041424158426) (.w4 100706036585572734 195982259102621198 131522174389656078 127297777647029934)) (.seq (.w4 67486106122259290 208789151488345978 307302343848168302 133210036637339754) (.seq (.w4 131944734790461678 109469986977817626 130394938720719885 142781521595631111) (.w4 130115860578373682 248339808862675366 65661608248155042 129131157711818458)))))) (.seq (.seq (.seq (.seq (.w4 130397344008048150 133211428023764186 324192838757230830 266068269860979358) (.w4 50172916793811326 48065878951011474 131239711796435850 84092704497011114)) (.seq (.w4 126878786448066446 133209456550679170 129418598236498158 151930630828921058) (.w4 130117543142467966 132793111084864526 67487304588133022 130398370468136826))) (.seq (.seq (.w4 368665915974029078 107322795384841618 110694112725895046 133780974986397582) (.w4 303504343180452890 151930630828921058 373732461322768066 39199305531955847)) (.seq (.w4 160657269865123538 39900467417386686 73716869038634 276345637181263526) (.seq (.w4 67487356067975598 135746395027736442 368665915974029078 107322795384835914) (.w4 110694112725895046 327429230613038990 129418598418288346 147854109719994802))))) (.seq (.seq (.seq (.w4 133070690535411934 45251175431514494 19073844685509466 301959370226730074) (.w4 129696078896244938 267053994847702694 40329259743908534 349804575685672998)) (.seq (.w4 492591985001710 57211530625744914 327433057418544738 325178049530629274) (.w4 137715581621577246 135745454350344626 122234488027418306 68049953674299262))) (.seq (.seq (.w4 67626431281432458 368665916071027230 166707426990165718 373732461360779486) (.w4 131950962627873883 2323055561213034 131523205228599010 226520305488694050)) (.seq (.w4 359100066106774402 66924826918723834 129129362240243562 352201300693290518) (.seq (.w4 91272305029615198 347695300202666230 67768375874882982 110694675445122946) (.w4 133633923896117134 187992155275333010 0 0))))))))
def a20 : List (Nat × Nat) := [(1877,4103816255206045947242488446177050754292121606),(2546,1186342153541251615313911418715612451440072109506388156655470163238918),(1840,316946805790535180248896888861),(385,911162559226249510768706428969),(790,60452637219201296257056812),(1335,289611075797203168723889919441542432444064382285578284)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113087083931705885 133070690535804634 117032942327277950 132929789815491778) (.w4 224830923249620190 113093182711993678 120545741461982630 67344947728682190)) (.seq (.w4 67626431281433850 111257054354411742 110694095624670934 147854109641607054) (.w4 115901394682620286 128142417623846214 71586404041818 67487304639390486))) (.seq (.seq (.w4 152077604443850618 142639516833221706 129411279612225034 133634594165689354) (.w4 126878077889744418 133075376325988994 66781980585168590 132787828298162718)) (.seq (.w4 373739651118474766 207522488390814863 89019680568053414 142507124465665918) (.w4 126878077889743742 133075376325988994 66781980585168590 187438555540562462)))) (.seq (.seq (.seq (.w4 187397293830382121 341362744601808410 142504788259834818 85783018982018402) (.w4 133359518435051390 133071936076581978 307302378208955466 309808853761855594)) (.seq (.w4 43839798786203490 112811908464086810 106189138846356726 132649105052602010) (.w4 297030379830315686 133210070752628162 352200201146673390 152070934342995662))) (.seq (.seq (.w4 67907914851225286 132937018282156574 349771084909717002 50743331528187378) (.w4 70388112885550 135886187540186238 297030242426980143 39337324263048038)) (.seq (.w4 129130723775153966 65798171101957830 303089431964100110 166707426968800958) (.seq (.w4 318251711464804034 175859753404538266 81279200319841990 352197619813910850) (.w4 67907914851225826 66781980577437486 373730554582344222 352486263309248303)))))) (.seq (.seq (.seq (.seq (.w4 29767170889158298 352903162707513010 131945443462941846 297027588046390286) (.w4 106190487327023526 133359230928621250 87050197580975194 84092704497011918)) (.seq (.w4 147854109641607054 129130723980807882 84137239105310230 67487145568838517) (.w4 66781980584904570 111290241302072394 164593177804997225 10064162789068958))) (.seq (.seq (.w4 332915746572149350 36523068334877090 285489390423581078 106337937912563534) (.w4 122234028424759158 68049953674299262 133212544877660042 126878786509285614)) (.seq (.w4 367544925312586370 131804710224727630 343762200094681470 132223594283863770) (.w4 307302369618758634 367540299618783338 373732414052830798 122937209291055215)))) (.seq (.seq (.seq (.w4 262406237932726654 292104408860002126 285490009057854678 126878786728169162) (.w4 84094581509138638 307302352438365042 29768893045215338 95212963262828210)) (.seq (.w4 292147246894485206 43419549069018197 29774893115974022 95353700785131186) (.w4 368665916022000282 84095736801332950 336718390428994195 51159823187774486))) (.seq (.seq (.w4 70383777156770 39900308494556450 307302361028562274 367539891596890218) (.w4 133209357814402638 336761030626191598 29772715526393521 39058568004701746)) (.seq (.w4 66649476482144362 68049369615638918 129137896356906890 84094581509132930) (.seq (.w4 307302352438365042 336761030672060522 68049369579067521 67205296927475594) (.w4 200868782120306546 220717698368081118 29488547612527078 66924255755308754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67907914833397610 128850880903581398 67063464144210262 373732302443061790) (.w4 152353040757064519 231449901423331410 132508419153399230 30048332112793246)) (.seq (.w4 102249687295397554 66924255630919550 67907914833397610 128850880903581398) (.w4 67063464144210262 373732452766917150 65662763712023083 130118600599864850))) (.seq (.seq (.w4 152352280549200154 123785684298966582 67344947728682338 67626431281433862) (.w4 187121707195764438 67063464144211534 66781980584909138 166707427007603230)) (.seq (.w4 368665916057519314 339779062538897750 49719141750738218 119556511510889886) (.w4 43421481834716406 344599711080680775 339814614957367230 133772651321560390)))) (.seq (.seq (.seq (.w4 66359308604083626 67487304430200230 66781980589623162 129130723775160862) (.w4 367540303922008706 368665915973766734 180611732077480278 133772651337686974)) (.seq (.w4 195559441032616118 122234187396621206 129130723700180862 67205296927478402) (.w4 142501219109111666 43421447542476758 84101900083203790 58621245374835070))) (.seq (.seq (.w4 339820993003856250 160099495253579190 122234187391372550 66924216976213886) (.w4 67626431281432426 142641793222779422 133634177578241326 133212102250270826)) (.seq (.w4 123825210744580334 273527331168131461 137853737838254862 260866016497565710) (.seq (.w4 133772651321558658 338407257295888762 67344947728688570 67626431281432690) (.w4 142501236123045590 107600958944380114 147854109640558446 66360292122503374)))))) (.seq (.seq (.seq (.seq (.w4 373739651118468818 314625761259588595 23577813654769406 56510867081468678) (.w4 54677989757621238 19915933059188542 123074953018671634 195565372527681470)) (.seq (.w4 107598210162172526 133499856490530242 336718493277031870 110975579262092498) (.w4 133217410851604334 166707426990172398 294075519689756794 367539573733527510))) (.seq (.seq (.w4 147848809667038798 189793747204155774 30611638556762514 123646613165506578) (.w4 191478766837370518 115338050467210134 147854109641082750 126878786728169162)) (.seq (.w4 95213263954449026 128856387209989234 191519942689622358 115343599741903265) (.seq (.w4 66924062357391230 67907914851223402 55389110785379862 18936315537720334) (.w4 139690622331322918 243414941705506702 364158287645050558 492604848539054))))) (.seq (.seq (.seq (.w4 39900308494680066 128423892561232982 148553506465975894 339814632172228738) (.w4 368665916057651014 191483680299231130 67768375897952210 133634757342726018)) (.seq (.w4 373730966690538850 309835558783059075 169248050352948626 127299762021795030) (.w4 143204429630080550 123924776922189410 206252788529827518 67487145504345810))) (.seq (.seq (.w4 66781980584904570 148694243954331222 112101388850892758 48353697569640502) (.w4 191483680299231130 67768375897952210 133634757342726018 368665916053333346)) (.seq (.w4 131485999225047382 213292484826179698 14708379876399934 307302361028561754) (.seq (.w4 55391452458717290 218883292298936438 136453278134372146 134941041420472098) (.w4 88599774582872261 70551571730074 134936183975380166 0))))))))
def a21 : List (Nat × Nat) := [(311,314466089270681080348518096913),(459,6511166031661114068718936230707232),(597,7379472316794684375084),(790,958242063857228949481745350801),(2028,328065436306327844103607688191022933147692),(873,5172640920948884525323106014060682),(676,495233144358985872065987837996),(279,958227857466147902404127285429),(1427,1247920033345340504165609570485),(650,38551668825205269047903608770969149484),(843,1139548708192870538),(2409,340323577045767618267087991467618083602476),(879,41377089642344736266799297320295399468),(764,2765589164076245481295631420283097164192088108),(2392,594271672047820234288148217900),(1360,542278190397834262742385000492),(2148,64306292926324168303296302233931882537),(465,614078712676386318686534205484),(958,1361871256125760399097652242175042359389144754381791895495227985170603899527239900887873417258371537830018161842206253062)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 66931295145234093 133210191044609898 166707426990172398 153485116767146114) (.w4 67768375688373650 143204781831292802 347836724795741102 120545281696403762)) (.seq (.w4 339812665003935614 367546226653599042 307304383973625422 131486905463148650) (.w4 39063365604148438 132787828442071886 132374222932609682 356701163659006258))) (.seq (.seq (.w4 339820993018794250 118722347241379138 107314390075641186 147854109641344902) (.w4 129130723980807882 128856387029111426 289683212538415446 3730636516165426)) (.seq (.w4 350370003837589514 156289717654458074 110692089796169106 67768375618897806) (.w4 133641495984277378 187121707230760534 67063464144211534 148698654905279006)))) (.seq (.seq (.seq (.w4 14672621169740118 216534274484274994 98168424782824802 133211788970363626) (.w4 166707495713843438 103094142437107918 147854109640820598 373730966709019278)) (.seq (.w4 372461881313893807 289885182005281434 335870318756041181 126175696212796006) (.w4 136455789556368598 289145275341279010 148693685531778018 126034387517217763))) (.seq (.seq (.w4 136450262829177606 216534081321897638 5981723651150894 289852892623470594) (.w4 24140531803557594 634020962436542 87047466130021534 67344947694733574)) (.seq (.w4 368665916071027230 148552948157320790 84094581677166722 373732251079347898) (.seq (.w4 133350774167872143 4996475249295490 338684780920246502 129972438503981410) (.w4 243835135312068610 257771505551085246 136308421788117110 67063464173309686)))))) (.seq (.seq (.seq (.seq (.w4 307302378208955466 148411622227644522 367540303927775358 126181434143346254) (.w4 48347332596928154 150381831319391946 286440074143271254 111257054087555174)) (.seq (.w4 9922119756484270 307304895121531494 133641495984279658 148694243954331222) (.w4 84094581677170854 131523033619828410 31423745243423374 211117000170954))) (.seq (.seq (.w4 20201127442186886 111257019701462566 307309241512562382 133641495984279658) (.w4 148552948157320726 84094581677170854 311244969458339514 180601686148976362)) (.seq (.w4 43419518799777690 132787141173120718 338696076523933926 129972752017589858) (.w4 257768151180574738 309837693172394102 67203626136043802 67907914851223410)))) (.seq (.seq (.seq (.w4 368665916071027230 148412768979717846 367540303927775358 336718488975117902) (.w4 134380522582773402 350371666090331837 154037475333056042 129971450916180778)) (.seq (.w4 364450521723502594 67487355972423462 67907914851223418 133210096523217898) (.w4 148552948122331374 67063464144213190 132649435856970270 133781696595174754))) (.seq (.seq (.w4 128856387034091242 243874288357804374 131945430500057881 123084539352648422) (.w4 129130723980807882 84094581509138638 307302352438365042 220008260197879914)) (.seq (.w4 133357985191888742 132790589928056550 122230961792942434 68049953674299262) (.seq (.w4 67626431281432458 126878924167122634 128850881090622082 67063464144210262) (.w4 220089652838998558 122235278536808533 368665915996047230 67063464144213190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 338407974536685306 220043069756608094 311244969269858010 309837431366028986) (.w4 148411622241671954 84094581677166546 307302369618758634 284336021204570218)) (.seq (.w4 12460956524941058 133350095553105598 47931442176796570 290559870026583646) (.w4 220043069497738482 133781696704750182 126180656753217258 107314390075641234))) (.seq (.seq (.w4 368665915996309382 148693685610680022 67063464144213190 367540299632026142) (.w4 336718488975117902 360930743473908094 131526959219015850 244960038978781186)) (.seq (.w4 23574081254008306 132228559034450042 98169099093741222 205832968443202282) (.w4 132510618379429274 97886679280585382 122234187350085310 68049953674299262)))) (.seq (.seq (.seq (.w4 67626431281432458 166707495932726986 67205296927477890 142641793388709746) (.w4 131803980315561658 147848814210654862 133632811556350158 50877835861010814)) (.seq (.w4 128424991990292418 70817581537211 39767795868041510 131528428055494762) (.w4 29068813377408090 308011180985749174 152352280655892770 70723244478769018))) (.seq (.seq (.w4 166707426990164358 343192284644839554 368665915978485718 156299673262556154) (.w4 67907914851225306 187112554563308522 133632291807890290 122233074999568590)) (.seq (.w4 147854109641082750 373738676160367326 374861019837933435 41025581351767878) (.seq (.w4 211121463951878 40322873137758210 276201394710971506 301956290732688594) (.w4 355584150128496334 127167013173003258 133781696568824154 110692089796169106)))))) (.seq (.seq (.seq (.seq (.w4 67768375618897806 133641495984277378 294076069425385046 84094581509138638) (.w4 307302352438365042 373738676160368746 131528427790174943 133357869208506122)) (.seq (.w4 149538170601013550 247909272835400294 70383777163374 226658942657037438) (.w4 307305075446318078 126878786509279338 128856387034878594 48347332620652218))) (.seq (.seq (.w4 84101900083202782 42017648984172926 372461881313927782 331227008259786278) (.w4 199359155665440410 129412319189733430 166707427213250250 336718489029513346)) (.seq (.w4 112101191385156318 67487304339361470 108864959392188282 367540029201256098) (.w4 199401241991384654 249036624295826933 215261662479870 4157053769685918)))) (.seq (.seq (.seq (.w4 173643850644128318 338689269137220809 87049531801409238 110692089796168910) (.w4 142506085084104590 147609846313717718 271413610022637209 368665916095013478)) (.seq (.w4 336718489035279958 130960212291160798 205551605139314210 67487304410271170) (.w4 132789142706653050 367545449282864126 166707426948222542 37377208581689046))) (.seq (.seq (.w4 123925631434034862 67344947727109234 166707427007603230 131803980315561658) (.w4 128856387020857998 35962480667593046 138562711455377790 244813481663210430)) (.seq (.w4 136452723800867750 290702737568501538 148408821806473118 131246682363990142) (.seq (.w4 65655706952992094 229617505100792871 190492414718313382 49755871285023758) (.w4 47500433525900878 247948799383896066 0 0))))))))
def a22 : List (Nat × Nat) := [(2392,60453190837702336568590380),(2059,747754170702166617624330706961),(2211,60452637219178755060498461),(695,60452637228214542422999084),(255,60452637219178755396173868),(1048,344407464740928284501513430682187374764170),(1460,72845160104098202057670700),(265,167635426810859198822918611447542988390906010095845404),(1761,258733411788714721671251310231527667088616794909703662935092607149142117748845500169669836828)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131246682363861893 65655706952992094 131662735777897351 153761343227372850) (.w4 338413794259701358 67486106112435642 66922997206419322 67626431281432426)) (.seq (.w4 131242056663900702 37369838320551262 131943901481078454 205551171455353898) (.w4 166706121319852238 368666362733989462 131803645308112570 373729497815392910))) (.seq (.seq (.w4 127305104996467743 125333379964802094 312236247883517414 129417902619563430) (.w4 37510567255016478 37369838511001150 205551171264907082 97884020638943910)) (.seq (.w4 336718489186668194 85781657454708946 147854109641082750 129130723980807882) (.w4 142505681432154754 84094581677166550 127589048661420414 312089286811255778)))) (.seq (.seq (.seq (.w4 56510115243560622 128283803521065078 339812622339476490 243409452643591578) (.w4 35397056776570686 169946029780176498 54678518094569410 67344947736282322)) (.seq (.w4 307302378208955466 166707495713837162 142641793240862842 336718351577852110) (.w4 368665915978354322 190458193711663446 50182464504795854 335447805647979846))) (.seq (.seq (.w4 302946302343446626 294075519669569358 312933826554201438 309839862009499746) (.w4 247775952622518274 205698175191159414 35399530738420166 115338050450296474)) (.seq (.w4 68049953674299262 133212544877660042 126878786509285614 367540303927775874) (.seq (.w4 336718351536164430 205734429047328462 127579308463817449 34552116608705858) (.w4 26670825929123858 139967587555803322 335458813643657102 23714385246364262)))))) (.seq (.seq (.seq (.seq (.w4 148694243956428442 48353603078660262 132225436896136906 271981227766945494) (.w4 160093280613898254 185002926830851802 191617872197002846 120543894402043582)) (.seq (.w4 67344947722258394 66924217016846230 126879357901670250 336718351590691458) (.w4 133352015188921458 373730966690539726 63966122960653263 58759892307084378))) (.seq (.seq (.w4 36530107749827710 106331091671392662 205691874404672830 148412768977620566) (.w4 133209508171812990 205728209854736622 216254427634668709 40463821109135166)) (.seq (.w4 286048964426924686 156290988997542926 111256229515824706 149678882309213850) (.w4 133635431490590422 148412768977620566 187121707213983870 67063464144211534)))) (.seq (.seq (.seq (.w4 48347332444758558 373730966913879754 63966122960655071 58759892307084378) (.w4 36525297508091006 12033293775701119 22448232989393434 39900308456931342)) (.seq (.w4 46946219702158426 131947784219722014 13019619980943166 40462047243732386) (.w4 309841249408847746 302516345887333434 132226789613045582 131523252453182414))) (.seq (.seq (.w4 149678882309211346 307302361028561106 166707426990165718 294075519689756794) (.w4 137582145658226014 169944466727964270 84094581677166698 199780890317924734)) (.seq (.w4 49754724499527486 633784748809494 65804007961855102 67344947688837466) (.seq (.w4 129130723775160862 148552948157320726 133209508169590990 55384769523820782) (.w4 302561820955840174 50602856112128989 284782323007947754 302518476128722166))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128150457620172374 133209508171818338 129418490862315758 128856387034092254) (.w4 84094684465664158 35123553236853143 246079500826771626 372471218342009686)) (.seq (.w4 131519906591866990 166707590130246038 336718351577845890 84101900083201374) (.w4 55419953895903046 228075448688774129 118722690849640142 110973564772879714))) (.seq (.seq (.w4 133639623316670318 336718351613103638 147849917810812346 55382768030787790) (.w4 292779780879617726 24288437631909986 132337360453177474 147566793568879546)) (.seq (.w4 206255159505655238 123922045176063630 120545711402061498 110973564772879566) (.w4 133639623316670318 128145836252139030 112950838940083554 169944466727962150)))) (.seq (.seq (.seq (.w4 84094581677166698 123646693895940478 336013006481690043 30619485467774622) (.w4 132366930070539986 120542674566975138 107314656363480958 142500785094199174)) (.seq (.w4 149683323309860194 66781980545197362 302948664348189214 133216968531977890) (.w4 131524270374988014 129418490862308950 128856387034092254 306993872066513238))) (.seq (.seq (.w4 204844486018400258 137573783355589594 126885465341110482 189929606690704938) (.w4 112943889609854046 129975084415782606 368665916053590658 335029639147095590)) (.seq (.w4 339819670157332434 367540303947566686 147854109656682062 335072181001195066) (.seq (.w4 312931349452226733 367686144010821214 133359389584597410 368665916055822466) (.w4 148694243954331222 169944466727964270 84094581677166698 192607723836248222)))))) (.seq (.seq (.seq (.seq (.w4 208645729644390046 138417439440839406 273524827012271714 251853753354225054) (.w4 54678517882887414 55389137450897102 179092420609249438 48348513543595450)) (.seq (.w4 78183031372320402 307302361028561158 133641495984279658 148553506465975894) (.w4 128144049510492366 208612015449515362 297590800081946926 132789357293142886))) (.seq (.seq (.w4 295062060928017986 79450261443651002 142641793257770582 351214471712679674) (.w4 133781258510339094 67487304430325270 133212544877660026 367539973141506286)) (.seq (.w4 30656993453346382 185427454286303585 257621422032621342 247775952755425282) (.w4 294075515376698214 108871165457925330 367546226668539554 133634117230988878)))) (.seq (.seq (.seq (.w4 307302361028562274 84101900083204202 126040884464822654 98314140211685590) (.w4 314763045700052018 79449432592680806 67768375669491886 187121741559302018)) (.seq (.w4 142498753574275954 108871165457934074 128856387209989690 133634117230987606) (.w4 307302361028562274 326064981549715562 122797511163973329 180640537168514474))) (.seq (.seq (.w4 54405409568399294 129136594886266478 351214471712674434 336718351580597270) (.w4 126878928238749902 67344947727109846 368665916071027230 133464274046486870)) (.seq (.w4 129695812597910946 294074712361607102 67063464144213190 368665915973773050) (.seq (.w4 110700370573723146 309837933626853262 129981440815210554 351214471827489458) (.w4 336718351580597270 283554937150318798 0 0))))))))
def a23 : List (Nat × Nat) := [(2392,7379472316794281623596),(251,1373265678096247529393450966597340277458287472576081166353),(287,5932172468484735026851916418529301415789404192),(878,1257823553659601030567500882077),(901,7379472318447038824492),(2316,60452637313782935342907420),(2014,15130340107993551888548204405775479062652092516034072169484638776673312774)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120545736965955449 147854109641082750 148699105861635670 132196339571165526) (.w4 132788816123734030 131380479339859330 290280525106585466 338695136069095006)) (.seq (.w4 110693764891611002 148693097143142286 67205296927482022 43428229086381938) (.w4 131519924093259466 351214471827498034 336718351580597270 133773549044705486))) (.seq (.seq (.w4 67487304430325270 373732912476915578 131942875263967291 66648806554274538) (.w4 129137896356908694 67063464144213190 131803980329062094 128856387209989690)) (.seq (.w4 133634117230987606 307302361028562274 283562260219891818 350369892335423141) (.w4 132232991442538174 130254059584820614 40331660932882334 6977528754406682)))) (.seq (.seq (.seq (.w4 496530476302754 57218514242568210 220183828502087266 169526166811381534) (.w4 367686143702015866 326022405444673594 108871165457925330 67487355957743266)) (.seq (.w4 67907914851223418 133210096523217898 148412768979724526 187119465241055358) (.w4 307302352438365042 133781696791252538 128856387034091030 108907037025044822))) (.seq (.seq (.w4 130256597889128117 216108072270237358 51722781691420042 130394608202612754) (.w4 133210087933021586 148553506468079854 67063464144213190 126878928445710878)) (.seq (.w4 84094581677166698 262029424332574422 67212916158572285 122234028474566514) (.seq (.w4 68049953674299262 115380961651132298 98309162193200513 131380479339859646) (.w4 129137896356912406 67063464144213190 133774502531637790 367546226668539414)))))) (.seq (.seq (.seq (.seq (.w4 147848809667038798 23581291623197054 132226918320513818 98167372513480358) (.w4 121671611104299754 122234518050644722 368665915996047230 187115024261647958)) (.seq (.w4 351071711316872050 133774502531632150 133640521021984278 129981406478405498) (.w4 67907914851228950 367540303926993438 131425035115761230 123079007681842877))) (.seq (.seq (.w4 293800023280651486 131387170773995122 54405409568394250 133350095458078318) (.w4 133781696579046606 142647720276725270 84094581677166546 120545736968049282)) (.seq (.w4 147854109641082750 120588248777428682 315329779396052205 363747598590743246) (.w4 43426489630000982 128282536329259107 131526156056596134 150382591304470874)))) (.seq (.seq (.seq (.w4 361351779924512394 249183842951045734 67487356072434946 131241687300638586) (.w4 103095920653176962 263118112603834230 148409006707907478 154046645023475150)) (.seq (.w4 51729052454822806 133210049481867282 120546170982830206 128856387029241810) (.w4 284931387374152062 353716836930621218 50181609760034598 147853074789767434))) (.seq (.seq (.w4 120552909567231830 320568746486210726 496616382209269 338411255888289106) (.w4 129412318917895610 107314390075641234 147854109641344902 43422044312897366)) (.seq (.w4 367540299837673162 132477127353110094 237498547028558610 301953009299162186) (.seq (.w4 307302361028561538 132649062184194154 38538292835189686 362752051254861193) (.w4 58765299714431958 18648509654959550 132653048058150930 147854513336419274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148552948124288854 263112666865140946 133211711706566306 138274811314677998) (.w4 302097032689946270 370918832557072774 142638769719412566 133216062289684686)) (.seq (.w4 130820217855092974 66781980584911766 373732379752473118 131528629771217199) (.w4 301961500436404214 249183842768850466 310125688127953794 51729052454817794))) (.seq (.seq (.w4 148550435712598034 367540303829737638 368665916178370126 320533622045478242) (.w4 307302343848168530 320576219508445290 61442709126191037 132645084922577846)) (.seq (.w4 225539790152992150 133212544889982790 128856387008669934 130256542113506199) (.w4 353745603516895826 153474233199165454 50174450096606830 46802097879721362)))) (.seq (.seq (.seq (.w4 67487355966000966 67626431281432442 131239724500591134 262236009284964306) (.w4 191758785819377778 130960933879878834 338695136214195838 54399199053816046)) (.seq (.w4 247775626298592878 67344947728680174 131099042788084810 142641982219292306) (.w4 51729052157418390 132792703214747666 67205296927482774 128856387182593906))) (.seq (.seq (.w4 368665915994869866 138180434590765182 191758841769430693 154041211950277214) (.w4 56650857128464674 348687497839449102 261279376969508250 66924642245084682)) (.seq (.w4 67344947728680810 130395355346308170 263113087703519354 634897342989774) (.seq (.w4 320533682240954306 67063464144213190 147848663902134814 71900057768062) (.w4 133210049255903062 274695798295439598 152352787460068257 186410838591343334)))))) (.seq (.seq (.seq (.seq (.w4 127301033260813878 274657328404044546 122233126500241034 263112739600009086) (.w4 286048964467688894 169385004013256718 43421730668086674 320533682240948054)) (.seq (.w4 67063464144213190 120545591161201182 148412193677184714 161778328111917438) (.w4 132086176691979018 93241401410917510 223566239872126514 215824956547867974))) (.seq (.seq (.w4 98174003937087186 128142928527167138 139686993160373786 260862906949111690) (.w4 102253389756439946 294074982743213950 26951836989332790 634897342990010)) (.seq (.w4 6544325559132098 169385004013256718 43421730668086674 320533682240948054) (.w4 67063464144213190 120545591161201182 148412193677184714 314444639597692654)))) (.seq (.seq (.seq (.w4 131945430571617002 131526993518861638 131663951301780854 339818549214643786) (.w4 139402142464147670 50178083649949294 52292002199044098 225540554611033534)) (.seq (.w4 130401312701091518 148552948114327382 368665915973771430 67063464144213190) (.w4 367540303926993438 277999754737028686 15696252311373750 79455759079768522))) (.seq (.seq (.w4 66922932780992382 126463884078155626 338689475475220150 307302378208955466) (.w4 373732431287226474 127581451849867871 307587916285021858 359514427267419662)) (.seq (.w4 127306505120454650 67207663332953770 67344947710068594 66923263508547478) (.seq (.w4 43419531766204266 263112593851748042 348678787517449702 110694001309192482) (.w4 147854109641607054 143757270 0 0))))))))
def a24 : List (Nat × Nat) := [(819,77078356138414680573444234),(856,900814491796176940),(2584,4543569270383528948316590550810653),(1942,316950432567971507239406501920),(1602,347128892178599474212043457026029001498656),(1869,631409872672713583206808780832),(2199,38884077265906752671421442230476668961),(1096,500938017408376259164597299815151145910316)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 373732332513863885 132650934790689059 238483881168542438 44413473276495266) (.w4 57491266140831762 154041890489435730 139402103881541050 67344947728682606)) (.seq (.w4 66078323167923274 43422048633818466 103095920722644682 147854109640820598) (.w4 373732332712431574 296605233967304571 62984026929565470 132225866358624083))) (.seq (.seq (.w4 131809348833580930 15551937007128254 67344947688833478 120552909567231830) (.w4 110700370675310758 142646822572459918 128856387034097082 192040341401086334)) (.seq (.w4 16259090504158878 106613932674449878 145034425029562010 79453285398941322) (.w4 43426489553325018 40892270151929546 204991713079527166 130396716899831438)))) (.seq (.seq (.seq (.w4 211743577941020346 148693410844582502 67063464144213190 154039236209610130) (.w4 67907914851231130 147855101848658462 112566211717834958 311104240311014821)) (.seq (.w4 173185835399447490 132791509069402158 191758875995607386 154043642906093098) (.w4 81278324349674938 110692089796169106 67768375618897806 133210049337558914))) (.seq (.seq (.w4 294074987087735022 67063464144213190 142641793240211998 263112593628408014) (.w4 40888778232242790 139408043505944318 360358387395701118 311104064270175726)) (.seq (.w4 98315686369895026 284782434512212130 66080286050157118 294074660901293770) (.seq (.w4 263112593850699730 2608181399593574 351901933699074 148552948131896390) (.w4 146019793613693550 67205296873214234 132649594924238706 132328482829962758)))))) (.seq (.seq (.seq (.seq (.w4 132789838236555654 130956746178630458 368243334390025882 126311954100587274) (.w4 76070667660758418 68049953673774958 133210049337558922 294074987087735022)) (.seq (.w4 126463849727202502 148696760975564086 247768350455694474 310125559096479610) (.w4 153476294846385130 128849871566999786 307302352438365042 1946545874079850))) (.seq (.seq (.w4 121105637496395709 258327634991712998 164038229463600814 132789842622750622) (.w4 15551971365683314 132645140879835590 76070667660758418 120543675325679470)) (.seq (.w4 43426489630002834 126458343789629130 148696760975564086 72290788770954) (.w4 344178868694621058 67626431281439342 154041637175365898 67063464144211534)))) (.seq (.seq (.seq (.w4 175053656565293598 132373999558005053 16115492659859102 210200933006639570) (.w4 128142962886649350 243268783905251230 175010973365511790 154041637322297578)) (.seq (.w4 353091467544298 249183494876504678 78182795204959106 103092265424980230) (.w4 67768375618111350 131101482552330114 120552909567231830 148693689923604114))) (.seq (.seq (.w4 128856387029115046 148454271373479434 146580273883974549 311108316466581590) (.w4 98878537568294306 81279097201167878 67344947728682014 66781980552398902)) (.seq (.w4 338407983145100854 67626431281434578 339821229428908574 127302497042671998) (.seq (.w4 230039464426802858 131522951766542990 15551975770754722 346710829282951622) (.w4 8514620315599402 50603126769784806 135041784089478422 260866390037565170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 346147887782895518 67344947680708642 294075519612948110 67205296927474898) (.w4 263112593794598770 120543086897598278 339814632379584202 367540462841302622)) (.seq (.w4 131774449228648014 15974179645885878 16012748671880906 124064865639015153) (.w4 67344947730910910 67205296927477370 131945387791419250 45536976414769606))) (.seq (.seq (.w4 72290788773518 44967090219853638 51580304562782226 61442541690755846) (.w4 339814632310116026 128856387034091102 148411879844810878 133210049255906614)) (.seq (.w4 103136799990294766 103093210369958513 275216197910466214 50174836638424646) (.w4 70388071990542 243416281559008698 132646957852462886 146019110713893030)))) (.seq (.seq (.seq (.w4 47922543178098066 126457162450800454 43428731597430070 67063464186547790) (.w4 307302369618758634 133210049337561194 148595008729065710 131663934068822509)) (.seq (.w4 67486106025001422 133212544877660026 161542857663129838 148834487648197281) (.w4 308852522283241658 315322344855250754 341362727272384342 132647460231750403))) (.seq (.seq (.w4 338971169472447426 118858128406679250 264808001904774298 94650309706190410) (.w4 116884539283803538 147854109641607054 131241386874179274 133070643308597470)) (.seq (.w4 94692550668259454 349811641002828389 50174450049548294 50212245888110362) (.seq (.w4 94938059582806337 129418598373854362 80721181022429526 78181712805700754) (.w4 307302361028561158 126316536652566162 233696130661420078 132927891388827478)))))) (.seq (.seq (.seq (.seq (.w4 368665915977435778 148552479973379426 277437006647070826 67486011812292262) (.w4 373732405670774650 145744013794248879 130254931649304778 80719969818842126)) (.seq (.w4 131519185081009742 16260108705795742 50181146072383946 135883378644294130) (.w4 94650017803734802 67487355921172514 67907914856990586 66080230207726110))) (.seq (.seq (.w4 126316536652566162 47362698293480494 120552909567233698 300231136821316330) (.w4 62700310051884902 71758224754418 233696130738759382 135745454350337522)) (.seq (.w4 66080251682557634 47362698293481106 120542709239189194 338971169472414991) (.w4 118856573628518098 341369384548633754 142501060028996966 94650000367748366)))) (.seq (.seq (.seq (.w4 116884539283803538 147854109641607054 131241386874179274 109708727047753950) (.w4 373732422702796486 99442234773375619 118860147127291454 264808001889439326)) (.seq (.w4 122234311962857034 147854109641082750 120543675384925838 148552479952801426) (.w4 368665916056994258 138704668538284414 164321693075701762 53557746159129634))) (.seq (.seq (.w4 45532720105456858 132786866103062210 133071300358508650 133209478102454398) (.w4 272926221303621870 132934269367556594 43984143794636630 132611345076391626)) (.seq (.w4 70589473465369538 123359494600593106 347561361589865626 142501060028996966) (.seq (.w4 126455152408069442 87050158816561794 147854109641082750 120552909567231830) (.w4 34316168210616006 264808001894423057 317951954 0))))))))
def a25 : List (Nat × Nat) := [(980,10466040305917235738631993412771844),(2463,190836675164007235367304176196958797171077661973905432),(1055,77076400472743357325049900),(2240,11450733276472356363450052058027943723610048775119567394701341),(356,7160203138977229539929560627912733),(555,23295336453543535116810872559299609825979499888717),(336,33899370800321613639723156190154432529),(243,631409872672920791123617185836),(2425,645217741023431366281686863395975806386220)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 67344947715581413 367370447844483614 132930416856074526 148552479882552806) (.seq (.w4 329118633729298538 132366607874987390 33710680995334330 241723252705922618) (.w4 193171366203952998 329404048081880446 81278023460522842 90567122882463614))) (.seq (.w4 126174506355199630 47080836772206382 145879038937075726 307302343848168302) (.seq (.w4 494520440915358 66077885138934966 341362834643160418 133212544715391950) (.w4 367399218546944238 90711050442221950 130817954610743830 132371229309211826)))) (.seq (.seq (.w4 33426182187585214 132652459411050042 122232989277423566 68050142652860286) (.seq (.w4 152071492707223434 102955844418080262 135750685642000238 57916940393189142) (.w4 129978962499012366 43702668835358194 133068341382418114 148559669749944426))) (.seq (.w4 63589565992341138 155448604014484181 66927249340696714 67485749601699690) (.seq (.w4 66080762932168570 53554465100730058 69641277761720002 155306277354413757) (.w4 132365800470547962 33709027324002786 241722256334324662 70300314734760030))))) (.seq (.seq (.seq (.w4 50597251041928046 144467046845589706 113509416721649678 79449432606183022) (.seq (.w4 67344947690539958 74241063131745134 66085628906375030 109708727047622290) (.w4 368665915974028802 34279995981497842 120546170777833158 162344731278420350))) (.seq (.w4 307169685428047410 339955455455068838 229054310568627894 90567054397474766) (.seq (.w4 109708550874008050 66781980577437486 34279995981497562 338689234983915210) (.w4 152068928553028682 126322451014422190 67344947753193158 373732250903454238)))) (.seq (.seq (.w4 54543372612308043 258887342269859402 357969836856643226 130402661085022078) (.seq (.w4 109708727028352854 133209469435580182 341362834652342510 345866326967911374) (.w4 148552479988321794 2049022723074430 6267678145978982 132785844126679734))) (.seq (.seq (.w4 81982093325700762 345866326982200842 135742641149906434 34279995981500186) (.w4 66080762763611182 131241386874179274 240840882893295302 136062118260318926)) (.seq (.w4 249461306371544781 266775990279543790 220189077025918658 296468052682412138) (.w4 126315922453234914 368665916045592406 132646116008171635 86485714261839522)))))) (.seq (.seq (.seq (.seq (.w4 154751212953343570 186412122737675986 264801550853547606 67063464171999190) (.seq (.w4 67344947728681386 116884522103409746 147854109641607054 130396961944047306) (.w4 127301699071053458 132788816025554602 23999776992461494 133071309004675186))) (.seq (.w4 113973586615537790 33713300779110065 61293703825397310 47366117099900578) (.seq (.w4 47078324397221854 129415703413591626 66781980545191934 66080251682562590) (.w4 148552479972855138 133209375023238822 24281247686666478 126459352786341566)))) (.seq (.seq (.w4 260541017621466778 129979478018426354 66080762932176414 131241386874179274) (.seq (.w4 148552479992254686 98168283043401382 24422006553644718 131565772648290418) (.w4 133071308988678833 132191700776194174 328280132414281598 784117433696914))) (.seq (.seq (.w4 296471471534444086 53560684161604926 85782155716265178 147854109641082750) (.w4 120552909567231830 131945928795033234 129412134307433990 64818367684651390)) (.seq (.w4 89163973170668458 338975863610085042 100841492169958950 64813661581938098) (.w4 83111175680761562 90566830875806006 116884522103409890 66080251608106894))))) (.seq (.seq (.seq (.w4 131241386874179274 126315922472374494 129412516558605834 132226497530761174) (.seq (.w4 103377305278420362 307302361028561846 264801048354163654 133071807182999234) (.w4 218744869797957758 218354215454311534 158682246240346078 125330360603968522))) (.seq (.w4 113510705142501038 132934638828850118 67486844845099398 120546170925680506) (.seq (.w4 126315922469097158 373732414091365898 132928192229314203 343339430212734930) (.w4 307302369618758634 368665915994869866 152071492707356002 126315922469097158)))) (.seq (.seq (.w4 109286672422775166 148552479968399586 23890916857777863 360367794508867577) (.seq (.w4 215270242713650 254533447888084030 138000959902417954 172061278749298406) (.w4 6409617114238586 137435738844892658 132336192185244698 133494857231436446))) (.seq (.seq (.w4 132505846486207034 67486746156925334 133212544877660026 132789846907365614) (.w4 137969329667772034 14847811696135970 254527997742754174 132085944668458654)) (.seq (.w4 130397167781087234 23859056751480550 108581091932835326 8656573209970350) (.w4 74390983475386 73254999006971698 3731366677506 0)))))))
def a26 : List (Nat × Nat) := [(897,77076400472768648374190124),(966,316941969460008860486925017105),(1564,5172509676936013524885135123906592),(1080,631415313872185248235542380576),(945,77076400472769747885817900),(169,792319408243763260170034216991),(953,386131474325812398268209063152062831909381041694130183),(1808,25579356363037491722461384778956024534497904099334),(868,92743488169903063333900204076861873340131148956437460799209452860991202255352107352726019741631822777385116558490870257322950670)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 40).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac7998f2f1e5c3cb47940f231e323c506d30d3d151c2a345420a7d14e4297052d8a3b146227844dc89aa12e023b84448883109e209c3c2075f0eb21ce034185400a7e14f829e853c0a7614e029b851d07f20e2415a8019 else (if page < 2 then 0x287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd else 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d)) else (if page < 5 then (if page < 4 then 0x297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a62948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d else 0x29fc53f4a7e14fb29f453e4a7c14f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be) else (if page < 6 then 0x2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff else 0x2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f))) else (if page < 10 then (if page < 8 then 0x2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f else (if page < 9 then 0x2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf else 0x2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff)) else (if page < 12 then (if page < 11 then 0x2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f else 0x2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f) else (if page < 13 then 0x2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf else 0x2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f else (if page < 16 then 0x2f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc09780 else 0x30005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c1)) else (if page < 19 then (if page < 18 then 0x30826100c1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc011801 else 0x31026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c219842) else (if page < 20 then 0x31826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c419882 else 0x32026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c2))) else (if page < 24 then (if page < 22 then 0x32866508ca09940327e64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c819902 else (if page < 23 then 0x33066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca29944 else 0x33866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc29984)) else (if page < 26 then (if page < 25 then 0x3408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c4 else 0x3488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a05) else (if page < 27 then 0x35086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a45 else 0x35886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a85))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x36086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac5 else (if page < 30 then 0x36886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b05 else 0x370c6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b45)) else (if page < 33 then (if page < 32 then 0x378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87 else 0x380e7018e029c0438067008e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7) else (if page < 34 then 0x388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08 else 0x390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48))) else (if page < 38 then (if page < 36 then 0x398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88 else (if page < 37 then 0x3a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8 else 0x3a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d08)) else (if page < 40 then (if page < 39 then 0x3b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d48 else 0x3b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d88) else (if page < 41 then 0x3c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc8 else 0x3c90791cf229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e08)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e49 else (if page < 44 then 0x3d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e89 else 0x3e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec9)) else (if page < 47 then (if page < 46 then 0x3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f09 else 0x3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a) else (if page < 48 then 0x3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a else 0x40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca))) else (if page < 52 then (if page < 50 then 0x40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a8031005a00a else (if page < 51 then 0x41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a else 0x41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e411a8231045a08a)) else (if page < 54 then (if page < 53 then 0x421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419a8331065a0ca else 0x429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b) else (if page < 55 then 0x431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b else 0x439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb else (if page < 58 then 0x449489251242247448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b else 0x45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25344a48945128224f449c8935126224b)) else (if page < 61 then (if page < 60 then 0x45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c else 0x461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d445a68b49168a2d0459e8b39166a2cc) else (if page < 62 then 0x469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e else 0x471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e))) else (if page < 66 then (if page < 64 then 0x479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f else (if page < 65 then 0x481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf else 0x489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f)) else (if page < 68 then (if page < 67 then 0x491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a46048be917922ea45c48b6916922ca45848ae915922aa45448a69149228a450 else 0x49a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad495892ad25524a8494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498492e925924aa49449269249248a490) else (if page < 69 then 0x4a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d949b0935d26b24d549a8934d26924d1 else 0x4aa0953d2a7254d4a98952d2a525494a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a28944d2892511)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4b2c96552ca25934b2496452c8258e4b18962d2c525894b10961d2c325844b0696092c0a5804afe95f92bea57b4af495e52bc25764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aa8954d2a92551 else (if page < 72 then 0x4bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc2597 else 0x4c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5db4bb497652ec25d7)) else (if page < 75 then (if page < 74 then 0x4cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca618 else 0x4d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca658) else (if page < 76 then 0x4dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca698 else 0x4e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec4dd69ba9374a6e84dce9b99372a6e44dc69b89370a6e04dbe9b7936ea6dc4db69b6936ca6d8))) else (if page < 80 then (if page < 78 then 0x4eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca718 else (if page < 79 then 0x4f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009df93bea77c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a7704ede9db93b6a76c4ed69da93b4a7684ece9d993b2a7644ec69d893b0a7604ebe9d793aea75c4eb69d693aca758 else 0x4fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd4f989f2d3e527c94f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a94f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd2799)) else (if page < 82 then (if page < 81 then 0x5030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fe09fbd3f727ed4fd89fad3f527e94fd09f9d3f327e54fc89f8d3f127e14fc09f7d3ef27dd4fb89f6d3ed27d9 else 0x50b8a16d42d285950b0a15d42b285550a8a14d4292850509ea139426a84c5096a129424a848508ea119422a8445086a109420a840507ea0f941ea83c5076a0e941ca838506ea0d941aa8345066a0c9418a830505ea0b9415a8295050a09d41328255048a08d41128215040a07d40f281d5038a06d40d2819) else (if page < 83 then 0x5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44328855108a20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d431286150c0a17d42f285d else 0x51baa37146d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5198a32d46528c95190a31d46328c55188a30d46128c15180a2fd45f28bd5178a2ed45d28b95170a2dd45b28b55168a2cd45928b15160a2bd45728ad5158a2ad45528a95150a29d45328a55148a28d45128a15140a27d44f289d))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x523aa47148da91a5232a46148ba916522aa451489a9125222a441487a90e521aa431485a90a5212a421483a906520aa411481a9025202a40147fa8fe51faa3f147da8fa51f2a3e147ba8f651eaa3d1479a8f251e2a3c1477a8ee51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de else (if page < 86 then 0x52bca5754ae295a52b2a5614aba95652aaa5514a9a95252a2a5414a7a94e529aa5314a5a94a5292a5214a3a946528aa5114a1a9425282a50149fa93e527aa4f149da93a5272a4e149ba936526aa4d1499a9325262a4c1497a92e525aa4b1495a92a5252a4a1493a926524aa491491a9225242a48148fa91e else 0x5346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990531ea6354c6298b5314a6254c42987530ca6154c229835304a6054c0297f52fca5f54be297b52f4a5e54bc297752eca5d54ba297352e4a5c54b8296f52dca5b54b6296b52d4a5a54b3a96652caa58d4b1295f)) else (if page < 89 then (if page < 88 then 0x53caa7914f1a9e153c0a77d4ef29dc53b6a7694eca9d853aea7594eaa9d453a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d2a9a4 else 0x544ea899512aa245446a889510aa20543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea839506aa0a5412a821503aa06540aa811501aa025402a8014ffa9fe53faa7f14fda9fa53f2a7e14fba9f653eaa7d14f9a9f253e2a7c14f7a9ee53daa7b14f5a9ea53d2a7a14f3a9e6) else (if page < 90 then 0x54d4a9a55342a6754cca9955322a6354c4a9855302a5f54bca97552e2a5b54b4a96552c2a5754aca95552a2a5354a4a9455282a4e549aa931525aa4a5492a921523aa46548aa911520aa40547ea8f951eaa3c5476a8e951caa38546ea8d951aaa345466a8c9518aa30545ea8b9516aa2c5456a8a9514aa28 else 0x5554aaa55542aa7554caa955522aa35544aa855502a9f553caa7554e2a9b5534aa6554c2a97552caa5554a2a935524aa455482a8f551caa355462a8b5514aa255442a87550caa155422a835504aa055402a7f54fca9f553e2a7b54f4a9e553c2a7754eca9d553a2a7354e4a9c55382a6f54dca9b55362a6b))) else (if page < 94 then (if page < 92 then 0x55d6aba9574aae855ceab995722ae355c4ab855702adf55bcab7556e2adb55b4ab6556c2ad755acab5556a2ad355a4ab455682acf559cab355662acb5594ab255642ac7558cab155622ac35584ab055602abf557caaf555e2abb5574aae555c2ab7556caad555a2ab35564aac55582aaf555caab55562aab else (if page < 93 then 0x565aacb1595ab2a5652aca1593ab26564aac91591ab225642ac8158fab1e563aac7158d2b195630ac5d58b2b155628ac4d5892b115620ac3d5872b0d5618ac2d5852b095610ac1d5832b055608ac0d5812b015600abfd57f2afd55f6abe957caaf855eeabd957aaaf455e6abc9578aaf055deabb9576aaec else 0x56daadb15b5ab6a56d2ada15b3ab6656caad915b1ab6256c2ad815afab5e56baad715adab5a56b2ad615abab5656aaad515a9ab5256a2ad415a7ab4e569aad315a5ab4a5692ad215a3ab46568aad115a1ab425682ad0159fab3e567aacf159dab3a5672ace159bab36566aacd1599ab325662acc1597ab2e)) else (if page < 96 then (if page < 95 then 0x575aaeb15d5abaa5752aea15d3aba6574aae915d1aba25742ae815cfab9e573aae715cdab9a5732ae615cbab96572aae515c9ab925722ae415c7ab8e571aae315c5ab8a5712ae215c3ab86570aae115c1ab825702ae015bfab7e56faadf15bdab7a56f2ade15bbab7656eaadd15b9ab7256e2adc15b7ab6e else 0x57daafb15f5abea57d2afa15f3abe657caaf915f1abe257c2af815efabde57baaf715edabda57b2af615ebabd657aaaf515e9abd257a2af415e7abce579aaf315e5abca5792af215e3abc6578aaf115e1abc25782af015dfabbe577aaef15ddabba5772aee15dbabb6576aaed15d9abb25762aec15d7abae) else (if page < 97 then 0x585ab0b1615ac2a5852b0a1613ac26584ab091611ac225842b08160fac1e583ab07160dac1a5832b06160bac16582ab051609ac125822b041607ac0e581ab031605ac0a5812b021603ac06580ab011601ac025802b0015ffabfe57faaff15fdabfa57f2afe15fbabf657eaafd15f9abf257e2afc15f7abee else 0x58dab1b1635ac6a58d2b1a1633ac6658cab191631ac6258c2b18162fac5e58bab17162dac5a58b2b16162bac5658aab151629ac5258a2b141627ac4e589ab131625ac4a5892b121623ac46588ab111621ac425882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0c1617ac2e)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x595ab2b1655acaa5952b2a1653aca6594ab291651aca25942b28164fac9e593ab27164dac9a5932b26164bac96592ab251649ac925922b241647ac8e591ab231645ac8a5912b221643ac86590ab211641ac825902b20163fac7e58fab1f163dac7a58f2b1e163bac7658eab1d1639ac7258e2b1c1637ac6e else (if page < 100 then 0x59dab3b1675acea59d2b3a1673ace659cab391671ace259c2b38166facde59bab37166dacda59b2b36166bacd659aab351669acd259a2b341667acce599ab331665acca5992b321663acc6598ab311661acc25982b30165facbe597ab2f165dacba5972b2e165bacb6596ab2d1659acb25962b2c1657acae else 0x5a5cb4b1695ad2a5a52b4a1693ad265a4ab491691ad225a42b48168fad1e5a3ab47168dad1a5a32b46168bad165a2ab451689ad125a22b441687ad0e5a1ab431685ad0a5a12b421683ad065a0ab411681ad025a02b40167facfe59fab3f167dacfa59f2b3e167bacf659eab3d1679acf259e2b3c1677acee)) else (if page < 103 then (if page < 102 then 0x5ae0b5bd6b72d6d5ad8b5ad6b52d695ad0b59d6b32d655ac8b58d6b12d615ac0b57d6af2d5d5ab6b5696acad585aaeb5596aaad545aa6b5496a8ad505a9eb5356a62d4b5a94b5256a42d475a8cb5156a22d435a84b5056a02d3f5a7cb4f569e2d3b5a74b4e569c2d375a6cb4d569a2d335a64b4c56982d2f else 0x5b8cb7156e22dc25b82b7016dfadbe5b7ab6f16ddadba5b72b6e16dbadb65b6ab6d16d9adb15b60b6bd6d72dad5b58b6a56d42da75b4cb6916d1ada25b42b6816cead9a5b32b65d6caad945b26b6496c7ad8d5b18b62d6c3ad845b06b5fd6bf2d7d5af8b5ed6bd2d795af0b5dd6bb2d755ae8b5cd6b92d71) else (if page < 104 then 0x5c10b81d7032e055c08b80d7012e015c00b7fd6ff2dfd5bf8b7ed6fd2df95bf0b7dd6fb2df55be8b7cd6f92df15be0b7bd6f72ded5bd8b7ad6f52de95bd0b79d6f32de55bc8b78d6f12de15bc0b77d6ee2ddb5bb4b7656ec2dd75bacb7556ea2dd35ba4b7456e82dcf5b9cb7356e62dcb5b94b7256e42dc7 else 0x5c90b91d7232e455c88b90d7212e415c80b8fd71f2e3d5c78b8ed71d2e395c70b8dd71b2e355c68b8cd7192e315c60b8bd7172e2d5c58b8ad7152e295c50b89d7132e255c48b88d7112e215c40b87d70f2e1d5c38b86d70d2e195c30b85d70b2e155c28b84d7092e115c20b83d7072e0d5c18b82d7052e09))) else (if page < 109 then (if page < 107 then (if page < 106 then 0x5d10ba1d7432e855d08ba0d7412e815d00b9fd73f2e7d5cf8b9ed73d2e795cf0b9dd73b2e755ce8b9cd7392e715ce0b9bd7372e6d5cd8b9ad7352e695cd0b99d7332e655cc8b98d7312e615cc0b97d72f2e5d5cb8b96d72d2e595cb0b95d72b2e555ca8b94d7292e515ca0b93d7272e4d5c98b92d7252e49 else 0x5d90bb1d7632ec55d88bb0d7612ec15d80bafd75f2ebd5d78baed75d2eb95d70badd75b2eb55d68bacd7592eb15d60babd7572ead5d58baad7552ea95d50ba9d7532ea55d48ba8d7512ea15d40ba7d74f2e9d5d38ba6d74d2e995d30ba5d74b2e955d28ba4d7492e915d20ba3d7472e8d5d18ba2d7452e89) else (if page < 108 then 0x5e12bc21783af065e0abc11781af025e02bc0177faefe5dfabbf177daefa5df2bbe177baef65deabbd1779aef25de2bbc1777aeee5ddabbb1775aeea5dd2bba1773aee65dcabb8d7712ee15dc0bb7d76f2edd5db8bb6d76d2ed95db0bb5d76b2ed55da8bb4d7692ed15da0bb3d7672ecd5d98bb2d7652ec9 else 0x5e92bd217a3af465e8abd117a1af425e82bd0179faf3e5e7abcf179daf3a5e72bce179baf365e6abcd1799af325e62bcc1797af2e5e5abcb1795af2a5e52bca1793af265e4abc91791af225e42bc8178faf1e5e3abc7178daf1a5e32bc6178baf165e2abc51789af125e22bc41787af0e5e1abc31785af0a)) else (if page < 111 then (if page < 110 then 0x6e78cf5d988371e674cc7e99e4333c6960c769952b44363e0e819be8b82665d2d3ad90130a274ace6c5c6e399568fcd4e58bf36826ddeca35af4b03d70b6d109b34326b6672e3257e02f755ee8bdcd7b7af6d5ed8bdad7b52f695ed0bd9d7b32f655ec6bd897b02f5f5ebabd717ad2f555ea6bd3d7a5af4a else 0x7106de4dc503685729cd12daacb5ae6d4ee37d9f7383a6a8acc19c4333e47388c4f586036e7730ac311a18b49c7402cd19cf2b7fa6ba2cfd5d1436a46576ccd5ca5b21d6edabff17f7375261dec0b983a343b6840c70d97fb44e6f3ecc89c02ba35718ede71cc8b3cd73f0e6b9846398f63f2e3d194fb596) else (if page < 112 then 0x7136cfe9cbd33af70e4d875bb8b9f36666cc399a4b0fa61accfcdbf3383f664cd5b9879334465e2c699889315c6e16e735b9833b16020def9bac39cb69d0da8d8bdb81d6366bfc5981b0157052de9db7eb82b69f2dd79b8ab7976d72e441becb7836e9ce891bf1b6976520d0d5c3d38206fd4da31ba9b8de else 0xccfdb75b3946108ce31a09b5f76742cd71903313f)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12251 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-12251)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 64, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg112 : ∀ i : Fin 11, wantedMask (7168+i.val)=outRhs (7168+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7179) : wantedMask i=outRhs i := by
  by_cases he0_56 : i<3584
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
  · by_cases he56_84 : i<5376
    · by_cases he56_70 : i<4480
      · by_cases he56_63 : i<4032
        · by_cases he56_59 : i<3776
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases he57_58 : i<3712
              · have h := outPg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
        · by_cases he63_66 : i<4224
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
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_77 : i<4928
        · by_cases he70_73 : i<4672
          · by_cases he70_71 : i<4544
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases he71_72 : i<4608
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
          · by_cases he73_75 : i<4800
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
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
        · by_cases he77_80 : i<5120
          · by_cases he77_78 : i<4992
            · have h := outPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases he78_79 : i<5056
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
    · by_cases he84_98 : i<6272
      · by_cases he84_91 : i<5824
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
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_94 : i<6016
          · by_cases he91_92 : i<5888
            · have h := outPg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
      · by_cases he98_105 : i<6720
        · by_cases he98_101 : i<6464
          · by_cases he98_99 : i<6336
            · have h := outPg98 ⟨i-6272,by omega⟩
              rw [show 6272+(i-6272)=i by omega] at h
              exact h
            · by_cases he99_100 : i<6400
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := outPg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1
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
