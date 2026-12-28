import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 36).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3440cf03380cd03200c603140c402d40b202c40af02b80ac029c0a2028409f026809502500930248091024008a02240880218062018405e017405c0164054013004b0128049012004701180450110043010804100fc03e00f403c00ec02c00ac0280094024006c01a00640180058014 else 0x57c15d05641570548151053c14e0534149051c13c04d813304c813104c012f04b812d04b012b049c1260494124048811c046c113043410c042c10a0424108041c104040c102040410003e80f903e00f703d40f403cc0f203bc0ee03a00e6038c0dc03680d903600d703580d503500d2) else (if page < 3 then 0x83020b082420808081ff07f01fb07e41f607d41f307c81ef07b81ed07ac1ea07841cb07281c907201c707181c407081c107001bf06f81bd06c41aa06981a506901a3068419e067419b0668198065c19606541940648191064018e063418c062c1850610183060417d05f016c05ac161 else (if page < 4 then 0xb402cf0b002be0af02ba0ad82b50ad02b30ab02ab0aa82a90aa02a20a842a00a7c29e0a742970a582950a502930a3c28c0a2427909d827109b426c09ac2670998265098425f096825909602570958250093824908fc23d08ec23a08e023708cc23208c022f08602170858215084420e else 0xf083c10f003be0ef03b90ed43ac0ea83a90e7839d0e683990e5838b0e243880e1c3860de03750dc83700db436a0d9c3660d903620d8035f0d783510d3c34d0d0033f0cf833d0cd83350cd03300ca43270c943240c5c3160c543140c4c3060b842df0b742d90b5c2d60b502d30b482d1))) else (if page < 8 then (if page < 6 then 0x120c47e11f447c11ec47a11e447811d847511d047311c846b11a8468119c4611168458114844e113444c112c44a1124448111044210f443b10e843910e043610d043210c042f10b442c10ac420107841c106c416103440c102c40a10244080fec3d80f5c3d60f4c3d20f3c3ce0f343cc else (if page < 7 then 0x143c50e143450c142c50a1424508141c506141450313f04fa13dc4f113b84ed13b04eb13a84e913a04e713984e4138c4e213744d413344cc132c4c913044c012f84bd12f04bb12e84b912e04b512d04b312c84b012b84ac12ac4a1127049a1258494124c490123c48e12244881214484 else 0x16d45b416cc5b216c45ac16ac5aa16a45a816545931644590163c58d16305891614584160c582160457f15f857d15ec57915e057715d856d15b056b15a4568159c56615905631588561158055f157855d153854d1518541150053f14f853d14f053b14e853914e053714685141444510)) else (if page < 9 then 0x195865519506531948651193064b19286491920646190c64218f863318c863118c062f18b862918a062718986251860615184860d1824606181460118005ff17f85fd17f05fb17e85f917e05f317c85ee17b45ec17a85e917905df17785d917605d717445ca17205c317085c116ec5b6 else (if page < 10 then 0x1c006fe1bec6f51bd06f21bc46f01bbc6ee1bb46e91ba06e71b986e51b8c6e11b606d41b386cc1b206c61b006bf1af86bd1af06ba1ae46b81adc6b61ad06b21ac46ab1aa069a1a646981a546941a4868e1a246841a0c68219f067419c467019a866919a06661994663198065f197465a else 0x1e187851e107821e0077f1de47781ddc7741dcc76e1da07611d8075f1d787591d5c7561d547541d3874c1d287481d187431d047401cf473c1cec7381cd472e1ca87281c9c7251c907211c7c71e1c7071b1c647181c5c7161c547141c4c7121c4470f1c3870c1c2c70a1c247081c1c706)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x1fcc7f21fc47f01fb87ed1fb07eb1f987e51f907e21f847e01f707db1f687d91f607d71f587d51f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c41f0c7be1ef47bc1eec7ba1ee47b41eb87ad1ea47a71e787971e587951e507931e447901e3c78e1e2c78a1e24788 else 0x22d88ac22ac8aa22a48a82264893223888b22288872214883220888121d487421cc87221c487021bc8622180858215c8562150853214484f2128847211883620d483420ac82a20a4828209c82620948222084820207c818205c816203880d201c80620047fd1fec7fa1fe07f71fd87f4) else (if page < 14 then 0x2590961257495b256495725589542548951254094f253894d24f893d24e092e24b492c24ac92a247891d247091b24689192460917245891524509132448911243490b241c90323e88ed23b08eb23a88e923a08e423688d923608d4234c8d223448ce23348cc232c8be22f08bb22e88b7 else (if page < 15 then 0x2820a0728189ff27e49f827c89f127bc9ed27b09e927949e4278c9e227849e0277c9de27749dc276c9d927609d727589d527509d0273c9ce26f49b926d49b126c09ab26a89a926949a0267c99e267499c266c99a265097d25f097b25dc97325c897125c096f25b896d25b096b259c966 else 0x29e0a7729d8a7329c8a7129c0a6f29b8a6d29b0a6b29a8a6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592960a532944a50293ca4d2920a472914a442900a3e28f0a3a28dca3428cca3228c4a3028bca2e28b0a2b28a8a2928a0a272858a112840a0f2838a0d2830a0a))) else (if page < 19 then (if page < 17 then 0x33b0ce93390cd432acc9731ecc6f319cc65318cc61317cc5b3144c4730fcc352f9cbdd2f0cbad2e74b932decb712cb4b262c88b212c78b1d2c6cb162c4cb0e2c24af62ba8adf2b30ac32aecab12a9ca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca8229fca7e29f4a7c29eca79 else (if page < 18 then 0x3bbceec3b9ced53b30ec23ac0ea43a6ce993a58e933a3ce8639ece7439a4e603954e4a38cce193838dfd37c8dd83744dcd3730dc93720dc6370cdc036ecdb63698da13668d8f35c0d693594d64358cd613580d5e355cd523534d4734f4d3834c4d26344cd0133e8cf633d4cf233c4cef else 0x4111043410903f40e503040b902440750194061017405901540510124004ffa3fd8ff53fd0ff23fc4fef3fb0fe93f50fd03f3cfcc3f2cfc93f18fc33ef8faf3e90fa33e80f9f3e64f963e40f6c3d84f403ce4f353cd0f333cc4f303cb8f2b3ca0f233c78f193bf4ef93be0ef53bd0ef2)) else (if page < 20 then 0x44d513344b5128449911b446510f443910c441910143fd0f743d50f443b90e943a10e743890de43710da43450cf43350c843150c343050bd42f10ba42e10b642d10b342c10ae42b50ab42a90a9429d0a642950a242850a0420506d41ad05b416105741590544149050413d04e413504b else (if page < 21 then 0x4919244490d24148ed23a48e12264891220486521448492114835208480520047f91fc47d91f047b91ec47851df47751d347451cf471d1c5470d1b946dd1b546a91a9469d1a5468119b4665197463518b462518045f917d45ed17545b916c45851604579158454514f451514344ed136 else 0x4ca13224c8131f4c7931d4c613164c513124c2d30a4c253074c152ff4bf52fb4be12f64bd12ef4ba52e84b9d2e54b8d2dd4b612d64b552d44b492cb4b212c64b0d2c24b052b94ad52b14ac12a74a952a34a8529b4a5d2944a3528b4a1d28149e927649c1269499525f4961257495524e))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x50d943450cd43250c543050bd42e50b542c50ad425508141e506d41a5065418505d410503d40d503140b50294085019405500940150013ff4ff93fc4fed3fa4fe53a84e9139d4e5d3924e353854e0937f4ded3734dbd3664d8d35c4d613524d293444cf53394ce13374cc132e4cb132a else 0x5251492524148e522d489521d48652154835209481520147951e147751d947551d147351c947151c146f51b946d51b146b51a9469519d46651954635189461518145f517945d517145b516945951614575159455513544c512d44a5125448511d44651114435109441510143f50f1437) else (if page < 25 then 0x540950153fd4fe53f54fc53ed4fa53dd4f553d14f353c54f053bd4ea53a54e8539d4e653954e4537d4de53754dc536d4d953614d753254c753194c453054c052e94b952e14b752d94b552d14b352c94b152c14af52b94ad52ad4a9529d4a452894a1528149f527949d526d498525d496 else (if page < 26 then 0x563958d562d58a561158055f957b55d957355c957055b9569559d565556d552553554a551d54654f953a54d953454cd53254c553054b952d54b152b54a9529549d52654955235489521548151f547951d547151b5469519546151754595155451513544150f543950b54255055411503 else 0x59f167859d967559d167159c166c59a56685991661595164c5929649591163f58e963758d562c5885620587d61e58756185855610582960758155f557c95f157ad5e857895d957615d657495c4570d5c157015bf56f55ba56e15b756c95ae56a15a6567d59e567559a5661597564958f))) else (if page < 30 then (if page < 28 then 0x5ec17a65e957a45e8d7a25e7d79e5e7179b5e557925e3178b5e297845dcd7705dad7625d8575d5d597555d517525d3d74e5d3574c5d217465ce97345cb97235c4d7075c116e85b956da5b5d6cf5b216c35b016b95add6b55acd6b25ab16aa5aa56a85a9d69f5a6d6975a316875a0967f else (if page < 29 then 0x61ad86a61a5866618985e6175852614584e6129841610183f60d5831609d8266091821608181e607181b6065818605d815604d80a601980360098005ffd7fd5fe57f85fdd7f45fcd7f25fc57e95fa17e75f997e45f897e15f7d7db5f657d55f497bf5ef97bb5ee57b85edd7b65ed17b2 else 0x657595c65699576559953654994f653994d6525948651d946651593d64f193b64e993564bd92e649991e64719166455914644990c642d90a641d906641190163ed8fa63d98f063a98e763918e263818df635d8d3633d8cc63258c363018ac62ad8a462658866215884620d881620187a)) else (if page < 31 then 0x69a9a5c696da546949a4e6909a3d68e1a3668c1a2e6899a0c6819a036809a0167ed9fa67e59f667d59f167c19eb67819ca67119c266f59bb66dd9b666b19a766999a5667599c665d994664998f663598c662d98a66259886619985660d98165f597665c997065bd96a6599963657d95e else (if page < 32 then 0x6d0db416d01b3f6cf9b3d6cedb3a6cddb366cd1b326cc5b2f6cb5b2a6c9db266c91b236c7db1c6c6db186c51b136c49b106c39b0d6c31b0a6c15b046c01af66bc9aee6bb5ae46b79adb6b69ad46b01abf6af9aae6aadaaa6a89aa16a7da946a4da8f6a39a8069e5a7469cda6d69b1a6b else 0x711dc417101c3e70f5c3670a5c28709dc257089c217079c117031c066fedbf96fa9be66f91be36f81bdc6f65bcb6f29bc66f11bc36f09bc06ef9bbc6ecdbb16eadbaa6e99ba36e71b926e45b906e3db886e1db866e11b7f6df9b756db5b6b6da5b5a6d65b526d3db496d1db466d15b44)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x7415d037409d0073edcf973d9cf573d1cf373b1ce973a1ce37385cdb7365cd87359ccc7329cc67315cc472f1cbb72d1cb072bdcac72adca97295ca47285c9d726dc977255c947249c8d7219c84720dc8271d9c7271c1c6a71a1c667191c637181c5d7171c5b713dc4e7135c4c712dc4a else 0x77e9df977e1df777d9df077b9de7778dde27785de0777ddde7775ddc776ddda7761dd77759dd4774ddd17735dc77709db7769dda67689d9e7665d947649d91763dd8e7635d8b7625d867605d7e75e9d64755dd507521d477515d3474c1d2f74b1d2b74a9d237485d1f7465d157441d0b) else (if page < 36 then 0x7ac9eb07abdeab7a91ea07a69e8c7a25e877a15e827a05e7d79f1e7a79e5e7879dde7679c1e6a7999e657979e5d7971e58795de54794de50793de4e792de477915e447905e3d78d9e3178c1e2d7899e237889e217871e167849e10783de0b7825e08781de067815e017801dfe77f5dfb else (if page < 37 then 0x7e7df9e7e75f9c7e6df987e49f8e7e31f8a7e11f837e09f807df5f797d85f5a7d29f447d09f417d01f3f7ce5f347cc9f317cbdf2e7ca9f277c75f1b7c69f177c1df027c05efb7bddef67bd1ef37bc9eee7b71edb7b69ed97b59ed37b45ecf7b35ecb7b21ec57b05ec07afdeba7ae5eb8 else 0x81fe07a81e607881ca07081ba06d81b206b81aa065818e06081660568152051810e04280fe03480ca03080be02c80ae01c805e00e801a00380060007fbdfeb7fa1fe77f91fe37f85fe07f7dfdc7f65fd57f4dfd27f45fcf7f39fcd7f1dfc67f05fbd7ef1fae7eb5fac7ea5fa77e85fa0))) else (if page < 41 then (if page < 39 then 0x845e1168452112843e10e842e10a8422107840610083fa0fa83e20f583d20f383ca0f0839e0e683960dd83720d4834e0d283460d0833e0cc832e0c9831a0c583020bc82e60b882da0b582c60b082be0ab82a60a1828209b826a099825e0968256094824208f823a08b82220878212082 else (if page < 40 then 0x867619c866e19a865a195865218c8626187861618085fe17e85f217a85de17685d217385c616e85b2164858a160857615c856214f8532148851e146850e142850213f84fa13c84ee13a84e213684d613484ca13184be12d84ae12984a2126848a121848211f847a11d847211a8466118 else 0x8916244890a23e88f623a88e623588ca22f88ba227889621d887221b885e2158852213883a20d8832209882220388021fe87ea1f687ce1f187c21ef87ba1ed87b21e787921e287861e0873e1cb872a1c787161c287021bc86ee1b986e21b786d21b186be1ae86b61a8869a1a5869219f)) else (if page < 42 then 0x8b2a2c98b1e2c68b122c38b0a2c18b022bf8afa2bd8aea2b98ade2b58ad22b38aca2b18ac22af8aba2ad8a9e2a58a8e2a08a7e29e8a7629c8a662928a462908a3e28e8a3628c8a2e2898a222878a1a2858a0e2828a0627d89f227989e227789ce268898a25e8976258895a254893a24b else (if page < 43 then 0x8cfe33d8cee33a8cde3338cca32e8cae3298c8e3218c7a31d8c7231a8c5a3158c4e30f8c3a30d8c2e3088c1e3068c123028c063008bfe2fe8bf62fc8bee2fa8be62f78bd62f38bca2f08bba2ec8baa2e98ba22e78b962e48b8a2df8b722db8b662d88b5e2d58b4a2d18b3e2ce8b362cb else 0x23f18e9638c8e2e38a8e1e3868e163838e0637c8dee3798de236e8d7635a8d4234c8d263488d1e3458d123428d06340))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2779 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 27, refAt (2752+i.val)<9202 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2779) : refAt i<9202 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4148, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2779) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4148, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 370917058677648233 158406956214332258 391086173715761422 59604231192512169) (.w4 210197849292867298 9367140427078090 162906801743925946 130115087463292434)) (.seq (.w4 363462756420882050 142503117442847534 172795727782285174 223420777802039449) (.w4 63122582810330806 220891278417793838 129834308114124446 64107873773751762))) (.seq (.seq (.w4 35117926916886094 371058251452451994 172907938364330566 226664139725412130) (.w4 226804988886456658 111538907172903254 224974164678609466 370917058677643570)) (.seq (.w4 141659070419771818 152078755513827458 226527491214348150 158407132029852962) (.w4 134866976020039950 368523069818081034 105345843536137798 368559920571813750)))) (.seq (.seq (.seq (.w4 266772219522388665 13160323149791590 203018596705965790 83530281729495106) (.w4 6971477254146818 43285073707598562 44543421512220922 262408670186639942)) (.seq (.w4 93104817344288486 153902639297269986 137157635533869335 64107873828277486) (.w4 146585359178993218 103378207248159538 226946065639606650 303230238151870266))) (.seq (.seq (.w4 141659070419767642 81562208491866402 139264385802899602 226527491214355302) (.w4 128673804977904930 301400655102807706 64954123213054366 231031919520718966)) (.seq (.w4 262409688032678034 390902623989602642 390769514361595446 90567917470650515) (.seq (.w4 292385995461168614 311383658073886130 142504715068188938 111678008149215830) (.w4 147002795660093742 64109685460273446 261851303467229302 89344440223861226)))))) (.seq (.seq (.seq (.seq (.w4 273665070506508349 64391327840311726 292390741435030394 103937901812321122) (.w4 89302530072842430 145741677374810378 212871943076777846 226519137482899542)) (.seq (.w4 9220390770645946 224973442909671590 370917058677643570 150807277691644171) (.w4 501718832055226 1622241361993846 90568497341728542 369650305375869550))) (.seq (.seq (.w4 147000446182163606 81559889344932094 93102197412404514 3027043623701050) (.w4 226944489434714270 327718561125697338 70480664790111926 247347525515944345)) (.seq (.w4 228494367070818470 215965925962357074 261846689691703754 249743159263035514) (.seq (.w4 149674613134794018 111677183643687162 378802497322854702 150802944171645278) (.w4 3028005982906626 224970062895583390 149258349297214562 111677398241314710))))) (.seq (.seq (.seq (.w4 222447529962703446 344180453770204970 220864234310932774 63826424747593114) (.w4 113508604851588686 228212797708242446 111677183641849718 13553880836679982)) (.seq (.w4 9366423908320550 122340617671617342 292388873124253338 228212797603653170) (.w4 76353353851670390 370917058677643514 331761342078720306 633514159046914))) (.seq (.seq (.w4 59324010346648178 379218234013983050 168816947542954570 206256069888250002) (.w4 302801153830885198 389917770599435130 221882166136606582 111677183641850686)) (.seq (.w4 204566584542964014 81562212914500394 154079278203474202 128567485980937681) (.seq (.w4 86486650608750050 168790758010719758 60166291303147814 34277732440539570) (.w4 370636550016664586 116750240161665046 123499111039569302 164744554073492914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210197797701232874 302803670698366810 224974164484496674 226950519463282490) (.w4 141657549997543654 158582877830189466 116464457332891765 128424914541284782)) (.seq (.w4 213716960837832262 64954123152761246 231031919520718966 139268985571447194) (.w4 390903564516659550 228212797725154594 390945483466679862 200345898681308713))) (.seq (.seq (.w4 201049547468903954 199923608908010986 201472404174870114 258049261040637526) (.w4 226661966388865238 59578368027859246 143624468830031854 22836520623478606)) (.seq (.w4 14427476089308814 23722519843112646 40604661674476662 5699870426071470) (.w4 308712033961443486 206398615559022806 213856654623053646 208228035546519314)))) (.seq (.seq (.seq (.w4 102951459258311114 129691556231974178 64954330222495510 49616890489538354) (.w4 4714802532920146 201749502591575138 314622720592910754 262411835424838462)) (.seq (.w4 41308950487701334 119700547540653675 184124044451450718 185427243865281662) (.w4 186412376219784274 187819721039746102 188241907766072350 189227044385133578))) (.seq (.seq (.w4 190212185329832942 191197321979302874 192182458628903874 193589807743833002) (.w4 195278627540767634 201893293770609974 148418949595464854 226523947670374678)) (.seq (.w4 192042597346514274 322364944608597946 173605002775827306 70159714723633270) (.seq (.w4 167695582940432166 163607426886085458 157561985808007302 170367340512879050) (.w4 222440786709123902 59885701876061523 205553920059180770 232293639259756366)))))) (.seq (.seq (.seq (.seq (.w4 17522772956845779 291256243039699762 221033274450577074 291400085772110738) (.w4 151086042599724878 6975346061316766 165439123169936242 59606705070082214)) (.seq (.w4 211117025854302 61718471795738354 170230880734350338 192048223679221614) (.w4 133212257044989198 390199803989264790 170367722599809114 137573800685150262))) (.seq (.seq (.w4 78463948025171530 118854773924102278 38915876243181950 327714107424056046) (.w4 151085557263045438 208651334747624158 210338591076325198 226527491061787446)) (.seq (.w4 222447529748933474 122234646952321815 302808038682861686 302836140651256146) (.seq (.w4 238903117041174197 49612346339434306 384147353325216038 318421855479208394) (.w4 319126741283705066 215966316856415042 302803189646038942 111678600845002646))))) (.seq (.seq (.seq (.w4 139271064190266198 209917972055663382 226527491061787446 226986313748392802) (.w4 170085899760902557 344185453113710898 344220590121490726 285489287558797645)) (.seq (.w4 303927852743076686 119419493428954194 112242543204828966 173325082474383134) (.w4 3027112418677562 327707385661817094 208648530030172338 269591362855807039))) (.seq (.seq (.w4 63828451835323626 64811595630184210 64530112057122914 173181875603314938) (.w4 170509710084608830 389323782128999714 389389842022205194 363037481794867765)) (.seq (.w4 285216402279573542 249738954411288638 361776981811204230 141654771040192806) (.seq (.w4 303932753214643490 68049373873767506 367678653384034250 64811595630186494) (.w4 361806183308138746 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2779,5152355999797562551002149499420732),(1860,22931515587627177880102607506775310347),(1060,2576175539433595269469599416131596),(433,330778380008653471401406276623716021135501931246510138),(983,10344660322849143588691569202913455),(1460,42208100350341632417800593802546241613),(2445,68009604530217556560642112),(2026,633886962710342325438132117576),(2766,42207045647708059592481102792742920203),(2570,444692513499258904947367224298342543585190126228067809369927503397141865459400708)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 171208411003299881 222445601321975894 361806101736658614 171912192852173953) (.w4 381192307575067374 285216123092806458 232016811371341910 63967144851349950)) (.seq (.w4 151509191333189882 155726123366417554 208649569428907106 144055327306093294) (.w4 362516463683834570 303933655260015165 138567277947850050 164037533621325123))) (.seq (.seq (.w4 4718350483269670 363325407715721478 361776775634684922 169244837858836566) (.w4 303933114050485742 111118614650750034 144056039993706738 173325082474383134)) (.seq (.w4 151510149110765746 344178731285283986 144752223330872118 2756297715945494) (.w4 107746128853929186 171922745586815370 122377613719176274 367678653384034546)))) (.seq (.seq (.seq (.w4 64530112057122914 173181875603314938 262411289980638014 50600330454962386) (.w4 382000274497149378 105494397959473746 144054094421757802 173325082474383134)) (.seq (.w4 151510149110765746 81984790479307922 168111074085211367 361911272409469718) (.w4 92968692590783070 138559349716623514 41176755633720550 303933113898439426))) (.seq (.seq (.w4 111118614650750034 144056039993706738 173325082474383134 170509710038735026) (.w4 361812776242057426 133494062797361833 116219227507726786 164033088274114629)) (.seq (.w4 153479477395268242 369229622034901578 332500324281944354 70159985240646078) (.seq (.w4 64391599377681922 224970827258341586 139264368421180222 204571940294426702) (.w4 380945949181416174 164033861555398861 133490858762250298 224979022191989526)))))) (.seq (.seq (.seq (.seq (.w4 139264192290819158 4304117868857942 122381448958379158 173327492233889574) (.w4 38924955988071226 269593166776444002 144050022875074770 389220027546802354)) (.seq (.w4 300548121318559443 168119753859734802 210195512771553334 93102098520676602) (.w4 4304117868855374 122381448958379158 173327492233889574 38924955988071226))) (.seq (.seq (.w4 269593166776444002 144050022875074770 389220027546802354 294496864770756307) (.w4 380910086146690042 38924423477403118 148830024970735430 64391135733556510)) (.seq (.w4 173182768956516562 144052827439305418 170509710084613218 380953074532165174) (.seq (.w4 226388166541909501 151508727657202958 145739912134071102 170508009072952470) (.w4 298269126909038514 367678653379324518 93102098578477886 63126009111873818))))) (.seq (.seq (.seq (.w4 327714322244511938 76915114075952938 63685661352595018 64391135707994362) (.w4 222440889880881362 151509109757907770 139268448612982050 361918106037192986)) (.seq (.w4 148830025287010586 361769963774223646 367678653379317142 173328218061611454) (.w4 262411835368482026 173182103111145258 389220027547981494 202452047585387755))) (.seq (.seq (.w4 59744891658108930 171912343158327046 208368206106400486 344354653182039886) (.w4 33854171325858893 9360153255287706 164034673041015758 224980010171705270)) (.seq (.w4 210338591074621158 329261596903542994 344316754341990330 82406341363172510) (.seq (.w4 132656448368251630 372500595989744786 132512602489036449 372472747513941542) (.w4 86206150512415286 168122820554197986 331792938806083898 43558525711886038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 39477327235449974 70375187349518 5559304742043818 311809194910099754) (.w4 344318734210895762 208368150271695298 329261596903542994 81562195679711162)) (.seq (.w4 41588033112314122 38810877255946990 12316379257700737 209910249529476758) (.w4 375708179796563798 64248628509877898 375737571132774650 39478092032322369))) (.seq (.seq (.w4 5559304736276486 375703005260884266 49189103282623146 208368150323991318) (.w4 329261596903542994 81562195679711162 170505981984440418 364872887758590282)) (.seq (.w4 251964564828133626 86213078451300462 341223170952734714 349813595205730570) (.w4 70830487831834 221738688560038046 270577096506415266 262406230438513658)))) (.seq (.seq (.seq (.w4 173182103145748198 332502364526941878 81562195679711162 169239344589242466) (.w4 389220027534217966 64110120108590159 102253127632490538 105063415077605038)) (.seq (.w4 316453299937022742 166985367094500614 360222731915431250 172055962562536662) (.w4 221597354036504278 223006365214383930 45952119248723086 15129943593518146))) (.seq (.seq (.w4 70392366957666 349521721987498154 38778214178423518 208227412783334558) (.w4 204566563051083554 82687597603005582 82265745681486218 169239344589242466)) (.seq (.w4 389220027534217966 229475273188869199 64256170424731430 127019111765845622) (.seq (.w4 15102431183571542 59329125652039402 164031546313084846 218220466096249102) (.w4 262694766429671462 67909564135185950 64107873828276050 361346132105038374)))))) (.seq (.seq (.seq (.seq (.w4 273105376152982334 171912192932254378 151510320943668514 3455002879923002) (.w4 115620599224012934 127055992527195674 82690140253791861 132512764836022870)) (.seq (.w4 64107874045599598 103945662564207142 251825579578432802 21885682344330190) (.w4 271131237320688562 361348631699457034 127026718074016574 210197806341754834))) (.seq (.seq (.w4 204567224422831962 82687597438374638 153476720132163878 280388138617080098) (.w4 59883803456775610 144890315902355094 126463222819263030 115622261413058334)) (.seq (.w4 170508713486263438 280456590632619594 6264628561249981 164038989491406210) (.seq (.w4 142640307130929674 171912192989009742 224977433180938847 170509710038733010) (.w4 162454804889674894 6404335411076254 70551594933046 339811140241915918))))) (.seq (.seq (.seq (.w4 88738725401792534 128567627714856750 206261378543198830 170508009073611018) (.w4 53550796104767650 25269670098568886 44262045347153282 115619706035146215)) (.seq (.w4 64109849679275655 235533891444611138 123783578770709794 245096262287430418) (.w4 145454026024355490 262690436878106638 339821667206889914 352762936445180278))) (.seq (.seq (.w4 85930826178959306 173322037435763586 168120376882176670 262410293382287506) (.w4 153481165471946574 329260578942681186 170509710071767618 347379861553877126)) (.seq (.w4 291794601040875018 309840248754605114 224979477494703734 124316989867367714) (.seq (.w4 132512246135852862 258928436505021322 64112529584234989 262691527919346286) (.w4 168121106898289358 241147070 0 0))))))))
def a1 : List (Nat × Nat) := [(2362,68009604354540886068625472),(2446,343038525226994878786939861162637247356940),(2646,42041399451139092235199431433834938507),(2557,343030548337809736340489265220053589270540),(2669,2854842513639890046569345196998464619680972934),(2159,23295503695517407524040976602808588438288129409158),(275,4564047289325090529148177153065024),(902,20554675179797516229053257475808747443776109019208),(2199,2810221960451185138454214155923656472917057550),(889,189218100038063297044247865090445758570510),(2259,180358987059872724528179448300750328606735154675990667),(1060,7068237590003429368977580186075219532536180834236942531275144958864252957),(2468,23112682186379853475526666783929797312899152134256),(1839,31832527383256762859674453758147972340038993028210879984154706394281262940562333410361351)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125048718263393469 115615952051703306 170509710038864642 5982114429967551) (.w4 15555325722038838 144896243227499818 3452692241392218 125646921203650694)) (.seq (.w4 144893687741622057 21744691740482150 248894417807671726 64109849515462614) (.w4 262409421794781514 115615952051705634 140251274722480898 204567228783466658))) (.seq (.seq (.w4 308606669760172782 244535219335663177 25267385042282426 308572073868070870) (.w4 149262708689018046 262408923400176662 227086180357574866 82687597599988026)) (.seq (.w4 3450557545384226 155731234294796422 137297697484673794 115624503539076290) (.w4 113226769266157203 262407888223938194 122097135122288115 33708043667413707)))) (.seq (.seq (.seq (.w4 36099451692581286 349672724729994783 63828636667417258 262410293629360842) (.w4 221738684027441546 224972708547990334 170509710038737578 151509131153968658)) (.seq (.w4 235392333523886687 211743311582924062 128574697231030642 282960621259270162) (.w4 224972708547994206 172055241264795154 38778402977287706 82265883183091978))) (.seq (.seq (.w4 141654771040192806 151509071104908578 227085141004718906 155736178032056634) (.w4 61679388971443766 366980613849813014 367010128790755370 119568382953460105)) (.seq (.w4 355582719899800234 243554060108503974 71709484866145546 64248606966875926) (.seq (.w4 210197849341761786 170509710038733010 92960643885371722 51732964100245414) (.w4 249467705768611862 164031490449277926 107039997776038438 157989717157419998)))))) (.seq (.seq (.seq (.seq (.w4 217654414939990166 204567224422831914 33144342209173954 92961459820888746) (.w4 360229492201031590 208222284607985274 39483164247267046 493811773145090)) (.seq (.w4 44266417646798518 138842778610898766 363922008749578070 51722918917637853) (.w4 208373738065822346 35120418073941802 113230785045759423 120122734244337646))) (.seq (.seq (.w4 51725848377764010 355296795140892218 142498809688041574 227227605020515618) (.w4 33144342209173954 148833426568709862 223004728944962370 208368145978557506)) (.seq (.w4 59883803479447274 59744908495750266 49194158165135434 155732445528134422) (.w4 237751908222571246 165026591465866262 221738091553170626 33144849125808322)))) (.seq (.seq (.seq (.w4 59883803462927034 171912343158326946 146723060135041474 208649685379782374) (.w4 170508632036415310 389220027534222570 63832063063852110 299430106904071494)) (.seq (.w4 157989717157415906 127441255382460566 204567224422832170 92960643802010350) (.w4 244962554925778854 120122734244334738 51725848377764022 214277831808853562))) (.seq (.seq (.w4 366984887529973618 389636278547449766 257204565533599742 38352861827236986) (.w4 493785967821742 59744891371716610 171912343158327046 208227412783340834)) (.seq (.w4 151510320943666978 227085141004718906 232010502241720634 53551792576892882) (.seq (.w4 248613776262235066 141512036323755018 210338591074621158 157981118817141835) (.w4 148836879724512330 143493253192551806 164034673127918894 357693782353583234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 218637876559816626 345864342783465538 151511914390554402 329260557550687034) (.w4 56928783597932874 144890144373932894 143625886422733450 92968980539579386)) (.seq (.w4 210338586830114010 170509710038733010 374333310170634550 364307409019013989) (.w4 9364173410864822 70830705676206 41588419587801246 170514889746612322))) (.seq (.seq (.w4 127444438079180866 97463655040461199 314770003778669262 80995148479662598) (.w4 83389923316009298 64672284107145222 216531229352199966 122234247520127562)) (.seq (.w4 3731053146875470 148840500696259578 366139732482789942 374296171493657590) (.w4 217654414939982234 227085222559685922 311808254250654010 69318416558396222)))) (.seq (.seq (.seq (.w4 169238013349668786 344185405814678670 243552681355553167 235385405698542790) (.w4 227088568311287086 366167293003635002 153479473168066649 271132658969544458)) (.seq (.w4 633342334535422 130397305229476802 36381686624879526 121531951647490314) (.w4 210058709447420234 227227605075302230 170509710038866370 371944530961963070))) (.seq (.seq (.w4 153476166043243281 13583089867491038 33707661401325590 9360153256592294) (.w4 276482504734871570 64109312641411126 366133019446417954 210338591076326690)) (.seq (.w4 3736477877604562 357555011965620790 38784283042716098 329258886776688970) (.seq (.w4 344178692557710570 46373480574593846 34270581605860286 362193056629589002) (.w4 119563679750360146 262407884210769942 227084561189508950 204567228721731898)))))) (.seq (.seq (.seq (.seq (.w4 374302274683081454 389641784803796914 169246976643639398 22846008372962870) (.w4 211769827072990 5700153904398338 345028963161931934 148831163113603818)) (.seq (.w4 208649685378083146 204567228707311570 164031052504170602 232016661266769854) (.w4 38784283042718862 344178731283457258 135602641624738614 304769468637579502))) (.seq (.seq (.w4 133357649271687282 244533351091343066 23714964852515286 333055440273866758) (.w4 34270847601813070 366421194382315654 157981496723311606 164029656540850506)) (.seq (.w4 173320332529575870 262416937791858610 169243244474996458 227085141004718290) (.seq (.w4 155736178032056634 344180608365429838 62278234114468662 63263324286944934) (.w4 209915210230334698 357585853988149074 244819503271584357 374334542829135462))))) (.seq (.seq (.seq (.w4 238490112992150177 3731053146079802 305622195682087594 216249754429886218) (.w4 388938655726374290 173183834069735466 204572369959196982 146441980360332014)) (.seq (.w4 211602385269987331 63410895268156178 62990396295155734 25121660999500222) (.w4 127720015919514310 122234410638052598 64110931931499718 345165873831811018))) (.seq (.seq (.w4 222019987422651558 115768006799198110 210197849341759390 329262288443478842) (.w4 151510273694049778 165016253466617778 357583977051134402 24559862336133761)) (.seq (.w4 25835995669659650 341791901973938634 232017640479068754 151509071107004134) (.seq (.w4 155736177884206774 344178752939557966 345869242427616054 357582435201131666) (.w4 119985574678307989 115338119194519999 293549828712632106 0))))))))
def a2 : List (Nat × Nat) := [(1839,105324997963183801652792459431256884159126836834978270060319318033),(2192,7068240959996913437774373307562563031482770972210901309756617070282530845),(2468,2854823457162728513265366357809520948404142192),(892,191583959130743373665647666815809758062887646650261616),(1714,89728082609095465452833352070850805872),(1927,26254788502696587374268037015223320590),(275,557134678872691714982767296576),(2585,5213136402817351968127788710953024),(274,2074142186014978434541013418263136882749743116),(2601,105324998006103407018453622722772944091181238085485899654552617038),(2659,2854839788556000387058752805282981812880064608),(2768,5152326318555985624788425964585024),(2540,23386869862210073008026875939043703237040004972640),(2671,12857067680630059013755160167345724746236407129413120732954688),(2085,23386869866293461695066538807959794806049001840766)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119983182136811669 366136845115559466 375988830991229078 68901912235808714) (.w4 227087945535654482 376019278001671506 168112430972741621 354177020176175894)) (.seq (.w4 146582846662187050 164005489906355194 375709628249211626 49189103282623146) (.w4 208368150323991318 3448560578135198 204567224631890054 389636489051836626))) (.seq (.seq (.w4 329256537430239334 389220027546805482 15130682630776747 168111099500363778) (.w4 358815516149492010 262405539151947690 375984742072391402 38778403208506178)) (.seq (.w4 204567224591393934 155731234375667922 363711986126235190 316169407196499926) (.w4 170509710038734890 69176369014967634 151508727559692962 34562282638451483)))) (.seq (.seq (.seq (.w4 206396773021451498 170509881871636258 92678614997051799 137432921274523718) (.w4 64112396392139306 311670351370068722 374718693433354262 69176755756017310)) (.seq (.w4 41599058363884194 127590007337844834 169244837846518778 170509710038733010) (.w4 38777930634828086 389635398130804838 344185405814678670 115758678275566015))) (.seq (.seq (.w4 16124609984826706 36109218272707742 173323347454662822 345873186127947402) (.w4 204567224422832170 364761421430592238 165720331760248545 162492148710052626)) (.seq (.w4 142640303015657578 350513722227233334 214276101251999178 140677734826448958) (.seq (.w4 171912343345109006 375990304391505878 137574285901631818 64391135611785226) (.w4 204567224491247394 363886832916435694 389635398112449282 389219671213546786)))))) (.seq (.seq (.seq (.seq (.w4 60703099629020726 337279201203782698 329541959356056534 244818107431454070) (.w4 209917972058023894 204567224422831958 331096071917343470 171218259585083838)) (.seq (.w4 115761749015462990 344185405814678670 15973900658320535 17665413420355850) (.w4 208649668198076938 131522572687480906 98730296679402186 347697022402235002))) (.seq (.seq (.w4 342204317635510774 43417792505519442 10486345206137514 70383777153454) (.w4 59322678906652346 164029656518427622 206255919623120642 169243244476438250)) (.seq (.w4 218783098079612998 329257448094240658 49193995076573346 351391527564149994) (.w4 59321884316337853 351352241370375538 209915210230334698 23549068545824598)))) (.seq (.seq (.seq (.w4 20062370158937834 164029656540840658 64107027671622826 348547116812014250) (.w4 115766640902088450 227086231980281758 165025135536445754 151510273662326454)) (.seq (.w4 364731816288131138 171218259572368578 169246976914166090 389632920137705014) (.w4 64110120108598423 351495912621283686 143632264260691926 333486062485574314))) (.seq (.seq (.w4 257204565583533690 5559132974285890 3448560262522574 218501623210250374) (.w4 165025135764383390 146581755931862210 262410272205122370 208368206106400486)) (.seq (.w4 173182103111145258 227227605038208694 344178280463934606 41704586673072950) (.seq (.w4 60457980441068718 171912192825956998 128853187281227234 347551341424215854) (.w4 126463214050546230 208368150282314338 145738872685926222 140249157322869974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 493867590778987 35121294107945178 144752129738474882 71005771732291478) (.w4 64671077184119978 310681950591847526 329969574967711810 309978598101418090)) (.seq (.w4 208368150210611822 145738872685926222 3768977990290646 373739384806118057) (.w4 125613214252860802 145741677239019718 224972734366814070 157984073575112934))) (.seq (.seq (.w4 171912192934355594 346682827140960586 164990102579907170 209915210526559718) (.w4 311105039125250146 224974164594725194 170509710038737126 367294284090511926)) (.seq (.w4 122660900927376981 125053159319736914 157978322794654510 217659569084897530) (.w4 170509710038733010 139263273178960202 213032755046599 145601193129087762)))) (.seq (.seq (.seq (.w4 36807408131709574 35123510269781490 164031507760481666 171914490909102674) (.w4 93100702612658990 224980297890074582 208649681135280746 204567224422831950)) (.seq (.w4 139263273178960622 155726144820422854 332502364351572070 310021380527297226) (.w4 164032396780446541 209918242548028074 204567228783204514 125221672169706222))) (.seq (.seq (.w4 329964047331567545 168121106898289358 36806673738441282 371486704578134474) (.w4 345165229567841086 3734085372553414 170509710018551074 145734852600469818)) (.seq (.w4 139269891894480086 389220027546806374 347137293734412395 217658426663703318) (.seq (.w4 173324983837201178 157978322611410614 271282072433499327 348538337839746874) (.w4 360646482050879042 16122343299688094 221879417251762770 173328299462300042)))))) (.seq (.seq (.seq (.seq (.w4 312229985743872634 139259858704469330 38784282815565014 173182103111143754) (.w4 227227605038208694 344185405814678670 62418912239980875 36381690916837514)) (.seq (.w4 15658230112524114 221874568108376082 50736987971323618 295483392782706162) (.w4 38778308477004202 249462204041334806 208646859373484994 49192229879355218))) (.seq (.seq (.w4 78463862354940694 138563137599244070 226378752144647782 224970818668137578) (.w4 151509109757907770 60031283188832298 164037529201868806 206262241871604142)) (.seq (.w4 173184345248567370 171912343319811766 151506408339613374 375319327219585774) (.seq (.w4 61855743245354725 165016253466614390 148831163448108226 138557558592969666) (.w4 348969157419274314 151510320943798522 329260557550687034 169241582204953834))))) (.seq (.seq (.seq (.w4 217662403794113282 256919633136232039 91975687620077702 64952324486401134) (.w4 71567209771370270 81982226343074546 68611559348049962 337563004087868147)) (.seq (.w4 34414669004998626 59609612951949294 494413033177794 62418989539328006) (.w4 146723068653277974 210057107508369186 221736192915085142 170509710038866086))) (.seq (.seq (.w4 36804401602695070 135609212918274498 105486387869326402 63263436058596114) (.w4 25121665352402654 353748682789159606 165016253466617990 68616606052852930)) (.seq (.w4 140670652528527206 151510320943799586 332502364526940986 217655690584721690) (.seq (.w4 204567228783466654 329443153920332526 61714314262284017 143627702980248390) (.w4 355013078428491646 61751130754190534 0 0))))))))
def a3 : List (Nat × Nat) := [(2463,40047760296413035930503867979468521568),(1106,68009604354573872558309440),(275,42205585329074899532097263792111853599),(2457,4868360204704469385040519850688576),(2593,12907278351808525810280061264166094369194212602796117556846623),(2340,39050636423471228266706109020517236800),(438,37185381863384285919422820124951110665307508020125175509642426262480971366131668799858353176387567638)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92404462644037337 210197849195349870 221879584778164058 170509710038866086) (.w4 61755653334044626 261983481190482573 59603969175520222 17944697654804502)) (.seq (.w4 345017959151371946 164029652224253198 208649685379389158 148831163294357326) (.w4 165683855792735606 60027238504532278 30190164789889506 166995580548221114))) (.seq (.seq (.w4 258472087660072946 358258110942349838 64109613253331498 66923495673366234) (.w4 49188398705347502 138841777997812498 210058709473496930 173182103149418326)) (.seq (.w4 81983901473249590 221876110118950954 170509710038866086 127440435027709906) (.w4 118863740739101838 337560822291703446 141374017603308098 345587810352072986)))) (.seq (.seq (.seq (.w4 110973465998724206 165721658954157130 143482919530205866 209910610330063634) (.w4 142500987052300118 5699874776745342 204567228729468494 111996325410837230)) (.seq (.w4 129971635311940233 107876893416692538 171770793991677778 63544777891448238) (.w4 47922469951440646 51299538249254394 70375187350358 5559304742047762))) (.seq (.seq (.w4 3589607285794042 61723690275636606 205973662942957094 208368206107711210) (.w4 329259977735477074 155728532815291626 222020159099179722 148831163289113406)) (.seq (.w4 171212358259254418 53798789703214646 49189356373869610 232010995903568514) (.seq (.w4 171211632216706922 122234647093486971 119285082619054182 105203899078218514) (.w4 140387575281291286 5279543508668982 153474417941227086 25122137740738582)))))) (.seq (.seq (.seq (.seq (.w4 36810139927249606 210197849313445282 311806407401345234 173324992427006114) (.w4 25830532504819382 78428592970863186 226386547308039834 81986164820084838)) (.seq (.w4 283238333629896995 105203315013396118 168112031809606198 86065447667574410) (.w4 331089977229124986 329400633462294234 345867667091953830 151510200733472810))) (.seq (.seq (.w4 329262284095821494 169241582204953834 345909440057905922 61864998899877605) (.w4 355011424649678890 168119908616704522 355576101434763162 227227089678960550)) (.seq (.w4 71716399848555894 84093305804622382 118861607216940854 164040196458488422) (.w4 63685661352599786 64248628464519350 170509710038735098 345303656291176522)))) (.seq (.seq (.seq (.w4 262407548998061274 24417969285138775 306317031250265846 341781765759763478) (.w4 232008316105069138 345304433600827234 208651334561112298 332502364511213394)) (.seq (.w4 171212319427463450 64389795449611878 63685661352593186 170509710038735098) (.w4 111862996922994898 33004768585909165 210338590912489426 96337823923085547))) (.seq (.seq (.w4 228637423671249582 296468576811427522 92401254326013898 81986001653402542) (.w4 218783098083545878 88879351107623846 95210854404524738 232006859863164726)) (.seq (.w4 151513361864135050 168112890552977650 212938241906755 49194046698488786) (.seq (.w4 923390394408207 153479189606367982 144470603195419434 140389890548108350) (.w4 105204092408107794 63269487660177474 81986521403169218 49195352328443966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131100361362445078 64954330222495510 157982961056024370 64389860079903046) (.w4 204567224491247394 171744067529806034 261709363327477422 136594844374734886)) (.seq (.w4 138559349497079770 375140905828683846 348963848839040946 218360752428615962) (.w4 118856457722730566 262415194205397606 68048970209109606 72552135959711558))) (.seq (.seq (.w4 224970818668138126 151509109757907770 344185405609152646 61854128337496487) (.w4 238340484899735010 210197849313445638 245660569651026551 286620109253708874)) (.seq (.w4 111116870746444390 117448391177340710 64953256480671510 212937062582066) (.w4 49194046698363018 31181950373764363 372607184097706010 34136823182070546)))) (.seq (.seq (.seq (.w4 140388490201598962 164032753490536026 249041662375040970 25831696720529886) (.w4 245942495488315402 224970835848530346 118859786419376810 238343165246642534)) (.seq (.w4 41599376352678482 171912343221244038 171211907041928894 345870385888300358) (.w4 173182103263192206 389214688903632566 62284405848647222 142365454925365918))) (.seq (.seq (.w4 353185857399757646 138566595201014118 331089977229122166 111820476464966054) (.w4 171914490711442806 206258797476258406 170509710038733010 155728532993287310)) (.seq (.w4 389220027548635850 356988070905488998 141374339725600970 94376126719559962) (.seq (.w4 91833773328632326 111254940962720454 100000657811246162 171777292297768818) (.w4 21187569871952670 86213112629760614 143482932518259682 221029829788900318)))))) (.seq (.seq (.seq (.seq (.w4 44407146548501774 17944753509041658 778473580070570 6272982271983622) (.w4 3589606969639074 367399755600823454 69324171776820606 206397812602114002)) (.seq (.w4 151510273697584914 332502364527072058 169241582204948402 173322497166611202) (.w4 344178731316356798 119278729031953206 63265922844664990 775978241427154))) (.seq (.seq (.w4 71006416046981834 66641294872749222 210058709467860186 222020154677860182) (.w4 50741068095492926 232010785437192962 297450638110402695 171781247941418862)) (.seq (.w4 63406660270887702 61856001038157574 774243075696206 24981670977667090) (.w4 337569034377691598 365007218016191198 331089977252316182 210058709552923242)))) (.seq (.seq (.seq (.w4 329262288373094230 169241582204953834 221738684241875714 204572588857301158) (.w4 21791004375585518 18511663684976873 234687246160036338 63544537262134034)) (.seq (.w4 43559715090662018 51299022833518074 774071250394382 5986473593602054) (.w4 353180896684212402 345018062249198750 164034084716743826 359102913669572578))) (.seq (.seq (.w4 206257075113758674 173183838314239762 222020159186866098 119983182221873982) (.w4 171912343441051490 151506408339613382 264351147344990978 36099777851754218)) (.seq (.w4 349945704129824418 95219543198733074 64957774840139130 122234513766681454) (.seq (.w4 65515484923628814 216104369787178234 164040243808377638 68620187962378846) (.w4 206258797259065190 115797053697365838 0 0))))))))
def a4 : List (Nat × Nat) := [(2457,594282251550838547975760314432),(2479,594279228461337095928533286976),(154,628946083808103713959404175424),(2551,1563325062381372414379038732636663559677029182822593183816),(822,2907708455219511766606304317617054068647799067753643640784311950794083094544389518107212422837185580960676678837020140415229177542803460)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 227227605069925593 138559719035834290 347839374905251786 329266012128740726) (.w4 170508692111296794 21754900713645250 332497068942894782 218682750584689354)) (.seq (.w4 64394382721227557 227087945748916018 138559718821796154 19640969437947463) (.w4 211116999115262 261984455973215898 208649668165961026 305441876847433550))) (.seq (.seq (.w4 372606071779822898 214277054492643386 171772043908913099 333196499892901834) (.w4 93249106714362882 221879580474681262 119984951719303334 349245323702118046)) (.seq (.w4 331089564964562062 148830682221053086 21754900713642054 332497068942894782) (.w4 389220027548635850 351076646500607647 347975405133827218 144749230764921514)))) (.seq (.seq (.seq (.w4 3588980209418246 25835944257463886 165021377466926238 349245323702118366) (.w4 173318880593776482 262410272188343998 173182103147583210 227227605038208694)) (.seq (.w4 155728532993287310 171254217008943818 262411912819713621 296362216082049306) (.w4 145453377537512209 355018331092884230 91833773219850362 64107899639892146))) (.seq (.seq (.w4 363739768947543010 144892893160217594 93099963898990066 145740603628133666) (.w4 173186522604571862 126459275612985014 346711808637473162 363778303421122842)) (.seq (.w4 72138569307852197 68620127977672006 145736171097884518 113367906101038966) (.seq (.w4 81983214380681063 283238333629900139 262408214890751638 347452316620495158) (.w4 20055811555663193 164030313816859422 309699292342821663 309731487223843098)))))) (.seq (.seq (.seq (.seq (.w4 122944742474582209 309696492024306682 139262246757539106 141240692380899370) (.w4 251991463091836934 214922673193906 20064745348207382 363741074537775822)) (.seq (.w4 208649681135278530 115622776809527126 217655815200247670 346711808637473162) (.w4 168112963646064922 204567224557707874 206396150512030446 316318317818844959))) (.seq (.seq (.w4 63825552736587034 125615821383864914 168117284356302770 157979864484487778) (.w4 311104077360467094 227086236275251242 139263273178958106 204567224588378342)) (.seq (.w4 337811799806644974 24418450321245930 140810062700810506 78324344384858130) (.seq (.w4 122234247465338670 145737983678680446 270713241559601746 245096262278779666) (.w4 635150506854050 24418708019675142 122234432425365546 144752134092556062))))) (.seq (.seq (.seq (.w4 151510320943664718 222020154808143918 146442392517152902 229342739169578575) (.w4 115620294366927226 103796202031978871 316317656390373990 139264192242582914)) (.seq (.w4 162487673202614942 148830003611108374 64109655204008502 105486387770756478) (.w4 331091940157887254 142640307130927726 345169266764491070 139268787983951490))) (.seq (.seq (.w4 155728532843072726 332502364526942522 151509109757907770 389217532333724362) (.w4 5704221232506423 40185434155983246 311390285403460010 146438857766021966)) (.seq (.w4 3030780217984082 322781573561913638 204568852224481458 26248195768553954) (.seq (.w4 15551541860182278 492639211683998 40604013078708226 208372033050313862) (.w4 4715962174084906 213298059719776043 244672757161698771 159112279850945090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 249741007718525766 64389469045196938 280285938745673494 161502635392969506) (.w4 147704275353674126 141654771039932774 213294095512704878 41166903101430058)) (.seq (.w4 322786143272374762 204568852224481458 63271535414579682 255480811495687402) (.w4 116603425081461614 107183372296462066 159951327709440690 140678920232572846))) (.seq (.seq (.w4 64671068543588206 232151415646399102 161360244128815562 204568727820895314) (.w4 302238672044102118 40885874660649715 159668070271752750 383166344099991910)) (.seq (.w4 232288768766973778 383197920810439142 383162671826805189 261846952632588438) (.w4 386680538141360402 50596383538220958 64671476565477370 232151415646399102)))) (.seq (.seq (.seq (.w4 161360244128815562 204568727820895314 302238672044102118 386969499160193779) (.w4 231560162899726290 102952344012918506 64394670415351158 63828009452768654)) (.seq (.w4 107183372241542942 159254662202986854 262409928365648630 213434910312175470) (.w4 89017717875218770 382737573207541650 232294309229432682 38918839854104662))) (.seq (.seq (.w4 386821494316802446 226521907600106454 159221093938304694 388791664617005510) (.w4 9648508887174066 147711615452392182 64671592529603314 232151415646399102)) (.seq (.w4 38920356050044318 322786143272374762 204568852224481458 387215820910432738) (.seq (.w4 341930233428945682 387247731274229142 218080746322078474 128143564126099750) (.w4 386821215496374062 60423398586917262 40041625803359730 161497769020031958)))))) (.seq (.seq (.seq (.seq (.w4 59360951499691854 280994234676879729 261846952632583830 386680538142146834) (.w4 41166903098937246 322786143272374762 204568852224481458 64670956877844962)) (.seq (.w4 302245561089731198 387525528933339594 38918844262982290 41171958286066646) (.w4 161080968322683370 279161360764211494 63826416030387442 276728220826667886))) (.seq (.seq (.w4 316562242959122130 16114466184957274 20767242993336386 88458371319661990) (.w4 159112305586022646 276760565299873430 147711615452384102 89018542414047982)) (.seq (.w4 146582322873829166 154459486093257458 213012629121472230 322782617250633646) (.seq (.w4 161356786867837106 302273856416190950 370183342098948501 334045357234662118) (.w4 159956717679094606 81986499866990450 279579879560944074 38925819178067130))))) (.seq (.seq (.seq (.w4 41171958286066646 232294137430479338 44826245140620475 246924677086381174) (.w4 142640281407787438 364451466491923530 385279210337146918 129834467017562702)) (.seq (.w4 63828305769990322 122091744745424694 119286701658541470 161500505103600566) (.w4 159105240269661370 206397812602117870 226664156906461038 222445450889336762))) (.seq (.seq (.w4 141375722681341622 50600017165486362 161362443299396042 121810244052883167) (.w4 385976979323296334 63266283768064858 211042278472887118 228072017120925554)) (.seq (.w4 41166903114930106 322781513511142814 204568852224481458 225815672325116386) (.seq (.w4 275364163899951198 210760829248285434 71117502779314 25826435325303654) (.w4 256224411006739734 70302286074157646 64107873799047058 360548142))))))))
def a5 : List (Nat × Nat) := [(2105,2687546084951081430900366603554050191209316448),(2394,39050636468054298977081366851416588378),(2445,8301953656560166699072),(1482,10345705875127830210406066493647198671473896932699495532167179),(1649,33897890068054789129169898016700866572),(421,41874819882387208530908787158418694156),(729,16344968281323128225888),(2147,4868335439556712448507272950972480),(1993,190087472652981346541821993629998645181528668732080139),(1463,42207857201610635677144375389537960000),(2771,23204148692811128304961355989900271602973130096657),(2750,6281096496167231401315383941144723349028967475505782255660251849336258664045434716648288751256849421007760017682705439037461339385724939)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 382739330121928077 138845089355730238 147704077784787790 50603689214547678) (.w4 218079178754431434 213716793308682098 204568727820895314 226521907543213202)) (.seq (.w4 302236258193183202 388374850027360714 278879805360646878 210760829359952322) (.w4 64671021331061030 81988149113334398 390171286558810510 279582122492235674))) (.seq (.seq (.w4 279616645426121722 40604167739868285 156711912802680834 4856218953253514) (.w4 34418848003720614 161221233406711526 159104351344990502 236935592598607595)) (.seq (.w4 122091727565295370 247630829950274962 3178376922993134 278594714018710910) (.w4 226664156906461038 222445450889336762 161219717129377462 126314698415085862)))) (.seq (.seq (.seq (.w4 280564411788101422 41205789817768218 110842615584852485 387387167572297494) (.w4 103805745429293310 262409928528568018 210760833609045870 226523509626836910)) (.seq (.w4 70301177982552934 382737573237426806 302236258322812770 159071422806299082) (.w4 156722860925717058 161219300483209070 17522699942135759 24000588783616014))) (.seq (.seq (.w4 22879069906735010 20337617431103658 293653625191989994 75367143437831262) (.w4 279999189501021490 385554019512815006 210338582391228366 38920437634766702)) (.seq (.w4 64671476565479346 2746882970430078 161221581407457382 161497769169328422) (.seq (.w4 60165333226066402 10070180039688894 385418155852137038 25832778879929690) (.w4 211037365028193702 4292577275741266 161221581407457382 49227852332865830)))))) (.seq (.seq (.seq (.seq (.w4 159246020728789785 156715224236108582 63828585151535694 280986125794215710) (.w4 146444913726917950 2744512107185526 64672730670764134 81988149113334398)) (.seq (.w4 211043871905620366 226662615012808562 222445450889336762 161080968322684598) (.w4 385702874718441963 64678009266576414 262407562098320626 228071750833346614))) (.seq (.seq (.w4 139264192378902822 159254962972561455 322793148460895206 204568852224481458) (.w4 15668817148711394 337288667311572262 337317357695599050 238903117041174197)) (.seq (.w4 332782993319075650 9641572680927502 44266795907486146 209917971998909074) (.seq (.w4 38920884327094130 4293754111594358 161221581407457382 209950064034650406) (.w4 382315876410138409 93101115225605934 93137283000245538 253260810534853049))))) (.seq (.seq (.seq (.w4 102388470665514382 332776924600928046 156713682317025518 103937476419593774) (.w4 211183256573383106 228071750835443630 4299582368061782 161221581407457382)) (.seq (.w4 213468501243533606 159110243912588561 147704125220921590 213012629145587758) (.w4 161356718107072430 222445450996940886 161080298368602598 87753223732760623))) (.seq (.seq (.w4 122659470703270774 64677807350679442 332781730575223806 82404666680879742) (.w4 228212282163141922 383974018329808758 53551637952826346 20758828954878014)) (.seq (.w4 384007118216823766 210196367623655850 3027043754645338 387807008923128102) (.seq (.w4 41312695774421974 226521907542954086 156723049801884307 102669962778709234) (.w4 159924828618558318 9648507923832530 296890587507924690 159244616462967442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154459485947505422 38920424751568750 161221035853161430 161359780419541286) (.w4 90150089155383754 299286212887521934 217938656029510254 71853456600799570)) (.seq (.w4 81991267190771258 53551861146161014 45535773738338038 107457953735578042) (.w4 111401159106175262 236940080828057398 383583235258386198 384428892822112802))) (.seq (.seq (.w4 218079178705803090 213716793315366758 64672786584634450 4293754184084094) (.w4 81989742629818470 154467401633173366 222445451002319338 161080298368602598)) (.seq (.w4 493605589124247 273668828555052042 283236568416061534 143341752572381362) (.w4 213432131418136870 247630829950279926 147704077784777878 210338591097035098)))) (.seq (.seq (.seq (.w4 226664234217576302 204568727820895314 141375722853962214 68195321271362802) (.w4 154461895644874542 68227387450789750 278627544649378473 103805745429293825)) (.seq (.w4 156680891426607554 63831900810586826 93526819401040598 210760833607076782) (.w4 4856631105755434 322785937113682350 204568852224481458 385418155821076962))) (.seq (.seq (.w4 159115638528478554 147704077929748326 161507999726509806 332774978977732462) (.w4 126314496645994354 139262246902499118 322793264473637002 204568852224481458)) (.seq (.w4 53551637712835042 36107517357260862 284793120413126574 3170147683475698) (.seq (.w4 159108105029224222 247636671253253522 387807008923127302 64672348639397778) (.w4 154461895644875622 322782617251680118 213716788967577778 160234533388228906)))))) (.seq (.seq (.seq (.seq (.w4 211183101908816354 210197858007848814 48034677185915702 48353319794181482) (.w4 15270023968523566 256361635197288858 222301642597801506 94481917906716062)) (.seq (.w4 101826345359444294 64390542776537042 64811595603707682 71186960255615) (.w4 143623047388800342 219911493295213182 88175513327573090 76495259591712902))) (.seq (.seq (.w4 63265892819212862 222297472182587342 76915749700437406 83248185074715826) (.w4 322889318106990358 211507851501158 203299684956832178 144615592930516530)) (.seq (.w4 213569419903961214 45535357320104318 224970835848530478 379791706841843839) (.seq (.w4 379957423816251562 71986042314749 76497033598015686 254957554725093638) (.w4 168964123153466782 150945841920416658 169801710433145550 67487918642238150))))) (.seq (.seq (.seq (.w4 213573805207784006 50606721489349431 11196993954355378 774518198050330) (.w4 327707364045815810 123603041860657198 253123032215653794 112808031340929582)) (.seq (.w4 125475303020071551 168958797274880746 389215947234025062 82124016092123386) (.w4 150945841920413626 169804519354602190 213573942608073370 325034695126654242))) (.seq (.seq (.w4 42293034782368826 11757784710840322 202176186130170194 775364305001599) (.w4 70439666918102 202176181944516654 209206630800983235 28649654862812990)) (.seq (.w4 62145520393158987 11585097720988970 143485045660517218 30511368371900410) (.seq (.w4 300407087418116161 71298686978898 65236767451587158 152916360164741158) (.w4 15978088043187366 271981817140942866 271420069689624702 76532591465270570))))))))
def a6 : List (Nat × Nat) := [(1734,22931414175579159732512019754847928331),(2728,42374030931498965173537289309768614032),(2212,42374254129613075238569725323038031987),(1972,133595712046410935212859450),(1864,1013422072787435584),(2699,7834754818095525772331442617509723883365236650273316932886533),(2765,470633334276520838298790595405487957880434840416152598581746890089872328025915424),(1945,7834754827075174642456722444561400685098905362952456050548761),(79,12655630251442602883189291671976476522953254021269926797484042),(671,40213710956934833463354507640490279051),(857,866192788275018921604005126321212854375793100775916896599419411497018),(304,6930705047130337767696853923550217680942402121424920348033035),(2197,5731637264177385928951344379223734566110347298),(543,3052731891959898950269727946792513083771039284684241281417213204924345862428064020489657615446984182185596652681104323289608600386868090170010034448759304358116612385382720757623332909189204392809040133379041829641852891826939749195669508)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160093284807673981 85502368693290758 169097636506704042 287317740856608014) (.w4 88877783464217822 114352943858649646 83248507197130534 64108157240674070)) (.seq (.w4 168965175422813978 167553149111437894 157415162234081474 76534017458639166) (.w4 88175212878569817 214138619147264134 26644258123354062 26812108890513094))) (.seq (.seq (.w4 223142764563468326 143906416291947510 142361147113411014 45533737933279186) (.w4 71006351558250874 317440618493447346 63967144919638082 63826991563083406)) (.seq (.w4 64248628464518930 287317740998170874 140670656747999938 150946069482506822) (.w4 76534017458639566 341078602309764849 327713493151196122 271979609459329150)))) (.seq (.seq (.seq (.w4 117314384046135870 123641308886409282 139825235274960526 64952307316361774) (.w4 64811565510231830 70727453463611154 222437144428749754 168964123153209518)) (.seq (.w4 150945841985821586 169101274195890894 85500083720621982 120687200271798938) (.w4 317476597522961110 90989356838358661 101128602299211214 253119063893019534))) (.seq (.seq (.w4 113086401129678666 139411359356751110 91976220107938370 88736998677876330) (.w4 71567209764161334 210477193834077402 214138619142808382 63266670149439482)) (.seq (.w4 140672280172499670 142498766529170654 262411564807424382 75935680109447750) (.seq (.w4 71433013510735990 81419946349894730 213994175097671606 213574251895525570) (.w4 262407106583269278 64390890816572775 251575860439616810 143910616835365114)))))) (.seq (.seq (.seq (.seq (.w4 45398544393541950 142647140527710714 250305933152290786 71707766910682954) (.w4 216106848031934246 112803190801373930 50744602793675146 164878363718779926)) (.seq (.w4 213995034299540674 169382173737160698 169664224235033286 115901614679331482) (.w4 252240447757420414 145315835799078634 327714455114940678 379925267299506150))) (.seq (.seq (.w4 141654788285475638 63266240661229562 222438209670812374 157416270304839070) (.w4 64390113352556730 287323363020179234 167553149111440066 140670656579570246)) (.seq (.w4 252315140414443714 54677959511311929 117025212442677754 15985581638914058) (.w4 72093225783546 143625907837014650 236376911827507622 252281776975455546)))) (.seq (.seq (.seq (.w4 64248628467142038 254950764286117134 222160909316858042 160096471631339494) (.w4 63266240669880514 140672280172499670 85501707173170398 92542906759058074)) (.seq (.w4 248052922315611139 88877740499607686 242426918722930470 213998281079065214) (.w4 157382796376608718 82122809236332134 155308704059428794 256470767205685174))) (.seq (.seq (.w4 122519201605819426 329116598706571830 389217454770817018 210475003431555778) (.w4 142499316238588930 169101261392648134 213574251895788250 262407106583269278)) (.seq (.w4 45395447567846758 39486789196777054 252702953448771474 303747026778652990) (.seq (.w4 141654448973487498 52988942361493822 252271950059472042 252420324096151570) (.w4 64389589269941426 242426918749670642 50740144550906494 227088675677340694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 344465106813784062 213995695466548582 169382173737160698 169804957342699838) (.w4 140673637380068038 14394092436917470 219406271057906 207658858010447818)) (.seq (.w4 343621923108493118 256363816906982046 63265892818685966 45530121556395386) (.w4 4714987182953274 101796092757746786 14429975665642118 146301663584649650))) (.seq (.seq (.w4 245383947769029722 13019366632391018 169663781857857530 94828400538882714) (.w4 80850652965397 251150482604231302 102951820166634046 4716666572442158)) (.seq (.w4 327714107143291142 157426475032056634 141654788218884346 169382173737160698) (.w4 163467664475096838 50601915404194518 379119617422594754 142638241432539641)))) (.seq (.seq (.seq (.w4 63688380282767126 224976698433798146 4719991052248610 143910251566530822) (.w4 50600115808833990 64108719956758454 168963637814434282 271983018775910326)) (.seq (.w4 142641784646345658 62569210490856926 492591946728106 328271495151027378) (.w4 327713493151196122 233415080880186918 143910616770747938 63266670149439942))) (.seq (.seq (.w4 169664030849566074 50601915466586282 213574320614606094 74786415093287) (.w4 173187154154955614 202169490077843590 169660972949245946 236373046449345218)) (.seq (.w4 213999157206781326 262411564809130178 208784074756105067 318991518379614094) (.seq (.w4 160099379386978338 49333671704334530 222300040592557030 262411564808738994) (.w4 64108380594021927 271419369567489358 263113087716205419 236376263312347962)))))) (.seq (.seq (.seq (.seq (.w4 157418190061773674 168964123299358246 150945841985820610 169664224235033294) (.w4 262411564803625626 227369330419739159 213574307712936470 142639610538466594)) (.seq (.w4 64105928159996278 76359942459425970 140671511349890186 343647800284223326) (.w4 284225729317897521 45536627558553282 322932120876686667 327848393604138686))) (.seq (.seq (.w4 633342359307486 373447661960364034 71707917260890662 250306057810806566) (.w4 204849670226781734 222447478239073926 160093284815149230 167549910632566978)) (.seq (.w4 35115508838633374 213573878233633318 267870503762462570 114071580733672954) (.seq (.w4 65796732223163590 119558826608630458 140251330469104938 112803727648032618) (.w4 359656402039639551 377503615703783098 203021465759195646 49338975992616582))))) (.seq (.seq (.seq (.w4 378909847930340326 322228403303940098 374115844092663746 222717489978345054) (.w4 71006416111215714 157419302679416762 248057414859427758 64389589269941450)) (.seq (.w4 242426918749670642 168962284805361150 66782027806485302 143910612694142866) (.w4 63266670149439942 115901614636471002 163467664476538234 213573878233632102))) (.seq (.seq (.w4 144055553881775394 379086937125884494 140670656629117478 169100698760450042) (.w4 262411564809392858 142637614403849575 256363233024081922 45540163318522978)) (.seq (.w4 222439949004243402 52541837143901338 265923507915130362 95351908949786802) (.seq (.w4 87893690515524254 146304756094534626 121814861228739862 368103339799940350) (.w4 37648895246009814 167553157627580410 152914899742691278 2919748409270))))))))
def a7 : List (Nat × Nat) := [(2034,4908900259670857773058025900351626),(398,281377157992524860250199842012594761965075730948161591),(721,22107721380252606404109595753635523010233059344523),(1792,1732281073852322290326265405143100300961138447591902186528438332153882),(1793,796699107897385202571928219812299945728537202465842859784831080523305629232898052),(673,525610239936929914730046846874239686493040310247477899758185720472415379537434041302164537348),(2266,1397804318264912068818638395212724559221833693563288412190),(1778,28580714371497596341128147737262702597),(1874,57493532697465760979007047830889291805),(895,188590712288674338248135880591557013975337257523044460),(2441,56997437925108800708252365379973324763096316707078346435519955820360360869895),(96,849337883989540482607463410637286010083626156413999187802368738869252),(857,23204148713231559361105489530944608160647607746618),(2693,11872345063928180861840911594677818469730650571188759024938863682673418257),(2765,371628224113996298313982663489802041950242),(679,1301359627966342401017212452820347763862345720694535723116848177975798121880727073116472579653488303203866823642872684548)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 52567296639043053 48771851362043554 46523698083865622 16398835823740082) (.w4 304638171281957426 313356959417443426 140529094490524962 236652051749866046)) (.seq (.w4 224976698478762942 108440560614186874 91553466707284346 65515437645433070) (.w4 144616052346914590 142501884601767878 41453974428387710 222444854010119582))) (.seq (.seq (.w4 169382173819343554 213573663476355738 260865727608233250 9228203239474658) (.w4 16115832192181346 303220462740897922 34978309574727858 260861876251991210)) (.seq (.w4 213569308279774954 45116321914916858 251711262533854210 34978310535842594) (.w4 206677255946436954 321939446444136186 260861257566462866 70766078003870)))) (.seq (.seq (.seq (.w4 230037389739362966 4294454261389702 173187480462105754 222444853899756698) (.w4 236372440791455790 139543502540310998 213993638352586518 168966923411590154)) (.seq (.w4 148272113116060562 169804957342698854 143908967526109502 95674315874964122) (.w4 204992370561324845 236373046599551646 248336454518245458 169382173737160698))) (.seq (.seq (.w4 169804957342699838 120686921168786118 248370831473842102 119849570025676693) (.w4 210477305574132874 230043251485937554 91692932752677466 214138606362625830)) (.seq (.w4 377816158069952466 284503119915721278 204987461132552106 144056387987509626) (.seq (.w4 143910861656234162 155308987533824454 148272057299044102 210477262734170038) (.w4 248472059370179231 350409436213477826 43849651335791833 252694557626532962)))))) (.seq (.seq (.seq (.seq (.w4 144889736361874238 283660717926453266 248057625329738274 66080054082866378) (.w4 145315345928357670 112803981213112318 168962284807849906 248335578200476318)) (.seq (.w4 160093284807543166 63266240669880514 167553140448367318 262411564763779190) (.w4 325042616255945619 46515571727074354 53128404001817778 41448734410343906))) (.seq (.seq (.w4 49330420463245486 59145654289761002 206820046488280418 371621648001999958) (.w4 118294663118389706 307724483367339958 145315521973264498 251575860589301774)) (.seq (.w4 160093284807677890 49330420414091458 169660113809769194 384812632019769270) (.seq (.w4 9499954713264134 371628348382707714 3308132046668234 360822532763223014) (.w4 133247106317359813 274093854222385329 252140210628792250 123358373601151218))))) (.seq (.seq (.seq (.w4 214135707166644282 69316737247285242 120124735770004614 64390915511388270) (.w4 216106302571093014 360785355551611626 160093284807545662 26249472323817666)) (.seq (.w4 227085115077099614 168956508074346418 268746520115386294 237072301416711910) (.w4 145312987935998622 227221828434993702 163467393758204610 155308704059431826))) (.seq (.seq (.w4 169101274294978310 213572821651755674 204713497140501794 25825464419690330) (.w4 70538723764059 207665764341589194 4434019339800610 227364936473707542)) (.seq (.w4 344465106813784062 214135771605179282 169382173737160698 169804957342699838) (.seq (.w4 120725588802212550 205829923191986897 36382030517969990 34552807944290570) (.w4 266496288160843166 250723859262013830 173187480507851182 352654015994861506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163477354119767569 150945842053980346 169660796851131086 168962143173417130) (.w4 213573942564161802 71990972738348839 85646546624780866 342911325083732550)) (.seq (.w4 66785227831321150 115899806363232038 155308987542343582 222301642595832534) (.w4 213573942657489074 285910340276234023 213997868859989538 383727069460994959))) (.seq (.seq (.w4 288589794267566094 76915496363691962 64389357340404222 64248615556940166) (.w4 224969006141472790 173187480507851182 34555427949451202 378273972805245098)) (.seq (.w4 321663353051487793 61856018310696946 161929426128671322 124067296553406422) (.w4 52573910918040106 62419032672634546 492591991031270 42573096890079722)))) (.seq (.seq (.seq (.w4 384851096506795198 204995767779402714 150947491406091966 222155179836904142) (.w4 41451994288691374 352622301844410918 169664198379510674 160094053552034522)) (.seq (.w4 84911601351331834 98870875229849366 35963507314854214 165298067788730354) (.w4 142642386142037546 277186913794328222 62424594482005462 492591991031270))) (.seq (.seq (.w4 48766843277344774 380633949978569402 69034351716669122 23719255749759806) (.w4 157425641904080026 222301651100179346 160093284765604010 169801534352328454)) (.seq (.w4 213573878233629654 370779246310631207 16124572429658554 157424464953672714) (.seq (.w4 140528501827243186 64255582175430438 249041851284656162 143910616835365870) (.w4 63266670149439942 155304872972715618 314097828290828214 289848859434361897)))))) (.seq (.seq (.seq (.seq (.w4 206960783797330658 33854888615158746 774182900269506 173326581640927418) (.w4 34552808018872070 246538005484212114 145318833665544741 377114207101194170)) (.seq (.w4 282530510032929438 140674642437150402 169382173737160698 169660096680363782) (.w4 169800890094387466 62283710192261046 372751606693964162 9370753342046666))) (.seq (.seq (.w4 169801534253764602 213573878233629654 76072166742731419 232853685680801566) (.w4 330524630778585394 227086468090103658 112803212318805202 131528555868294486)) (.seq (.w4 218217094275730866 112808031340927722 206682589202451798 173327474919023578) (.seq (.w4 232850975781853659 325183349201113638 116466866670996778 252979146514173102) (.w4 148270609872260646 112812807291741362 227224199262832562 214002112218994998))))) (.seq (.seq (.seq (.w4 169382173737160698 57495638574827270 169662725178987226 352660969611792702) (.w4 148277679519765029 214139688612603738 169382173737160698 331090123292873022)) (.seq (.w4 227365808535966286 351816544803556562 145317807153552933 70766379869194) (.w4 202034916049887070 36382395292916574 331377790673588114 208121911029596894))) (.seq (.seq (.w4 164878363614848782 120693157626062018 150945841920414422 213574320601895622) (.w4 143490782621572386 76917420411788258 163468557685686354 253681283544984010)) (.seq (.w4 4715103185994162 88601114721583366 173187480252645382 326309859233433366) (.seq (.w4 145319739820547558 160093284807546926 146442096287879362 168962143286529334) (.w4 10023 0 0 0))))))))
def a8 : List (Nat × Nat) := [(2693,1262897562716545985575198764586809254368251482280030347281),(677,699654776586489245706515785932827485388811),(2021,50891242086344060575936199121419615522317072353113137639829540383185508212741),(532,12153903543919768308341980027716568444922283033226714792640542),(2489,188580480684348546904852292940782060036130391917281287),(168,23021327050269758532230392295640688967775152218129),(2563,188581485466724210571360205496531844781834964842979335),(946,2620639768127386259320014301575247037608321102),(2518,4804161460468252408377801851737368933533717760883553867805910654223884305),(1764,190088385322028234126798863572882647377959003831394333),(1763,123041961065184791644524654605966221116932593199523483404034346060958621360158),(2687,256696624489177398170238882253222107597067523402529340963858636831418300207332982123917352964),(1751,103674923191471522162953138747208713713635913014912671279996862468),(2348,2698696457550366962974366864259766610306007070),(853,23204148715955314347399201603903569518718052556922),(1654,47136237887034900162162305979804888046305561509892),(1478,57450689431417660326916093266306471666765041615828228903130364185213797654557),(857,345768760341876139657281183150423004479552),(2505,468779530204630507955588853154932496564416915058312736461935534114464219085094943)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 262411564979786393 142218003639144374 209073083083067350 276659066646501182) (.w4 98026643586489085 276620592225782394 143908464891597434 163470911471816898)) (.seq (.w4 258607013085026230 211117028083326 222301642768065746 341229330139487415) (.w4 62980255834247890 152911304720849982 141652769510588478 39336757476393006))) (.seq (.seq (.w4 376410854605395726 23574678244885986 2895600379036018 64390113430671910) (.w4 9218449428519322 269592659985505402 155308704059429690 222164615937331266)) (.seq (.w4 115902482110945458 73118238482700274 256216327821527594 214139211795598898) (.w4 352622946207996478 213574320614606094 64782871959903522 254948681226979126)))) (.seq (.seq (.seq (.w4 63017269934103594 166425380754628917 243124498927255750 230178110223356154) (.w4 256502939546884506 141516700856424698 112241147066128370 236375146702898974)) (.seq (.w4 213574080096833730 90426488495054303 165304390113368322 22733457343054810) (.w4 91554724912366222 236375146702898974 269061411133919426 142505007049022021))) (.seq (.seq (.w4 225538699268627199 61577034396015734 48914487165916998 351845890721522) (.w4 42715126982836238 203160816016630746 276625720451733130 64108719941164146)) (.seq (.w4 214142849793333738 50601906802331966 163471774645162694 167552504743003902) (.seq (.w4 343756471573880806 262411564791958886 108167490931826359 13275240485162994) (.w4 28077517648234066 104361205013741750 351641528955244526 138699142131686370)))))) (.seq (.seq (.seq (.seq (.w4 64255375917778726 141654788338030394 283381798548602962 143909367105790770) (.w4 222442384357265862 168956744324285854 9506061961597658 145318103428960574)) (.seq (.w4 167555193365008054 255792332967192106 169382173787361294 292075148441360310) (.w4 143489533804744690 252702554927208194 335590501767776038 144609158838819066))) (.seq (.seq (.w4 351672233784443150 92821547122889209 322087562673065942 142501876093489606) (.w4 168962143173420586 322120934638686326 143483748560216173 141659993899603714)) (.seq (.w4 64389748356096962 351639561966652658 46795225627952882 202738551952054062) (.w4 145313404608258866 9506994101754982 62985014901149710 160095423640046814)))) (.seq (.seq (.seq (.w4 343754998353170750 222299469367418854 141516657857332638 213574320614606094) (.w4 140678687289482530 169100977918254774 213574294845591870 254387675868142882)) (.seq (.w4 155304194434994106 242987223021814111 376402788549592026 74511252260086) (.w4 2887079483737894 327714107149189254 150945841920414522 118998015516807486))) (.seq (.seq (.w4 250548290735119650 204990343273972006 218220427308990759 135884018659559210) (.w4 34696835439202046 70774628225006 322923466298294282 122230884637025346)) (.seq (.w4 236375735019570974 155308210203600678 163473372441415746 167552272814769918) (.seq (.w4 343756471573880806 352660969611792578 52143954596011741 143487154582920138) (.w4 135327807520447642 132506293186137486 335172975115439594 144608059415534694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115899243810727718 155308704124702622 343754998353170498 222299469367418854) (.w4 45532896228607390 63407411928830658 213574320614743734 249889642319420706)) (.seq (.w4 163470898509056298 278453473684823238 70160165797953682 64387441729931822) (.w4 224978772947959810 303230504497128546 148268208854467018 45537019377813246))) (.seq (.seq (.w4 169382173737160630 222446090935931198 169101274294322590 276662725899915930) (.w4 143487042795544137 208789005599842182 203160820193626702 173187299989984898)) (.seq (.w4 255798036705380118 294784404055857726 214138619106232226 287319214008635846) (.w4 222299211652207310 157418190155094194 161885219251229338 258188095725316318)))) (.seq (.seq (.seq (.w4 95358734484701186 145315500674981450 169382452960368578 4293758309830722) (.w4 135744019989467842 104642160205301542 132647408594754607 104640932021213758)) (.seq (.w4 327712354894942926 102954358414579890 173184344986289958 169490867598069954) (.w4 233976106732160322 52988164842786702 5146317865812006 95357763973087234))) (.seq (.seq (.w4 50598758593928738 327707372914279578 148272100239677618 288584180585139606) (.w4 224970844438727926 213573745089385274 169487075187431362 233976106839901506)) (.seq (.w4 52988164980805518 5146317865812006 50598037151744002 327707372914279578) (.seq (.w4 148272100239677618 6122409313206311 211125879774490 52989285765939202) (.w4 214413604357080534 303225702673222934 64248628491914646 288584163404745994)))))) (.seq (.seq (.seq (.seq (.w4 224970844438727926 213995957554451258 4297482023805394 160095681505199518) (.w4 168960515311862938 132647408634369974 26256838155639358 327707372868276774)) (.seq (.w4 118998715538149830 167549524134929962 168960515311862938 224941438055552950) (.w4 274510444786681642 102109370746080114 119840297413319146 222158538700558010))) (.seq (.seq (.w4 258194156025580375 138705331071292114 46799331729801226 208786767777828614) (.w4 255794819762947862 104640931879918142 143910616835362294 155308987533824454)) (.seq (.w4 108445018789449794 148268209006252410 213574295007594238 380034283313634594) (.seq (.w4 222158538744860602 225116491083980411 250728502075919010 16399042107609690) (.w4 260439100953006010 265925767148543890 132506980308424494 257909253649534442))))) (.seq (.seq (.seq (.w4 324474568183716414 204992031059280618 213999097206609598 169382173722089414) (.w4 222299211622453314 157418190155875742 148276197527982746 120692886979938046)) (.seq (.w4 222440486015537862 253863252786352834 104646652935346749 262096268017339894) (.w4 5708348691514818 121535151570751470 76212947179214806 146442242293698234))) (.seq (.seq (.w4 163467393872760118 273003551202677446 308006903163977885 272967572354437154) (.w4 258187911016817106 122374856153702410 64530103418687250 327714107144603426)) (.seq (.w4 150945841985688378 222442384357266126 168960515212379550 273000020785043382) (.seq (.w4 102109177540713573 213572331967028394 118997938207922114 143490194196106250) (.w4 63830822679158674 274515684672868386 291737498 0))))))))
def a9 : List (Nat × Nat) := [(1837,190088202322113134818351857238184695646508144587653154),(1727,15865240339369487057041),(73,85740966318719611231815130011444420613),(1965,190087289965283485660121852587016969140407333976227871),(447,12706233312575649489379218723131091591520347501398291762331678),(725,31459155498784337395206740274202079598526147887359009107168094683243473174466021743108101),(1950,51569877048317773324446065206697441688043479439015229945736312055522065096709),(1803,190087289965283485660121852587017485730319385812795450),(1834,691496310011260934266880951582062200111242),(1939,852707054922124299579112580741846497901648349143848637595804011429892),(743,474341621773041716600135633408694659840042476363640509057040529032087359895871493),(2225,43328191054719445332955763010903186567179184362445185638327585298755842314689620201219207281767916414249474033277191991884636165)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 163467394027824133 202738603491658654 303226664771722830 108440156913730714) (.w4 213996464460468602 150945841920415686 118998015462544078 222305353447574886)) (.seq (.w4 169804935856068786 276662725899915974 15271729331503509 274651366997819602) (.w4 327430089558130694 150945841985694166 141518332943996854 140668509066952970))) (.seq (.seq (.w4 11752577836092638 383023279846528658 33284473992718598 62418993788682258) (.w4 9363361619314390 11786908573565962 63019623691912761 6404515840197401)) (.seq (.w4 165304828132397778 205831082962259902 285493629566782398 85788439179239698) (.w4 62987239751620606 67487463305845426 118997938207789006 141518328599879654)))) (.seq (.seq (.seq (.w4 326722081417003822 4718242807874570 114352883747195358 63828035179185958) (.w4 64530112057116434 11756186791385338 50600012796208226 63021728182112962)) (.seq (.w4 267754117423243989 143914082733330982 71088159922354 50596237461890118) (.w4 213574320614606094 144609064518452991 145313361765007366 204994028352767702))) (.seq (.seq (.w4 36387424847599294 379080948611646734 160093284660479742 50599866717900994) (.w4 63021728182112962 58054220420023201 369517775466070614 165299888809250746)) (.seq (.w4 125756284033243154 213573745080733690 9363361698745654 4722713934365706) (.seq (.w4 267762646375829518 2895480119952030 240454987478533070 114352772229961726) (.w4 64389374586457494 224969019077232426 143910612502389858 213574307712930246)))))) (.seq (.seq (.seq (.seq (.w4 115897607483100470 144619397059288354 285491039769134022 135745042101509158) (.w4 64248632736679726 125751770023926010 150945348064446334 118998015516807886)) (.seq (.w4 105807414945583006 265643437400326521 335170763203876654 34281207173159486) (.w4 204849670019551782 143907618972833414 118998015476044230 150946125521823274))) (.seq (.seq (.w4 141516700856555690 262411564796018954 263249495629142707 382876820559692890) (.w4 4574460489443878 169525642813703322 9360965110138634 155308704059428790)) (.seq (.w4 168956899018483242 63023218576528090 33153425990026145 169519973611143170) (.w4 108723942579311226 289289616274427890 122373705074805878 119839936341805614)))) (.seq (.seq (.seq (.w4 20336655174010650 327714107374108946 160093284807545658 143347920196539098) (.w4 34271676581874910 287320386672857638 343755921817670350 289329099851895102)) (.seq (.w4 381371627536329301 76915496492669565 216106796492326694 250728270270767638) (.w4 323637491821648446 34278406910580418 81418735379616294 343756054953400258))) (.seq (.seq (.w4 222158731879063526 169804935856068782 213571060723683306 82967336298978594) (.w4 152915634198219550 16397521821831770 313783024280077254 71891359440118)) (.seq (.w4 50600012723063446 168955485924557978 142362487228924178 84768901078391194) (.seq (.w4 161921295797127478 33993276879874270 152912898445484294 339533513557082114) (.w4 319410067066268166 160093284823013774 41448734472212546 9645674064581318))))))) (.seq (.seq (.seq (.seq (.seq (.w4 319442751946690878 79162739072245 145319030990507962 222445601224069114) (.w4 80574559342626590 64672438634481446 240490468393944874 144617517072060965)) (.seq (.w4 288589558044366906 122373838252870902 64389348750722862 64248606967269162) (.w4 327714107144601874 143910616835363642 146442538669510850 62984830093436458))) (.seq (.seq (.w4 289290432344818842 155308978915712694 213574294894612934 309134970976705826) (.w4 319443718249186302 54681593126132553 169809540071493594 42573101023170938)) (.seq (.w4 288979009543283674 319827039806622478 290559582246211530 323630658526714998) (.w4 204990935848523454 144612925600240070 142219542300894083 80155044191212154)))) (.seq (.seq (.seq (.w4 263533706738600466 319832825182361862 169529538361756222 141652782535745798) (.w4 33425559597424030 122234294769354222 85078605678578806 492592011872494)) (.seq (.w4 233414427999536926 271415903762064346 155308210203594766 343755664073101378) (.w4 143346313815070890 148268208908865914 169099775451013150 204851422466609858))) (.seq (.seq (.w4 33988955212974446 55807355732562522 233843795973309994 55381719989945814) (.w4 146016769860371246 61994874358005774 46796634408551422 208793433528796418)) (.seq (.w4 85781447171056054 319833155923284002 143910612473679350 146442096287879362) (.seq (.w4 148268208897336874 203018987468169246 169806031327008398 276622125566073006) (.w4 213574294894350790 98595794604629282 234401853980084022 225533519505987582)))))) (.seq (.seq (.seq (.seq (.w4 152912881024571718 28641695987080150 166423057217159634 4996183120085006) (.w4 46940335414125042 239754426972833506 145320723313271318 140533217697929790)) (.seq (.w4 26248587705002582 204994028364698150 84941261312038590 289290432101032362) (.w4 169382173737162690 222164615959220542 168956899018479790 276621455506871002))) (.seq (.seq (.w4 262411564808867174 115899806412349471 370350711356819823 81287450982163666) (.w4 222301642612215738 95324225520206098 370362251933714154 319835019843273170)) (.seq (.w4 163470430517662298 118998432063761054 168955485911712018 85782184938411958) (.seq (.w4 26252208212486286 81282464394842070 321945716954047806 216112311257075178) (.w4 144614050716785214 41456443831691934 116750553500291190 64671588297543062))))) (.seq (.seq (.seq (.w4 9642478665008934 213996636306741498 155308987533824454 50601915579698486) (.w4 276621455506870978 63407411928829286 213574320614744094 51869256313183522)) (.seq (.w4 23855594851343782 161918491090288646 92817801690285358 145321277364047830) (.w4 381332637997800406 68759259022820302 155308704124700938 142501313469947878))) (.seq (.seq (.w4 157420037040838830 204990351763642294 16404994949154243 122230914759462842) (.w4 233414423724621834 271415903762064346 155308210203594766 168962134487273538)) (.seq (.w4 335489239436302262 225116491123466401 141652782705611002 33996197315547770) (.seq (.w4 213573878233370818 100277725248462114 152918151108168958 140530705022655446) (.w4 163467394038300814 7127 0 0))))))))
def a10 : List (Nat × Nat) := [(1965,23204014888340269245620343333376094865772379635770),(1444,6368978691656737214368694591922187),(83,345749816571063667964396491128423265312779),(398,1557196574145911215698366370127656278500527900398996152325),(751,6071314629827369637231867957702083256529296072409070851295348542940317931155289751564),(447,1557204807150500389017541780119089571405293099115895808031),(2709,3488856736312519553485505997152261),(1708,16543044601657516832447590780213907209429127926427901321449714750700190768720352161905181544046231556),(2269,1617790990357942649720681298636565107713763827440788311081329921318942),(2055,23204014888340269245620343333376157926064378150976),(603,9736190503063184616791675721883744),(2727,23204014888340269245620343333376094865772379635716),(368,92569977269767788075081589862259733144999846154852353781178548229),(2383,104090668616633053288248646398037463595843251880998656055122731013),(2088,50731736249641635155374091158443546741729646391584936690416514448640680184461627911970828),(1781,565670653394317118635062087807708108381960240902429310783527927828833240899082105836160691544355766977648472284138016932198663421960)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 293935289108863957 352863788007590 74806104681153842 125328681398900526) (.w4 236376417998671906 51866289245594942 203020078468375534 169530019436107398)) (.seq (.w4 157423709167355658 222296407155607294 214001841659254954 169101261392646598) (.w4 119000064175444286 240001045094272358 20203129158829222 327707961077466282))) (.seq (.seq (.w4 25413079133257730 354451889437610534 227365808481701882 213999028432997586) (.w4 214137257757708322 341786172396209174 213574170273976774 332220841324420386)) (.seq (.w4 141657270657819846 326445082030709930 169100977918256626 144048450884669758) (.w4 140389787265732622 157418404852605122 164877577763096694 213999028403248198)))) (.seq (.seq (.seq (.w4 124626728989827086 227368278003091238 169382173845691302 326483796777703366) (.w4 144474352889696977 276483273506623538 143486192516927222 56517588753776998)) (.seq (.w4 323344381655975158 50745826917816002 254669289253438486 169100977918249078) (.w4 118998015476044094 145315105436274686 124626780539129322 288726567515787182))) (.seq (.seq (.w4 64390890858286998 120689334993880866 213999028403244242 169382173845691302) (.w4 326483796778227638 141521648516538481 252135520692275330 64248628491913354)) (.seq (.w4 227369089960974586 169382173787365046 276658400913332150 145454073458655885) (.seq (.w4 113931379970609702 114075154088270890 64107873798785494 68470791911311182) (.w4 150945347973089130 210476545429148378 65832590978387858 160093284961292405)))))) (.seq (.seq (.seq (.seq (.w4 209670191047577918 352576071075661 322923470593523726 112944164676117054) (.w4 214138619231277070 210479431606014146 204849614275418282 102502039352316734)) (.seq (.w4 141235148464130682 169529826127718674 163470825546908634 143489611322695954) (.w4 10346917761846678 72333704103666 42574381082279946 322228446361882658))) (.seq (.seq (.w4 150945348064453182 118998015462544078 222440889788602538 209638451189844370) (.w4 169801323783852698 262415537695036098 114634135557931367 89159146701266026)) (.seq (.w4 103203506325096918 336723350906539426 66783475235491510 64390199320152951) (.w4 166425230555814002 165298059128016882 152912340000515458 141654788390463962)))) (.seq (.seq (.seq (.w4 203023342610749382 163471332229974418 118998659670940714 46513742189499086) (.w4 46795225673826682 262411564800481070 64672613945677506 336722672301580562)) (.seq (.w4 213997868859985038 173324640144005062 103268170150647986 161926243770634961) (.w4 90712984430645206 71708548602201922 64389348904999314 103238062560319602))) (.seq (.seq (.w4 160095427991382490 210476545387991234 222301642595836574 222440889788733070) (.w4 66783475261180306 167554377544828826 168960536695735566 12604013494474678)) (.seq (.w4 22592719914707419 500627852824562 12737139993149442 203160760120184786) (.seq (.w4 142638889722355275 90285862742200258 6971584573152838 152915629770483074) (.w4 134059967498455567 166430989977722438 62143648074633202 138701968146628610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203015371200206790 167553161807468174 90607766294172250 305333084300707657) (.w4 257623921883290362 165298944150675262 226243838458921946 146443887263418654)) (.seq (.w4 203023342583224158 66782569099236158 155304202808526746 115905063491405166) (.w4 102951489304464694 83248438531788562 338270363719502530 145318571400170846))) (.seq (.seq (.w4 326445210750364122 50596516641707846 343757833078117082 52955438284217634) (.w4 143624219881572074 257625145948964162 297875247204211774 96899927777811202)) (.seq (.w4 122375152458603634 64389348757015086 48910711974337642 326448346070985178) (.w4 140670656578914202 150945841985689414 210476596880675534 169097636506575518)))) (.seq (.seq (.seq (.w4 168956744399655742 213574251818062554 209672115355720994 7956609480594041) (.w4 234682594464174330 236516768869058846 91557503631557834 240732764529164290)) (.seq (.w4 112944164676117466 214138619231277070 210476545387991234 222158474313666450) (.w4 222440889788601994 213574311947604674 262407085108432798 122337001597110170))) (.seq (.seq (.w4 145320169285160602 222160656153912262 326482576969504446 114498659178450329) (.w4 217794714549689842 119000081396471734 115904110017845086 70829486081898)) (.seq (.w4 166422292875116958 257627392124193794 141654788408938746 122374920784514430) (.seq (.w4 114497061450353198 115898260414988558 118998715538151362 222440889888216926) (.w4 169804935851347894 343753946219747254 148267436109630467 85641447386616262)))))) (.seq (.seq (.seq (.seq (.w4 34274567136152134 253716545293455342 141652907189408293 71713492007453602) (.w4 144614883958393310 212122031825882 72273697505650 36389262944051734)) (.seq (.w4 209632863630852362 120687565398413766 50601911171491370 204990403303511686) (.w4 115901614638564622 276626321719632654 213574299127059138 135603277128768802))) (.seq (.seq (.w4 381051072842898498 118998015451933154 204990403303380830 68470826154790814) (.w4 262411564796018954 232991124624277867 8797778855002350 144475658380967942)) (.seq (.w4 121530542915914014 122374920705746318 285633847290431966 323626964733988878) (.seq (.w4 114495120165900954 115903719151044362 160093211636212494 146442096287879362) (.w4 311810328687217974 50601911171491370 204849609948992218 168962143127803586))))) (.seq (.seq (.seq (.w4 209672115279959990 66787697347987537 210476545364266206 108440551992919978) (.w4 236653494811794491 119841568620875046 215684614088625850 119000081396471734)) (.seq (.w4 222440889730537310 108440551992919978 143482670654458883 102818405648241190) (.w4 79589504298452818 269729768231082378 74949359146437774 108445993774287874))) (.seq (.seq (.w4 213996464283125870 169382173737162694 222158474219295038 222440889788733614) (.w4 213573942564426434 269836709801565474 281828794078662042 17107745961086890)) (.seq (.w4 322923466259235194 204847827491693634 53096811371761566 20478917621515950) (.seq (.w4 283944254597432406 254388183549412674 142642433203446726 255094370880527106) (.w4 237345866 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1965,345766766195564605118938846879083854889024),(467,47498922677987052992119730863135303980258069578886191412643693199475657223022522231193612),(733,2821373699995939721784009806820746256200908879),(218,189337630902282830049430955671016711715868234113155136),(2319,23386724893754157317468124064746048695441463918671),(813,2854839791381157547727141275970561000950612047),(2243,272257797929598876161516299037222400925701),(1802,4772703872306239389968881448694197478809362461),(1489,2832521348674349273147014566954415292022259743),(768,23112693336754446603082132648062342611439725723727),(1806,189337630757308925461200536851320927224911527154237470),(836,3415255299803765037294152087138675730977032715875351099749666664593111923943939481605),(1810,1647719056081567876651306260829937640988437513824836862903119347182900175006127256846917590261663759810483357139555321748751470001045037892775537648444924559366)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71709484851993673 233139459918595862 66782422959328530 143910612472106206) (.w4 155308987533824454 311810328685645890 50601911171485650 204990403303641818)) (.seq (.w4 69036894353691454 209636248083829114 213574299094818486 111677225417940258) (.w4 85642238501391550 140249298867259254 163467638904364107 161920415578365011))) (.seq (.seq (.w4 236518426680431314 240733430274657682 152919065788877186 13307833892012498) (.w4 42573105260201454 269733363205342398 144611216067202382 143910616835364850)) (.seq (.w4 213573878233370818 210480921912741954 50601906802331538 69038526395520702) (.w4 54681686746039450 108723942502371962 141661015958949874 62561548123053470)))) (.seq (.seq (.seq (.w4 233131660257984890 145318468475094202 308436039362487258 169382173722089410) (.w4 69035369569521982 204990935848526830 160095681361417918 61896090354522038)) (.seq (.w4 70603120256385 47078109375037458 269729768302909834 213997868859985954) (.w4 323632050170566598 222160376884697262 5844958983136047 230602757684660746))) (.seq (.seq (.w4 208790783737398578 173324472736485330 142640130162268338 5559528341579918) (.w4 74947095826464770 67204764283377550 169804171437346294 173324408300965174)) (.seq (.w4 157416987564251314 64390890666266742 213573745089386978 20478797279963279) (.seq (.w4 306889241098650346 64390199212973170 81280566302284258 169382173787492282) (.w4 203160755926669150 204990935991781290 160095681361417918 61854428965968042)))))) (.seq (.seq (.seq (.seq (.w4 157418473603671150 343756471574267294 276625930952970558 262411564808867174) (.w4 122937604210337935 230039807844354266 269732766118123910 286726127409893410)) (.seq (.w4 236509351461453982 274935066756194142 85642238637836370 213997868774262646) (.w4 142503130194186234 80575701829748650 239570779538261798 163467393755186542))) (.seq (.seq (.w4 50601662142284138 157416987596101254 204990935848526830 160095681361417918) (.w4 168959879557224618 169384681908931118 297554624722440386 35965650417293194)) (.seq (.w4 220193067209795738 50599475875878854 169809656124606378 173324468425398446) (.w4 222160643130857650 52998898003519963 282537725565930046 74951102901591194)))) (.seq (.seq (.seq (.w4 67204764283377550 118997938207788534 169801323874162526 157416987614057278) (.w4 114352007617250458 169384681908930802 239573347910488258 163467393755186542)) (.seq (.w4 254388183841442498 256212986260689146 91694208212602422 365292829224797990) (.w4 169382173787494338 202879512698622270 222304739198834318 222440889788602050))) (.seq (.seq (.w4 45107630092652998 117731434062874334 50601524564139066 120690838343062214) (.w4 262411564808737498 265221474048059535 71380260292326 165304716669554746)) (.seq (.w4 135182474381561838 135745390005920034 233139459918595862 81279595486978862) (.seq (.w4 150947491253129146 118998015462544078 157421072211187550 222300045036687338) (.w4 222440889788602050 214983293267546566 94654264459631906 161921029506933046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64953248174246642 55382669186237978 286198407951615466 143623704231084046) (.w4 230036852837123810 208793330653010310 213997997641506290 143345935857948614)) (.seq (.w4 204990935848526830 41453970075621054 169382173854077634 78989905729462) (.w4 143489091714486258 213577567578168474 210476545366628290 198618670069649362))) (.seq (.seq (.w4 193168278178306370 196264438502200834 193027377483027890 196405133038261642) (.w4 198938493730756066 143486222409569815 142356139471347670 236658820724337043)) (.seq (.w4 374432089974712474 85641650158899922 202877438314616774 41449297209267006) (.w4 50597014711108866 135744105772683582 133780090234932630 143345738459449126)))) (.seq (.seq (.seq (.w4 168959879824216782 262411564809528874 20478797279955587 306880981876540138) (.w4 203160755683399622 204990935991781290 160095681361417918 64390199132362922)) (.seq (.w4 148276957856340450 150946138459280066 165270362195564470 161926574304599190) (.w4 52987671151051698 249316462827077974 169523383785948886 286198760260702194))) (.seq (.seq (.w4 220191628146186630 157416424877004742 204849670128083950 45107630092652998) (.w4 88876026848940762 233133614483180950 16400584015942350 52998897055799222)) (.seq (.w4 297453622998930130 143625027166609246 65663107361610306 140251330380499330) (.seq (.w4 173323398834753490 41451994305861810 122373262697501378 150946125471352614) (.w4 297208908662509818 79341384023612057 143631937815517765 79312294450502302)))))) (.seq (.seq (.seq (.seq (.w4 306887162334479082 64390199212973170 214423233716623842 9933140716885986) (.w4 155310353250452738 203160755683397586 204990935991781290 160095681361417918)) (.seq (.w4 328138170775181482 157422639693500534 120692886879672134 276625956643476186) (.w4 262411564809130178 322500171469457119 43417792497654286 46513759228854490))) (.seq (.seq (.w4 269729768231208250 213997868859985954 222163641064953798 204990403303512238) (.w4 166388333555553086 73686637288818 374439309910806510 67204764413398778)) (.seq (.w4 142501176017882614 7711895238412202 282679996357738657 7917809823056618) (.seq (.w4 234684063542608074 7388986614424790 134901261570998278 298435169207127542) (.w4 233133614534561498 141654762515662138 155308987533824454 222163640979755074))))) (.seq (.seq (.seq (.w4 222440889788601994 148268208983708026 163432846337316790 202877829001062802) (.w4 341645296696660086 143345476485454422 129411180828859431 163467638796259930)) (.seq (.w4 374432588275457062 131803129854498682 33425825729416970 64107908177269370) (.w4 143625924729176066 46517470194765222 276205900103746866 269732809048267138))) (.seq (.seq (.w4 217795697900325274 169382173787494338 210476545366626622 323630658458292178) (.w4 173324468425398446 41453970075621554 262411564809261174 43417749385551671)) (.seq (.w4 148273135314080062 79453533097531318 225961719183247430 96760100721986514) (.seq (.w4 214988387021557498 152919044528475390 9929017355207122 131105399576403098) (.w4 106892336522397774 7179670 0 0))))))))
def a12 : List (Nat × Nat) := [(836,2832521348674349273147014567094036777686073408),(1810,42041298011855789092322441611428610187),(1812,2230335885291571978765671881170654822502998021),(2331,852700883978647629284411452075516392149116710382300230247809743806481),(2020,2119546147777115380133272908619088196296702763637996370421909431223902306423358488678466779856901),(1413,98958932615111121879126),(563,21269940117223016965421961374953930764),(439,2832521348674349273147014567017475584020774976),(308,164637795675759752905454538120615359876601091497009157),(334,57903057645647320853024331889771757955050402876760783548944594205152018653214),(2660,956076290208869360612623338074340996247978974839763803256872385676291820973408261),(1997,3885806566469659573433240350172181863172142493230346267230349516836481889678265901086),(54,568552022699647066544778971549110177968254389913573297612103033722635309753499125626142822447841184563225812984845615193511705826954939492757741153771532189855429349703385522949464069)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 88878522194002137 255940230112282390 47085411047774690 61858603694625490) (.w4 148268209155809206 254246647439494418 204990549289928618 222440889786898110)) (.seq (.w4 168959703631861934 150945841985693226 169804519354602190 120686027795929014) (.w4 209672115231595810 216106220978244853 132508234614905926 112808027045826026))) (.seq (.seq (.w4 252133175446245047 218215805838233010 254706603975187178 493249099799141) (.w4 341218506535927814 50736988003435786 254668919856108110 169382173737161370)) (.seq (.w4 221738684050380726 314302665018251430 125330364886617778 26248033583530691) (.w4 258328648618807190 64390890830110142 127438553968741618 150945348064447978)))) (.seq (.seq (.seq (.w4 227083569055077070 12427967965367430 206960783786180982 359698110453580210) (.w4 20478921668893833 47368101287626354 71007236314173398 267898248170121114)) (.seq (.w4 160093284739254122 140251330380501702 123217627547373566 114357290421913590) (.w4 115478624890458154 122380456746880134 63828035234236198 214139022960561578))) (.seq (.seq (.w4 169382173813837126 16118966394263478 141655990870549542 264802572976990190) (.w4 123358373604953266 242426983173524806 169382173787495598 222861337042947382)) (.seq (.w4 209629156806557962 169100831867739830 258366852413723354 161926754739231717) (.seq (.w4 25686547996807286 229613223121978078 24850288093634458 143908495033568946) (.w4 213574307712930246 112804621148949814 145318258015017118 148238527649353194)))))) (.seq (.seq (.seq (.seq (.w4 64390890832996158 125333500302658802 160093284807544866 210476545387991234) (.w4 9362485603405822 262411564804932206 68620282456867439 127724259551150802)) (.seq (.w4 114352724838653286 218217124384540454 164875515964365546 160093284807679150) (.w4 155308978961060034 210476596968755930 112804621149081598 258366852472444742))) (.seq (.seq (.w4 115059491712470253 213995240372765378 69316655642775550 374890109873331223) (.w4 331655843441607333 252135675356190834 118290904811634782 167555755985277478)) (.seq (.w4 254668898328710578 148274664411830330 331089745341392050 214138885525937326) (.w4 169382173737160698 213574320601895622 144049099378986294 209631931429099834)))) (.seq (.seq (.seq (.w4 247881786096426678 76658781658542 34270070534777222 146301607887966230) (.w4 259598378501873534 64391204222602442 9360153425939698 252980748500406650)) (.seq (.w4 145315281518661158 150945841920415682 119000064161944270 112804621148950526) (.w4 69318502458136254 20488301849910483 222583182069401202 214132374181849678))) (.seq (.seq (.w4 232962572736204794 46093432606360854 70375541506718 325183963588663542) (.w4 26252006545889394 330524312970402814 145593977736991098 115201715463983654)) (.seq (.w4 167549944944725170 254668898369211826 69321135307954234 150945841920415686) (.seq (.w4 146443874391233230 115482043554402194 204849605740924038 148241847576106690) (.w4 150945841920419646 213574170441750366 295761350331770687 146721161926611610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143483147256661834 49893057027703078 70766067778806 24850090430503014) (.w4 160093284742926002 146442096287879362 115479505225190710 50741153995230342)) (.seq (.w4 145317974497887254 116326129292348906 111677144904304482 114634186917480246) (.w4 353466494886419902 150947486894198250 144048450871169742 164884071623891254))) (.seq (.seq (.w4 262411564809528498 114357290421888831 123361521761982694 242426983276023822) (.w4 331089972957357886 202879340980020402 209635423370548030 169803462771547830)) (.seq (.w4 169382173737162694 262411564796023494 272540128455855463 213576004324362034) (.w4 276658031504594882 90286657282837037 227649770309621758 213994664691965622)))) (.seq (.seq (.seq (.w4 166395338558607314 143625929037643974 266631838307393890 318563782527617310) (.w4 169664211339517874 327707385767858102 229899843485767858 224970835848531782)) (.seq (.w4 115903839414063930 300688390618388295 214560870442799166 37649105838870546) (.w4 326299873194344882 169663927871677530 267614281989033506 257626988514578466))) (.seq (.seq (.w4 213996507405293614 64391599369163470 150946241427867426 62287893373622198) (.w4 44122970014950114 39230860526552326 124204525081273649 314200907651813174)) (.seq (.w4 209632906478950374 287320055819869358 63828176971829974 257626988514581942) (.seq (.w4 169384097986189358 64248628509871574 15274624000268538 59884950503882758) (.w4 145316613139005442 14820505334518214 1066683052527602 278457790107291534)))))) (.seq (.seq (.seq (.seq (.w4 41447682376804806 13026101223425978 70413846643122 39205383052263430) (.w4 64248628467140554 173187480462098566 145318245071785978 141516722156539426)) (.seq (.w4 271420688207511818 213573745089385154 258335280127712431 222301642607759814) (.w4 276624646656299734 150946125411589666 378236523869870006 285912367345504318))) (.seq (.seq (.w4 146720796617674566 224978493775087386 155308704086695406 127303704837296198) (.w4 168963637872628378 109004854921335502 258365362101752186 377107528177746297)) (.seq (.w4 258329915713591086 145319739828933274 155308987533824454 169664198527621290) (.seq (.w4 230321058536200118 213574423787543674 136278692889565126 213577370154637714) (.w4 209668146685220802 70866314124272165 163440598639911278 71147153399161382))))) (.seq (.seq (.seq (.w4 377532622622627802 140670656797151162 118577851696877562 42713842770582818) (.w4 301147453977994202 301117492351013241 218217240293739810 209635358915238218)) (.seq (.w4 167551293578224382 222162893689262074 119703816041599682 233415080922909814) (.w4 343759198940501958 262411564809130178 88033835243315567 106892834810305478))) (.seq (.seq (.w4 163474764246195143 324892494037720006 146725388077965734 137011542082783742) (.w4 222158598711354110 34555427950106798 9645124555838166 160094049319593058)) (.seq (.w4 173185307213631806 215686735896187598 161886537672232226 274228441448785382) (.seq (.w4 322923852858729274 303364829500866566 146723051689814714 146582486017579774) (.w4 144612947075209386 64108719933558058 256499228886899178 134846406))))))))
def a13 : List (Nat × Nat) := [(941,42041744291721876364182932865290485899),(1809,42041744289245996285612172314619822219),(176,42041744299152539578590099133078585483),(2555,25922522066103055285529531887409905671),(1797,42041744291721876364182926267146977419),(2663,1434544543532691625654563886284994442943826979274285481994),(1844,189338544407709760748911323540770286985289113262358534),(1593,448399896480470115052268770350770655383961419736359064814731240990228766966128652),(857,42207857201607007460807951511571726400),(1965,347128228173135787420312132664408998559882),(278,12655973528197702723457607966247997118777583373334646544752644),(1835,1563334041938776030502839291046469747003662960224541147200),(2239,381650603010112913298534517411898579698449094588096516),(1489,25613358283116362402315155288717372993199457578429668511047685),(2139,190836674929824906131430791984992243335310301729390650),(1777,50059241293739059542433147794558121639304523513916),(754,558211270098919049414745277951049968695398978973519320764261968219387850275599480119779352580),(1028,1074334802593152338984814582450845365601060382686684373989210116022673962419655504257288525382349558503216181214556848132)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169384780834082833 224970835848530346 140673637364601658 340514995478237203) (.w4 6966958806859782 121531144155894010 143625929150632570 69738666169143314)) (.seq (.w4 122234161616719886 214139211795599170 169388057933847102 76631706448888790) (.w4 222445601185927094 76917777031697090 173184344986289958 213573745212067818))) (.seq (.seq (.w4 152879338596928734 141654788156883142 267764415813226422 144750673670640166) (.w4 70375208583602 303079944559862874 108864924946338426 315185786432196594)) (.seq (.w4 222301642599632890 143344784870019086 150949183428953046 173185307213627666) (.w4 4721288096715470 160094049319593058 214874497383077814 236652846266785961)))) (.seq (.seq (.seq (.w4 86806874871893970 221497925510233 166425788819243442 86769044686573342) (.w4 287319119481870298 119700852490834646 64110120095255082 215686735936166378)) (.seq (.w4 169388057933847102 76631706371951906 222445601185927094 76917777031697090) (.w4 173184344986289958 213573745212067818 6966957817830690 140104214769106974))) (.seq (.seq (.w4 284087117993017350 331933749401560154 16123696004540934 106190959776957594) (.w4 144612161020952710 233415080880179142 215686735936163818 169388057933847102)) (.seq (.w4 168962143271584018 87055325774942662 173184344986289958 106229627501613250) (.seq (.w4 146720930054213749 315191155112349758 87049377247202330 224976702773724966) (.w4 168960094416081722 91553389245698774 214139211795599170 150951446959299134)))))) (.seq (.seq (.seq (.seq (.w4 143349140055331534 214698634546356590 142223532240342814 118292206207043714) (.w4 64255122432268486 224977106577461754 141660062476084710 377391111993231942)) (.seq (.w4 141521180309137890 215688969214302146 122233302624308522 143347666900027166) (.w4 57777478703842262 233555350178701678 53411356605094062 204853269143420942))) (.seq (.seq (.w4 258330873408457674 150946116776699434 213574294894351054 27659994424384802) (.w4 10909378023588766 209771041091817722 146725469614309842 312936202953753726)) (.seq (.w4 169382173797846938 57773793517836274 5986521045211630 33426457007424650) (.w4 322923466259236530 168962134511130302 10948857470587258 79732097284909545)))) (.seq (.seq (.seq (.w4 87160343159316346 269725374346233654 41447523444660474 45672641698009206) (.w4 353254855086458 322923702527526074 106192686506515538 112242341279371242)) (.seq (.w4 119699190278720042 236375735096905742 214138619188419758 146582833775972346) (.w4 169386335731518822 168962138878316738 136839907784071094 64954549321670730))) (.seq (.seq (.w4 224970835848922918 214138606306794990 271420687258193990 130537595035031478) (.w4 121534236590410014 10347742433316234 155308210203468558 262408678569744310)) (.seq (.w4 242991651125762811 13303457248382738 136726480674691130 42574381074946378) (.seq (.w4 312933393917087554 119699190507971546 236375735096905742 132232059583138762) (.w4 143910616792108046 146582833776234690 213574294894356010 243022673664351522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 298860237796088381 123641446466396062 64389383110201158 224970835848922922) (.w4 213997868818439662 137047344932919238 109010988203843449 121530358394458490)) (.seq (.w4 122230914759462842 42575046585420014 119707200618568170 143910616770747938) (.w4 343756054962049218 262411564808738986 108720836231272126 315749633954484602))) (.seq (.seq (.w4 85782726845989470 207236804180381646 310401575105928974 33425825681572654) (.w4 74747599194814 46517856753483786 129693725139731762 63832669583510486)) (.seq (.w4 255794819756265126 204849670042622526 202175593406862990 138141260215291702) (.w4 222302746406096182 168964123079022762 143910616835368490 169101261392646598)))) (.seq (.seq (.seq (.w4 146586102287503678 242006479137639782 146718833812251734 169668665432671206) (.w4 336714932797377550 297312932901750914 259458422703591542 145315930079956986)) (.seq (.w4 114351556604397454 118574943969152942 283660696439688894 224970835848531146) (.w4 214139688595691838 213999028403244242 119985226593538242 53417949527836559))) (.seq (.seq (.w4 58618948459364362 306462738116943055 206679248679806710 143910612623763830) (.w4 350965616995799038 2191432092163833 259449575022855278 169529014450325122)) (.seq (.w4 143913704966656074 144612165320643014 251572312872127618 169385167298697154) (.seq (.w4 64248628509874118 140530988686973178 35119163793801938 244363628014932694) (.w4 640167231685054 350936312465005774 160093370636374738 117871956632604742)))))) (.seq (.seq (.seq (.seq (.w4 144611821697174818 64390916617473946 127163259458225954 112663883648539558) (.w4 169382173787364334 169660547622047058 327673851684786886 15139663081710866)) (.seq (.w4 58767309646139410 267475979734291066 352059115794796538 143344656017858430) (.w4 169098169029165778 289994583518675942 76917347517663362 144611387905215766))) (.seq (.seq (.w4 127159758985694546 224970835848531414 213999028421990718 214137257666354086) (.w4 23546508785422654 267481464593121282 25407856293647062 141513883421053478)) (.seq (.w4 118293456069398446 145315118321175850 64391204234529922 132792758992439074) (.w4 150948556405021678 68051607373419214 308252623752598214 76635778233468886)))) (.seq (.seq (.seq (.w4 68056679662167830 64390890690781054 224972313375737634 115482786681523538) (.w4 214138619270994238 213574299140165826 259844472474639650 35115951264565230)) (.seq (.w4 108587289759387450 46518062942060546 336444585988522254 145319688318949166) (.w4 143910616835364910 155308987533824454 202879873561073590 140673907968382658))) (.seq (.seq (.w4 236652043112326491 112944164676115130 214138619229313010 173322565694592862) (.w4 86203801181427890 6974410715860795 71147467160231758 259874596321036574)) (.seq (.w4 140676635307218870 68476796113587422 337840553552807911 141654788397011194) (.seq (.w4 142638241230688762 23997913022800422 42715118353973250 140673315391870902) (.w4 68476796113587422 163471070575364071 57636324698432322 379816643180046890))))))))
def a14 : List (Nat × Nat) := [(616,71454645659356144642421458265206538378),(2014,2537978753153122594098266212800606647137158145425119879173),(2139,2854842514969462838364855854012833350940221444),(754,2843674445194084979150632483202311407287550031),(973,347130056003624189762410691536581149974532),(1843,2323444347776392323616483598733499898495461680419120218146),(2493,256697370732105716448617915707928598757343272672983079880341637514507753265524747326047141892),(1835,39881403891126240150245728407352049728),(2390,12806728241660048693781770276024073535549441037983005941432351),(974,2698688290440949655075450062430215858683789391),(505,97258306560733992903899134663302978270963825523990325758539737193600654745605),(2698,91389376951483196306983595157954210543592299246919307412561165271109901652475656568086542840354951973518631784490569372732203013)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 236659941825648753 71708548549117926 233139459918595862 213994664691830586) (.w4 150945841920415686 222301642595832526 66783475321083582 222440889891882906)) (.seq (.w4 343759323473318594 71990972738340839 92545788725238338 377536097273317762) (.w4 71147913530911302 140670656580494682 169382452894966542 222164615959220542))) (.seq (.seq (.w4 213574294894613310 111677668003257634 230043742142009170 272576657227193842) (.w4 118437818542524985 118574780966575602 75936192241670130 214138619229309330)) (.seq (.w4 222440889730537310 75965166122765658 377107528177746297 204990935977629486) (.w4 91945082753192766 356847119484521890 142499320533557434 356877570843543466)))) (.seq (.seq (.seq (.w4 239324818413258073 255087322786890838 50318086672945702 236652043112323799) (.w4 112944156086180538 214138619229313010 173322565694592862 314867268390820018)) (.seq (.w4 214001184723505082 173324468441387002 37508393144654002 44132711019643270) (.w4 294075154772463690 141232528557936454 285633847300261670 241718687176919154))) (.seq (.seq (.w4 272542580807632234 69034055329186774 336437769946336282 169382173737161430) (.w4 343757738567995710 213574294894613310 285493821946305826 64390199207729734)) (.seq (.w4 108581603061340642 142503130282792886 71959418665503966 141655003133445942) (.seq (.w4 381058262619462698 204849605703438330 315748848081376962 155304104222593854) (.w4 50315118099535798 46515211233204014 23574257296539658 163470069522436134)))))) (.seq (.seq (.seq (.seq (.w4 85645240755228734 236657231475052490 146584611884044282 203160755843305426) (.w4 222440889788733118 92542115339803026 92572172600019330 13307460229865097)) (.seq (.w4 46803879974998738 314939607576154566 314906502035613365 160093246039986682) (.w4 167554235695828946 15270461028405798 282675911843840198 92818540513265950))) (.seq (.seq (.w4 143625929178810950 216105967514750766 137578636811771034 71708548602203314) (.w4 285633847290431966 9370671734260998 68472282265883290 315748848052930410)) (.seq (.w4 169382173787361206 343760831003955518 168962143127804078 262408678569744310) (.seq (.w4 124456761224400726 136589522885480206 86487071515151850 124521966166150286) (.w4 13309229756390813 67204764177598578 322929951963677882 155308987533823994))))) (.seq (.seq (.seq (.w4 222440889788602538 254246488360686274 315749359147623770 255132372718131126) (.w4 257484279410530801 142642386108350666 28780969183093974 352017675257038)) (.seq (.w4 275080047444688902 146443552312987966 275113123117863030 47358175587277633) (.w4 260439663719284902 165300533108612242 275075799741303238 163466594878947846))) (.seq (.seq (.w4 43424080212601234 334893565956785306 135745042067820662 81282911273552350) (.w4 312368820484114698 144608072297423538 109003291528600658 315749359282883930)) (.seq (.w4 336437434937708374 222440889786766990 168959703631861934 169382173737166378) (.seq (.w4 210480922000822590 146720435020341918 141654448953823190 46233835061052846) (.w4 222867933901423030 142639610233329850 173326323946819514 371618615893099958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 13018937119016418 211459581672620034 325178770923917230 313634251172024870) (.w4 122096430781370402 123219156531087342 115056403630982934 313501411952758058)) (.seq (.w4 214136437251575338 169382173737160698 227225070985220414 336436627478088914) (.w4 262411564808871086 11339483653180774 15412166216984278 331647893457141918))) (.seq (.seq (.w4 222864609803052058 118265990770660158 118581687072919194 227227209968195642) (.w4 240706965786397830 283658737907076878 148268982008226510 145315337310513450)) (.seq (.w4 150945841920419542 140251330406191822 119982151346753534 76393279970284246) (.w4 15412166194168213 50464707203665846 9360453872723154 76355200623510530)))) (.seq (.seq (.seq (.w4 331095371818143814 221877682086941126 173325018197727398 76393279970284246) (.w4 371627695315944513 323460291015017182 314201555911902210 124205212328988354)) (.seq (.w4 339393441890245642 148270747199930826 211886737672308502 127159879217776542) (.w4 242426918906302498 76354500703356134 169381959038997206 115482039259435326))) (.seq (.seq (.w4 169106359489989766 160098997233061222 213573032120619202 173325013901974818) (.w4 131522985058999470 125333328418376946 86628358754861762 227086468082244678)) (.seq (.w4 64391134446062726 218217798694407550 50494008548205950 337736198630483153) (.seq (.w4 211884079088078301 127160347377601786 144615167567536846 36099451425465726) (.w4 118997762037977754 222020184873830522 213996640614815906 169382173737162694)))))) (.seq (.seq (.seq (.seq (.w4 227084333496865086 119982151346755898 120687556908492122 213573032120624322) (.w4 35122062095392034 307870971838271526 16124652914448310 313497043900239990)) (.seq (.w4 144049210957701678 202876751028882642 169388242495280782 307906448314798274) (.w4 148267732123852149 9509347634513822 213574307712929806 80291201256582))) (.seq (.seq (.w4 160099568432123938 262411564809130178 23574304836067887 325177795808399910) (.w4 145315337353503462 213574307712930246 121499736167746898 141653560000188490)) (.seq (.w4 81881443141090 220193724261144814 123358373604955842 239466302329690170) (.seq (.w4 33565906042291554 252836660933886882 250451017170358314 123358373597482186) (.w4 313496374068582458 354029676768069534 167549034335109386 143910616644919854))))) (.seq (.seq (.seq (.w4 155308987533824454 115482043554402194 331095208586972294 204992159954965070) (.w4 328412344291328271 377251504042091306 292808667484328486 64391135503125886)) (.seq (.w4 144615867649166770 354029676769780430 118997762037977754 341787246099632854) (.w4 119982602519122510 144051753663925382 155307501575152986 150945841920415686))) (.seq (.seq (.w4 262411564808868558 166424629296927039 6970888838516694 14707508110360722) (.w4 41458681695508118 81702636803133690 141515893327595798 368420716254790926)) (.seq (.w4 163469279310324533 13863705664754882 76777344502535342 178530956507026378) (.seq (.w4 16260641122750714 180219836532200426 181345775094535166 183316160062755886) (.w4 186834644520866922 186025451205104822 0 0))))))))
def a15 : List (Nat × Nat) := [(539,190835761491301576477609515121528089005455456105783326),(1936,3164400083283720119883155814760477),(2535,40213893513475941230035378285082452107),(540,22107654475292259330976792267695049274289105551439),(1717,12857067680630881253398699434349866282521291751247708035104847),(657,15865240331123015426187),(884,5192928284428092232722463642214539),(2634,6957708513272513179782801341488575169539938551187083824364363850553868292),(2485,42374051288192225253838124079689908363),(328,713252778354554808996646234316850570903566),(939,42374274414504906050778871897840042123),(358,7068203892128181484133798409174584478214016770778006687368532666400030734),(2399,94294808008735538422836665809694302271890989005324302),(1796,135520553091965233177718787508190337938483207375447353281188562445066245913670411961102744017090742714373),(1103,4868335435928496112077347670786112),(2617,796739593431300543837110752257834208340864378983241980262663407164330839627784203),(1321,1484837615431034036057351168427952154093405576871966331523537594594248522094770741044177465167004086448239261295426818475796483133308225286520849)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 185708778971796645 186693915621266574 187960522952742006 188382705384100950) (.w4 189367833413227582 190352970062959646 191338106712429578 192323247656997870)) (.seq (.w4 193871334260020186 195700895840801730 197248982444610474 175716790968325010) (.w4 181908553265911534 204005197930636178 175859452742801058 214983078519974350))) (.seq (.seq (.w4 335593065796145154 371201080852424006 40745124287153398 76349491446194) (.w4 338271454767284230 268185276606387602 145319739651724814 143910616835364910)) (.seq (.w4 322364721253258494 200486661939205670 141376938333640266 50601911284731194) (.w4 78463862187696102 76916711846775342 112240107675912138 64672438634219294)))) (.seq (.seq (.seq (.w4 174870935843440426 220329836024501086 45532896233853770 168962143271583878) (.w4 213574320516174278 49333477361163554 143908460659812882 77727589943939798)) (.seq (.w4 119138598250154262 141656665057170271 67626972419791430 91692868240478130) (.w4 26257489959161782 203863588531799418 148269067882277326 44695480691135326))) (.seq (.seq (.w4 211108394239110 160093284913194042 173179023572930482 45532896137906358) (.w4 169660972957499526 194331295212049094 26107338832544401 161926840658891354)) (.seq (.w4 277468337109011346 81840977797389598 213993474968325342 119138598328012794) (.seq (.w4 168955498783773498 277505660435498346 165296714815963793 142642386063135270) (.w4 356703543053061010 81844173357385698 143908374725856478 224970835848530102)))))) (.seq (.seq (.seq (.seq (.w4 213574316302865210 249882062970721731 148268209153839062 48767285877740994) (.w4 218220057802904978 155310353354660414 287317126838292434 70160436189401806)) (.seq (.w4 63826665084618534 64811595630184210 45533183996664058 168962143271583878) (.w4 169804957342699974 173783621912171206 119140801581884253 260856936863405459))) (.seq (.seq (.w4 194292627461180054 236375258290003830 150945347999831770 173179023669007054) (.w4 160094049319593058 376543267390986166 40886304135654022 4016007024419930)) (.seq (.w4 71418863878158 326731328487098102 57492374251579662 63269968705557146) (.w4 155308132828779222 169801169280107934 168962143271583878 173783621912170950)))) (.seq (.seq (.seq (.w4 26252530281554053 215122424552689622 321947246098976614 5700334320298214) (.w4 194298095054028806 213997997641506338 343754951155453946 160094049319593058)) (.seq (.w4 64389542049155550 150946241427867426 297706215638636470 358113932973643754) (.w4 5136954964119802 174871317910454422 40754994253731478 169384102227673522))) (.seq (.seq (.w4 45530538195486902 132648280514429062 213573663365859434 77619656420398743) (.w4 125756696193599938 214138619162986370 135743702045757362 104783529053849382)) (.seq (.w4 35223605611925178 20626041442075130 163468085228274410 221098667347642) (.seq (.w4 5559850230158998 69595953161633794 104781373082898550 141375976195166874) (.w4 78462694005869882 141513505253820362 213574294691841294 109144569026285634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 16265026182385634 16969074564206494 215429123998130 222442380256422358) (.w4 87048277690878510 141518410106341158 203472334172259598 106054633357644637)) (.seq (.w4 114351603843928058 15833498179903619 163468085531967510 160093185900224642) (.w4 222158439907923894 62710045484751022 109141937385178662 69595952940391930))) (.seq (.seq (.w4 58055414406123638 10068938986029654 218214560307676170 169384102371465790) (.w4 91692018024386482 64390057425177638 64811595630184226 141516151054997754)) (.seq (.w4 327707385674925326 213574024261867698 106054636478373154 304630646518911526) (.w4 283379333197795446 217795697897182610 236378934918320202 109427810466864846)))) (.seq (.seq (.seq (.w4 143908400437334858 343756054915257038 169101274184095918 160094049319593058) (.w4 64391075381053918 64530112057116450 213573745092925690 174030328017820962)) (.seq (.w4 237639240348438450 87893376918293162 85781863804899930 266632160427312074) (.w4 174027017563482478 37648641842948406 76929507070010 326308768384094074))) (.seq (.seq (.w4 217795698036384702 160093284807677890 343754951129371342 78463862187302382) (.w4 123921319209406342 116743690122890894 173184344986552110 173745233371140290)) (.seq (.w4 169804957342699838 123962551034385094 288445199787691897 64391668086544354) (.seq (.w4 64672438843410210 139374101652375338 73537577747947538 80011394655881259) (.w4 78041147303725098 75371949713464606 214138619250546746 73572998197350322)))))) (.seq (.seq (.seq (.seq (.w4 194296570206556277 288443726707494338 119139444454000390 327715468803384874) (.w4 78466035440752818 64389859921563030 131100928282920738 64954124064065302)) (.seq (.w4 288586959444576050 116746915745698170 173184344986552110 262411577735188674) (.w4 141374004913152007 2604444803964583 106048513099597867 368103842221724198))) (.seq (.seq (.w4 215122424243226086 148266950424858626 326310108237991782 271422071211893850) (.w4 169384097936248866 327717732203958194 88880609579047090 173184344986289958)) (.seq (.w4 213573942575698114 250873314441010466 140669174860941218 63967144926058422) (.seq (.w4 300798853915941114 323177201178577862 323915736867481938 46515211231634978) (.w4 73544634122436906 286476146154210026 250869097780019322 141374588991768670))))) (.seq (.seq (.seq (.w4 169097636506707498 160094049319593058 81137122749384886 169382371425325374) (.w4 224970844438727926 213997868797727546 4300959964568866 321946095047741558)) (.seq (.w4 123923771795904510 173745233371144198 64389374574005494 327714107200440106) (.w4 150945841985688378 155307454247408334 213574320614611122 22308357723757858))) (.seq (.seq (.w4 55528075293563078 28503720162296814 268880786160685110 55250792473364194) (.w4 60307102576346866 351850208495086 42715126982967310 271419374092223850)) (.seq (.w4 50599518866706446 222304880927376654 35718393496934078 335311590886550053) (.seq (.w4 169382173737162130 35438670858883778 219631319812214901 90989541576087630) (.w4 216105971809978926 219662982270228738 0 0))))))))
def a16 : List (Nat × Nat) := [(1239,124527661378481262534279313),(1380,329431551048399503045129733983367343456390),(2080,1356858755916888640783985647761),(1961,1020139065046653625346301337740),(522,5753810060713022921006469898335775330421293067),(1782,168385269241802589881380304319053636129357916762013726),(2035,1020139065009841209139067609245),(1234,2832521348674349273147013902871628638478401540),(253,470636048705792491320335834214737558383065073946381222483097014366396198705922053),(251,12856914418353326417278106091733955594183820111549433477586949),(1560,3838348215744677167787831985651530734167157704709064834121959573024613290224318876588823047036933)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146160136026653677 55382093736904218 36662126454441714 139542647824650226) (.w4 63830822839061674 255797031683033494 56089002301397566 213996528686277746)) (.seq (.w4 141375976186646982 343755664106917178 169097636506704042 45533879810987710) (.w4 262411564809523906 243128377069705315 167556958550043090 67345385974212546))) (.seq (.seq (.w4 169801169254419770 64109261073225654 87048531191470570 143061591847116931) (.w4 86908729863903710 209495377349382130 4584437705019350 64396336740116734)) (.seq (.w4 224976698689521442 50599475858706886 233559043846115254 109285453649352878) (.w4 271419369556216950 42713842786310086 55240763407402738 144617624127078406)))) (.seq (.seq (.seq (.w4 213574294894352062 358144221328351363 143061591931946521 86908729863903710) (.w4 209490511017873394 4584437705019350 225257301850787958 55247283440130314)) (.seq (.w4 109286561723778802 492591946861098 42715126982969118 271419374092229098) (.w4 142501592684498958 169097636506704042 204848020811358182 169804935851347894))) (.seq (.seq (.w4 106054636478240694 142638245611767682 358109242940139030 236376417998669590) (.w4 160095423706500130 287326073079665350 213573745088991950 96165592450800930)) (.seq (.w4 100139711659837750 72273641654781734 246228231008232870 148271344376682446) (.seq (.w4 139403074341899650 143486913867878458 268880786262393642 60307386052978998) (.w4 117589901830063598 64105940978565122 48766843277345970 119845099133540842)))))) (.seq (.seq (.seq (.seq (.w4 215684614236211294 141375198856419266 157417356821204282 169098022991370338) (.w4 222300044893299826 204989308104677054 262411564800480074 97745203130699651)) (.seq (.w4 64953256513184054 83534294471085306 139405423833064762 146016821489510622) (.w4 166431346423695074 41456899094679530 46947482339967998 122094029746406658))) (.seq (.seq (.w4 358114757734507030 255797031683032854 63271519157033534 142501592684368598) (.w4 50601911171491370 169386335568859866 204990403255014082 219625654574977866)) (.seq (.w4 139721881305552822 67346425328507865 250903414600304898 140527041674941081) (.w4 26255996242828710 203160755788514670 227790489354735994 64672644793178170)))) (.seq (.seq (.seq (.w4 41447849864923322 80432207120633974 42293571608838146 233563716945511614) (.w4 214136501864303950 222301642783264690 150946112527081446 213573942575699646)) (.seq (.w4 106054636506422562 308993508657926694 365715097438200826 215119216056535282) (.w4 335317307415924582 119140818895052274 202879276411725354 63827154726622910))) (.seq (.seq (.w4 269302560704240742 358111063906783962 353753101441070 236373046440953138) (.w4 222299748540289218 204992159954965186 277048577013623283 167552332967904886)) (.seq (.w4 106054916895869090 157419195152664450 292074692972451766 143344329594046554) (.seq (.w4 165297165794446243 203018205770357274 129415019552937614 275219333447361926) (.w4 307029991456314066 43703300486011482 141092529835411062 260443176860195034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 80581431382967018 225397682631935782 236239404256139522 44967536669165066) (.w4 5841127627490530 46515004769632258 135323619843704114 208786767724611758)) (.seq (.w4 125328681481608678 257909253717037090 139686426236099134 204990854232606978) (.w4 173746616463988362 150945841985691622 155307454221587150 169801323948484138))) (.seq (.seq (.w4 262411564808868546 148268209067955019 143624262704236074 59466040590275226) (.w4 268890256847079138 169660973105874282 222300031990960582 53419289442583966)) (.seq (.w4 62559654007209998 72028788686858 204847827680822450 45535357295989566) (.w4 30717618111058650 50605617582638858 112948034379387610 210477520388693490)))) (.seq (.seq (.seq (.w4 308432736386226118 62559117096977066 144617624127209482 222160913726117566) (.w4 65837968343634626 169520694999587905 376688266646721374 163468600777976406)) (.seq (.w4 115899819247869002 67067836372029342 62567226065226890 45529872415786530) (.w4 44976955556434650 204853269143289866 119141063705826110 168959746506297358))) (.seq (.seq (.w4 42475545397893046 240734241997916713 125752182183108578 141656635003441702) (.w4 42436877840754198 343755664111371786 75649846764703634 215688432423868826)) (.seq (.w4 169384102224400578 353216308647874 173324468535231674 213574294894352562) (.seq (.w4 143908396272651578 366560414567603490 133914170558849214 78745010649630486) (.w4 48767354472440166 160094070646187122 133953422313198286 23020679094536161)))))) (.seq (.seq (.seq (.seq (.w4 381329717218971630 140670656849056294 202875136173871298 493313788417678) (.w4 173324468535231678 69034214293838002 163441509240869242 42471915929152086)) (.seq (.w4 66219438771602021 78604273161013014 148268208889733478 133915021008512190) (.w4 157417356838374734 60307386348013066 492591946728106 217792566792094898))) (.seq (.seq (.w4 75654631583065050 213997933216337034 169382173722089414 222164615937462194) (.w4 204845461049120942 168962143127803586 148233420933240758 160093215964997146)) (.seq (.w4 135604299260465858 210475003614403258 128988623878983570 104507925510424762) (.w4 336578056375570982 61996541113471094 167549889051560034 36381759579160590)))) (.seq (.seq (.seq (.w4 208793433489868086 145314907813649906 143910616835364910 50598762911305922) (.w4 328272122239063902 204990931586193582 45533463215412030 213573225398735554)) (.seq (.w4 121530392589927975 115899411417996034 139445182284109750 36385629659927193) (.w4 4584437656781546 338266807565223066 122375513287100226 64389348757014710))) (.seq (.seq (.w4 133913410456853610 119139169549878542 173320263508633130 54403756042819762) (.w4 150946258594238782 169804957342700238 55423394205340358 143489112941595597)) (.seq (.w4 78041310330685446 78463608726429514 233135212195940142 294776845026007038) (.seq (.w4 213573431506969482 210476549656876998 286055733439432562 75089980610906026) (.w4 86491946431325067 213997868859985038 173322497040521158 267360434))))))))
def a17 : List (Nat × Nat) := [(2544,544492000885885379371360935579059529851018),(1782,36540050065228826090152447321737116923976609431582),(153,116708145237522349893738325037730337184654533495043446233987869881258133823493),(991,1551053872351500943760784449940754305420512646754501640197),(744,133595638178366549352767645),(1234,345766766195599276507203845565384355283008),(386,23203847624584503459844258994636407825850820001856),(951,2509114260739632472647608186686686514324701215),(393,2832537684720649370743835717366951553196883999),(2274,31583850589800881922342813624436079882266972751057573459802721763722995936695726893187102),(2039,1483631550162625333166624808618447292914335513593929916446)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 291370545991458781 86241270514911634 74721742882261 307028269258048874) (.w4 167551224768301442 64953256675838354 257625051342112002 72273079190889414)) (.seq (.w4 77765852809077002 133773196981635242 91693615507114974 255933087581145270) (.w4 148268209117534690 81137268788241290 63271519078519162 150945841985688278))) (.seq (.seq (.w4 142500342781252302 50601911171491370 204845461049119450 168962143127803586) (.w4 169100831917147658 306985337862821814 338829980874900490 64672606151581354)) (.seq (.w4 292947790071400222 26253870364822470 4584437656129494 308432577452770458) (.w4 217795697879752178 150945841985820610 222305353425818318 67067836483044766)))) (.seq (.seq (.seq (.w4 222440889788733118 262411564776100546 212165872082789371 121529078272821402) (.w4 68476212191627242 141377324796808414 67070928897379642 106048311045298063)) (.seq (.w4 142638245611769334 338269028063323670 122374920575977282 63827163307772086) (.w4 324055181789824806 150945841918185182 173320263781651150 262411564808738994))) (.seq (.seq (.w4 20487059801998858 283945422868913814 254387363302413010 140670656582854554) (.w4 50601911097299398 222440889787032222 356740866379678718 5559644054167509)) (.seq (.w4 234961861757665755 324470788356899758 356703689023226602 166423456542557182) (.seq (.w4 297599252509168218 163470971542507434 77765466243928730 80574426396174626) (.w4 64389348763307414 286057704885132394 157417356838373462 204985811845981178)))))) (.seq (.seq (.seq (.seq (.w4 67066702642484926 169801323903263390 169382173737162690 155307454221587142) (.w4 222442380271620050 173783621912171202 215683514595746557 57773381112202763)) (.seq (.w4 327427302146114922 14848271025636702 143625929178808518 54400152488706334) (.w4 169381980567313526 168962143271587766 137573551390003654 173184344986289958))) (.seq (.seq (.w4 166388372202000578 143625929037643974 219905801271349174 143914340499656050) (.w4 64391599359594566 64672438839871266 236375142400067370 92261672252378483)) (.seq (.w4 209353390142328790 327426370296022638 6966512116499758 14852883834536378) (.w4 85783328228707350 10073208142366594 236377053586330266 69603563806852446)))) (.seq (.seq (.seq (.w4 91692614819843318 64389383110199774 224970835848922922 379644660046832738) (.w4 81702636880724098 214138619162331414 119139453026505158 213574294894614702)) (.seq (.w4 78332752138166 303083225914869246 145456036197244198 217514167223263586) (.w4 214134470164158498 119138598336532474 144612947075209386 54400152552540026))) (.seq (.seq (.w4 343756471577939274 262411564791960270 70722716121206131 53983857399009182) (.w4 145456036307997274 269451097842980546 217375688770391410 78041301804058730)) (.seq (.w4 114353059791833142 169520265436530870 230461208656678986 262976232704907666) (.seq (.w4 67346425396272766 119138598336534466 287322366698393918 119702411569861326) (.w4 137433887667589962 168963637832386334 67386080716068790 168955494372148573))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72276711503271862 140814173149764903 70572781798178 27233638434415634) (.w4 262550828997740030 152922222685128462 143625929178809694 163468987250051490)) (.seq (.w4 64246970844120870 224976698762793626 143909367105783306 141375976186646982) (.w4 222442384453340474 343756492955783094 91551873032851470 233415080922910098))) (.seq (.seq (.w4 148267083768208930 48386519787573954 133069904656406341 224937752930094094) (.w4 145882449083834322 59463412197691374 133072408452343762 44970801163339534)) (.seq (.w4 163466603796039346 48766839085142522 16259532878971626 379649844038804442) (.w4 67347412971099838 112241877258014530 233415080874150442 214136501864303946)))) (.seq (.seq (.seq (.w4 169382173737160698 222301642574073778 173745607022547650 213574299127064106) (.w4 62285926153559330 283381304579917098 31314698914830142 274091199932597570)) (.seq (.w4 143486200930701914 236098288951041318 146300774770477218 70161428592797950) (.w4 85782297439832202 214418552271734566 138276543161898978 335588848393195594))) (.seq (.seq (.w4 173187480552413434 119138598336532474 141518332944125906 127301492929136570) (.w4 72560665962418842 213999157206780078 217802191912239234 150946125521820222)) (.seq (.w4 321980197150331586 98449302885698277 83530471825671974 27237087165877006) (.seq (.w4 34129835241574362 33425825800716894 163466603706648966 10204896124801530) (.w4 142638249778939502 343054755558785486 321943174524250662 167558908504117366)))))) (.seq (.seq (.seq (.seq (.w4 217795697902159638 124067309621026486 160095423659968442 142501446567137990) (.w4 173747213482403370 150946112527081446 148233884789708726 160093215964998182)) (.seq (.w4 218220508982185415 135884018659565642 343048429029759410 121530358300610678) (.w4 233415080908754754 214140371488542378 138138318140150214 169388057820859846))) (.seq (.seq (.w4 262411564808736962 26250777988340147 148271073912884986 131945220315219734) (.w4 124067159279082598 69599157033832246 169382173737162690 343756054915257030)) (.seq (.w4 173748437540082370 30611290654279611 166422103652762374 295623391660413530) (.seq (.w4 262266691243149322 150945348064452966 120262659959230386 72446922284798678) (.w4 20337617441981065 67629351805190890 167552504702504854 169663434091469786))))) (.seq (.seq (.seq (.w4 63826665099823286 290838179498362642 169379545128570298 157418207289612230) (.w4 64248628509872198 213573745092925690 29063155982638370 31032639854936838)) (.seq (.w4 141798098572087898 161921029549525946 26391051740842442 169663391000760278) (.w4 314162206694117926 326309128848873202 60448385533387187 209071915078845902))) (.seq (.seq (.w4 222304125145915254 353469609976243 18794826297710390 915757938581382) (.w4 87893376961024506 31041878412959878 142501867512074234 169523482514233518)) (.seq (.w4 31074318319554594 161921050969311293 142638249839102410 262550828997747122) (.seq (.w4 343334091476242682 140530692256765922 286199043565228150 220048176416366866) (.w4 220087148870703186 0 0 0))))))))
def a18 : List (Nat × Nat) := [(2039,181107366963211100240066504958306554301824221185695774),(118,5753810065864653587904893589134225428789264401),(1234,42207857201611239808008268734020517952),(386,381650602920899041474767694101396590082106696172953604),(105,26127185384560501200364556014777713464435011690510),(495,120900256595215486096081032),(1865,1020129090855212467993451929753),(945,1718883386392902540083851484308550274334916608347167870155266697322501),(494,326708460960134171977682245286727218888735),(2098,90469610347266533895374156669888286875985753645478764203891435105606481043460),(2156,849340353350619131513225073503339035888853823303218453964523007393796),(1563,60791123775473594836576866882850978293629126186754202331505106452913077911131224014590499745128719097953916840082205630465245619442995909562515033545927712569110196873477992046596)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 236377053655930877 290838179498369226 137573177757601014 78463948043258098) (.w4 64952324571335134 146723051475765014 64248606967269162 327714107439780566)) (.seq (.w4 213996636252606262 169100977918252998 146584882450599226 150946112527081446) (.w4 109004854925396226 262411564716200314 339080022223819594 64251141139924774))) (.seq (.seq (.w4 224978678594078594 44972909666707766 112242341021288114 492591946729710) (.w4 42574380924863642 233417649230775486 75372581044298714 214138670704696866)) (.seq (.w4 222157761190367226 150946112527081446 157418207289608450 213574316353070634) (.w4 27237747432332578 143485092906206110 90854988858591558 167552328674247406)))) (.seq (.seq (.seq (.w4 85781563016943542 79734665836792135 236375258353964982 306741665947886331) (.w4 225254638888754882 214134886778872570 217797454571835314 213999157206780374)) (.seq (.w4 33426572971148442 22029765714582102 145317828354441226 160094062137907774) (.w4 204990669559765166 224975822446829251 22562544523742450 163468098135196626))) (.seq (.seq (.w4 23864365217423042 148268711404961802 167558908648822574 276626179959623202) (.w4 213996528697547326 287322366585147846 81139768546628302 213573942601649498)) (.seq (.w4 203160755956423970 225259894674003650 138138103580006726 120263510502869086) (.seq (.w4 150943080269023490 262411564808868558 69635174821073214 81172822582301049) (.w4 92542245261478441 68473068215798146 167551293581987599 222158263722124818)))))) (.seq (.seq (.seq (.seq (.w4 269726843278923950 214138511796803570 222440889796727502 146720645286696898) (.w4 77761927204376558 333762679623454538 63826415976908978 91411796943505182)) (.seq (.w4 141377324919097898 230461290188049722 358530690920783907 169662678016140710) (.w4 339145815678326710 72271756216967161 59466040590275162 130641389421266594))) (.seq (.seq (.w4 63548149389527858 131385796271607882 339108943228242634 108582294579381866) (.w4 161923469037084706 142638249778942202 148277417579577806 60307386348015374)) (.seq (.w4 230459125427666954 269732809154566542 215684614088624230 160093284807677890) (.seq (.w4 119138598345183426 67067836531811882 168962143127803582 262411564809390338) (.w4 255934573866684175 71426231757376686 269414669057066994 217798682903123858))))) (.seq (.seq (.seq (.w4 114353060004306418 213997868742544790 173324640144136134 219062059424913586) (.w4 64953836370337258 297874624397379358 284788902880152718 64390959417858530)) (.seq (.w4 119140818884827026 775496271499334 22599007685121838 122521074112833207) (.w4 71848444223229166 348681480415807474 167558444606882082 49334968760470542))) (.seq (.seq (.w4 115899411404231206 150945841985687670 222157761216189134 203160755698735278) (.w4 169665830569580226 62284302738102198 308436060578579634 222440889788602538)) (.seq (.w4 327990252308039675 40604184877537070 261008609289242290 358424845627496622) (.seq (.w4 498901309922721 52008873760728466 57924413637854650 146724004948805626) (.w4 34135857012484046 271980309559188978 91694208453123366 143910616835360950))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119138598345183426 204845461049120942 41452367979288258 16259846519849090) (.w4 26252530262550042 160095681361421846 343759323473318594 78605823666849787)) (.seq (.w4 97855778199641406 142779275160652558 99612070572393378 88605400861706789) (.w4 99576152003387362 263395322669498658 352863796140630 230044837332059442))) (.seq (.seq (.w4 216111289054858734 98449431599847906 214138619097319206 343755664073232306) (.w4 81141417719175342 210477052302398166 152915634205167810 26393220746117582)) (.seq (.w4 173328685916820006 213574294836549810 358674661354872098 122379258720359002) (.w4 353808724592822 57779754838596066 322228334527317354 169382173787365950)))) (.seq (.seq (.seq (.w4 173324468441386298 262411564809394354 243829680786022975 165304192412092606) (.w4 32440989671428078 352863796140630 204989037509281074 22067119068615206)) (.seq (.w4 165297221628265381 78461156445062066 233139683256894598 22029851528201302) (.w4 166431492454940962 143625920535270042 161923469037078522 142638249778942202))) (.seq (.seq (.w4 41457663917883854 160093031471191954 142500342807335106 210478216179557930) (.w4 81140318352249662 169664202760193978 106296127599482806 112946213191621162)) (.seq (.w4 233140830197450922 72693302946237402 80433933523552038 75930166407143390) (.seq (.w4 157418550876506026 169382173787361038 168965845339148210 81137208719381322) (.w4 213574299127056314 137439276794617122 333765982563272478 112945487397854706)))))) (.seq (.seq (.seq (.seq (.w4 214138619229313010 222440889793843270 236654470008310923 283944353258741398) (.w4 73962723491514522 121253109522304982 243272421646206946 78183400961280558)) (.seq (.w4 63826415977564142 233136762771407138 241724567211416682 148270480951675766) (.w4 119138598336534466 210479698056384466 203160755698737822 81141950394078914))) (.seq (.seq (.w4 169382723449065302 210516106372911298 145314907855986745 123078728408703050) (.w4 106054040532223766 142638245611769334 160095427992954390 112948622762386986)) (.seq (.w4 213573745089385154 109010720828398882 138137291728032122 173742553311547150) (.seq (.w4 169382173908210370 155311826565534406 67628192351294147 208750944513495034) (.w4 204704096357391274 63272889469173762 143909263774909450 327261234176659910))))) (.seq (.seq (.seq (.w4 209212523713201898 208785694161545587 72213475950606 206820046540703378) (.w4 327683451085466050 328560361934225986 328593385962278946 222867813644443233)) (.seq (.w4 1910167568852090 211108380345446 14848271039529398 152922673635468034) (.w4 160093284740172050 127438845871198206 299001318783389594 373175623135726794))) (.seq (.seq (.w4 169667960776626554 167551469610930726 141375241718012350 214139688611943110) (.w4 169384097967705218 224970835848531234 213573745088993598 315365535143365946)) (.seq (.w4 14884353391405585 325743185305607777 14812675446997042 1759220773887398) (.seq (.w4 141239692725915722 26252345846736130 292245919448762294 141375692712255794) (.w4 49332005234610174 278500038 0 0))))))))
def a19 : List (Nat × Nat) := [(2238,309813686749700937165069980301419351335843767956619294),(2179,165027303583429835642519690),(2056,47249578086539414100574878560461855026539362482921991670473505963554547298545414290899036),(2409,15129908694545177023182536757616924217175112018637871942561153639699251264),(1846,22107665643362533047652350030963412730340174815248),(2477,9341381824502290549378463521954503851673057565729499306475532),(2546,466920295562378405303249483536087639868290800525990180344472314844362574661910545),(1871,39216688468810595504090479674858242187),(802,2843689418781689397205056428754974194552160335),(1200,4868335440160843312394570119577664),(480,1138975868836473447672112849053),(2651,12756419475798448562160983027994582566431734939376972128837660),(2652,31335006690740834763299125830184950280343891635929244010823556326028348404722575958220814),(105,47136237997286387044511700379823468660684748980228),(12,25812680713543180487211980861268404003136886351549708028223502),(2124,1382053086417474929597881051537694237540032985258519822866870512357946153165058280845342348464677068759006320414800961581)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67629351791305009 118296935077317810 227368278003091238 155307454201269378) (.w4 251572673713478566 169382173745420226 299039986548413142 334188981001453973)) (.seq (.w4 24559862399966554 24594651463483822 71088449192357 81848257741128378) (.w4 333341030022320046 373166552051950314 299006898075013046 143909259472339922))) (.seq (.seq (.w4 144049133783814598 167551495453084882 119559934589344190 67629351893929274) (.w4 224970835848531122 251574795459828030 168960523904292802 299039986548412734)) (.seq (.w4 176138294747140977 176979640186639190 177967989471908798 179516136204604366) (.w4 181486508287792122 183175418279171118 185286545031107694 187538400680940702)))) (.seq (.seq (.seq (.w4 188945831431312610 177405417487144202 176420285121107250 175435152766604622) (.w4 174309304398452086 181064755378066854 196545234851797146 306461290584415374)) (.seq (.w4 197249377399937142 205412615772247766 2052489893059694 498639296463978) (.w4 46942031892905994 195138590248338738 371205650538895150 23574893004266126))) (.seq (.seq (.w4 1764817268441090 142217965813434878 127446714321014682 180361609116323834) (.w4 200205174077334474 200909806413092418 144614703721287678 214139688612596866)) (.seq (.w4 118297553528098262 227368278003091238 36385049723083758 305054757620586063) (.seq (.w4 4443339135984090 36386771959218746 138138296712237786 134756946248273766) (.w4 148276352389287302 77056135030968698 252140837835313046 146446167875854530)))))) (.seq (.seq (.seq (.seq (.w4 167550043771052338 118293348732967358 64389348816653718 119560930971420434) (.w4 249041851284655234 143910616835365870 169382173737161942 119138598386340550)) (.seq (.w4 115482047849369918 123608427805086402 235671583659593122 235704388757430814) (.w4 240740130398080197 140251845746298406 125893159116703666 123358373597482498))) (.seq (.seq (.w4 163468098191300666 143910616700623402 227225835510632642 213574316267341682) (.w4 173324468564040235 169801710596987798 148271408724509406 140528476133204710)) (.seq (.w4 169382173874261486 119559938881687550 325173969048244950 213574024239190050) (.w4 352337850663477791 160093284766385926 164879128035135682 204713458582656950)))) (.seq (.seq (.seq (.w4 334611502637852646 143910599588120850 5563410856615202 14823588957192438) (.w4 77761939953360294 68614050655964542 122232894755114906 118010340402990278)) (.seq (.w4 127160373341136142 49329265238282310 52998992628224550 325173969014424822) (.w4 150945841920413730 227365808468726470 169663455396300658 75653592067286210))) (.seq (.seq (.w4 168958878966025542 262411564796022074 340802135495057951 347270540850833434) (.w4 338827597143937142 36804401804808170 160094075108403378 141375967613882562)) (.seq (.w4 140251841582534654 242882752391746262 148267079297869797 81882042016139542) (.seq (.w4 371197623376486785 312648332570461862 242847009681511066 113931461577608698) (.w4 128004828134972414 118293348730867202 64389348763307414 307306965285539242))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169666234443436622 169101261386094534 144048455153162166 112803143576262970) (.w4 168959003479973154 235704848294283366 332075393158946345 221872863126422406)) (.seq (.w4 31877296670448694 325173969000530470 271563765241324190 70632919735350) (.w4 142919510176242826 226099441660920554 144470607495106466 77621528880810258))) (.seq (.seq (.w4 240172232696206174 145456289591791658 113935653462675518 72553759458532350) (.w4 122374856151469258 64389348763305814 218218464414338474 213993466396220490)) (.seq (.w4 150945841920415686 119138598386340558 115482043631734782 112803143759105938) (.w4 75650048700390690 218222514476715435 64952298758802714 227227209849179306)))) (.seq (.seq (.seq (.w4 315853607677399054 148277541956556962 174445665284065554 134197299146198398) (.w4 122374856279793414 25403728740944054 218218464455495090 295059621359590470)) (.seq (.w4 123085037630852282 144611417930275370 150945841920415686 119140801663144654) (.w4 115482043631996926 155305865242414994 262410203321535622 235243989820807483))) (.seq (.seq (.w4 59895198239228650 71517687055842 34421704356861666 169804892918187618) (.w4 295198885539285090 144048455153160186 112803143599328466 262411564809392162)) (.seq (.w4 14821630621323302 77761939953360294 352340775640698238 325173969014425058) (.seq (.w4 145315852757569990 145457371912276150 211746554239324058 295198975759942378) (.w4 227368106410316154 113930559559241618 115195681084346362 307446032074213206)))))) (.seq (.seq (.seq (.seq (.w4 216105971809979570 155307454301411266 150947890711563474 168961082214519502) (.w4 62110341576857526 45389457107124226 63262624196920926 164879128169621278)) (.seq (.w4 63550136934832054 34832728326996198 221879035170071626 43146251713587002) (.w4 5559334809044014 29036623571526302 31456681952215062 104220489000231922))) (.seq (.seq (.w4 325882131948052702 36525546743861914 209353398531195906 143910853126464490) (.w4 218921597889352134 42292463643334738 136590210001437463 352899275807065594)) (.seq (.w4 204991008913948850 27800943410093454 152920796598174786 160093284740172050) (.seq (.w4 219064581582163890 213574299006865998 54787100106759458 56367071471797070) (.w4 323768423765182026 222899798530660146 284229882551273037 55105527933245634))))) (.seq (.seq (.seq (.w4 260997674338157746 165299424971395050 144471410583212754 77759844012330842) (.w4 164877676425977334 206116333244190790 229478936679752730 295201170414045106)) (.seq (.w4 219344364472045946 113936379337707558 106894320845792610 102953207312485578) (.w4 63826424579688278 116604559001585446 227228073232109602 187677720719199366))) (.seq (.seq (.w4 144051749473160402 155308132805710530 160093499514360518 262409438841870262) (.w4 335591064542417351 267614281989037210 147574928252118339 143910599593365646)) (.seq (.w4 63263440353927091 12455553483575491 242145164657238442 37648895433184966) (.seq (.w4 12494843894497650 202596526066181385 213570343355360314 376829359235895290) (.w4 188715350 0 0 0))))))))
def a20 : List (Nat × Nat) := [(174,211455471634686748671467670224153901381838909660510233103421358094),(614,319902315201818952864067787879004897378443),(137,62536154051018753817544597132074512584849759549429211867054809108),(814,5140666174230343583263348390200315394651209867),(2215,1738979096185297934672551251777823822346435427264165137549624722202638),(1583,1260516564278940627331155979145630730639809653170095923595511425417223),(1137,594279228018615224965364514880),(2384,815633014493484706054422442788738316720397886367815613789423780233295),(2028,190088385868476803280759457693684067991060382474297360),(1072,76775940031380364895068232),(88,212280383481579533041540165769727718694553463030497958034944344068),(280,46953572574322203759152133955318973252515211239438),(1439,12756296861934951393232405538551644368133070104095993876439068)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150941336509421181 109853922649253310 213573461540801578 269306469132341202) (.w4 155130421040320546 12459977296521686 206961372464227658 146722188370319046)) (.seq (.w4 37648895267251514 285486134751985666 363603493931782186 317858153908473838) (.w4 214421009179019718 335592941285218274 91694276922379994 72552715841113742))) (.seq (.seq (.w4 224970822963628502 213999518210269110 222443664280721350 173183997286881326) (.w4 92398479830228454 102494291141003654 234259505824729962 227936034069614778)) (.seq (.w4 212870014681682090 85781713406334966 173184126017148854 147811762409905638) (.w4 335590471679027734 154745457767289410 264239026190485518 173183997286881326)))) (.seq (.seq (.seq (.w4 378339768335932902 112380849513244166 150384962093255046 127300350622898166) (.w4 217799327229874018 317867293475904279 115903886600638602 335591360746161942)) (.seq (.w4 164316281442475446 72555082388672850 222443664280721346 173183997286881326) (.w4 72589678344216038 67485753901262833 90849585715683670 83389150221773314))) (.seq (.seq (.w4 112380840869300698 92396779004693622 336158506905835854 138559942184213270) (.w4 142504770892662798 173183997286881326 148093237386616294 143910599595074446)) (.seq (.w4 157248733192586286 242140603341413262 143906012674071962 76919684088011142) (.seq (.w4 264243995328317682 64112456642534946 64530112057116442 59884950360234234) (.w4 233274875956992791 107736988033847698 243973260463671566 2462912488736230)))))) (.seq (.seq (.seq (.seq (.w4 147432511597519970 88737531319751010 255238531296071722 85788714300936174) (.w4 230042440753023554 269306469128019098 145319623666633174 133773441622150614)) (.seq (.w4 271420310380021542 270825209288791990 143484697756371750 288169583187657170) (.w4 53133412176439518 141230076007092082 327708785678427450 107737092409074746))) (.seq (.seq (.w4 164456267065264398 154745882967216550 214416945871136862 144189093925820386) (.w4 229901707411916582 257628139600422210 222443664280721346 173183997286881326)) (.seq (.w4 343753529498869222 102531856957938978 203867827645907926 241436426179124470) (.w4 237358256044576666 71708209460349250 64388644365077354 112378890894247710)))) (.seq (.seq (.seq (.w4 327435724620237942 227926293026376694 173463526530420914 212870083398930654) (.w4 2469398090291098 217798051559708598 72554610051715898 80959316656465450)) (.seq (.w4 81560808671612006 215827426080528718 138559349691324318 343759379176554566) (.w4 262411564904159278 72589794423804730 71990337284421 63271493561024518))) (.seq (.seq (.w4 147286332219131294 2506308972255158 50596516544586801 371622047579317346) (.w4 4574769419714562 143910599502135366 5111684569176242 16114582027576538)) (.seq (.w4 160797341555958186 335592941285221426 217798051671775170 269306469124087330) (.seq (.w4 146304755196334114 37649105739385678 72325182196706 63271459001929914) (.w4 150103487063206518 212870083398930654 213579268457699318 269306469128015866))))))) (.seq (.seq (.seq (.seq (.seq (.w4 260585034554904610 73076743016366 142364188195226274 112554907276608234) (.w4 160934862033984153 3310764992829102 73503588218111354 327709730568994938)) (.seq (.w4 112524331515323450 262409438841471046 2506309045391814 16403826619781917) (.w4 5282133446297042 1477917623395406 26247548024726842 327716495218378142))) (.seq (.seq (.w4 158123831788381274 80572287395107154 230037389798608094 257629333628197254) (.w4 217798051671775170 269306469124087330 343753529672667170 237322024883655110)) (.seq (.w4 146861534110353650 227927650211007610 149538217934262442 212731300179415258) (.w4 143910599765331070 173184126203272482 160091107195166182 86346505797412059)))) (.seq (.seq (.seq (.w4 82404636507318458 371617619459384022 212728005870555086 2889750666221474) (.w4 368637862302650522 80583407055210766 64390538495593558 112241576494827294)) (.seq (.w4 173463535192843322 336157982980773786 72560305056582650 343759379258085370) (.w4 213577421626480818 145319675308088610 5137418929997839 300408504688640150))) (.seq (.seq (.w4 85788714087025574 142503241905146434 213574037127897514 36662354387700171) (.w4 45529017730793626 141512036323630414 300439484470204586 313923667240748229)) (.seq (.w4 124205276654929610 171348585846085286 209353394293120410 313778707921176982) (.seq (.w4 81567160897182606 222158517252723078 230042440759840802 76916840782568602) (.w4 264243995328317682 63967145014402594 59884950220898674 224970844438727926)))))) (.seq (.seq (.seq (.seq (.w4 327707372793172174 222440498894283178 155590526827171790 107879447837513654) (.w4 124628283780304418 43278506397600202 7389184167707782 137575432501657762)) (.seq (.w4 211108462528830 115903882423506894 229896635056066562 335598533528593506) (.w4 257628139600420790 72554794633990470 145319739822117690 262411577735190574))) (.seq (.seq (.w4 222446091049308614 166284621977919011 139121255811328274 342488395458225074) (.w4 117589171754833846 321552491331128722 87476954072292881 166284621977560958)) (.seq (.w4 152737574646385234 341223175157391362 113929210913433874 299984084885116946) (.seq (.w4 215684592707503998 98307929560516422 141518581959035986 321552491467574494) (.w4 97992319324851705 163194259678366526 269868379649419538 98311666312881670))))) (.seq (.seq (.seq (.w4 115901051949222994 99857904958408998 34973753587339802 260866510564560878) (.w4 113931281055029446 142219073983289362 321519776556982570 50597058007729422)) (.seq (.w4 91554127978633142 9218449583443026 321552813590121694 55944871784416789) (.w4 172342737758787386 146723077320151570 342488395524941286 222301642597144502))) (.seq (.seq (.w4 341537214677585298 42999638593445709 208932345625641718 265789053973372790) (.w4 146722510410423706 270852670170008374 142501098842032566 91551735689451690)) (.seq (.w4 82403626975693906 262411564804541010 144468342947811366 47364472045897270) (.seq (.w4 162771042346009454 288302735753810722 341223145092616466 59884950332705774) (.w4 35819362608974118 11900965696118694 146724091045418738 143235628299127606))))))))
def a21 : List (Nat × Nat) := [(2275,702385013425357991424061621680576686850052),(630,37819187366868346760346787096949799309531108868126),(592,8397474716031974196679594021666846),(2583,17363405480603108158406886381451168149196007878150849183058817872448554186351082355515915043969794078),(2316,104501592688158265788697510789949206704363600077216152317482868767),(17,51476810418923915453215983035341622311861796292956853553205791262187591511071511927955486),(626,6496577299978519320178978456125562311964107492983480560105908150895126415849436594182),(1928,1544935115982325622190987775833743810242865793559222091840),(894,148707174052606756505026732),(2284,227959129592951511061400090315060756234495805522758316948758799909914731279843558171971302188001088024663106182591941894870922320209061783655117290794475524),(2426,67641667434559208932224744991771380552802902922698872768258061759820921522597043890159620),(856,754253487418450693723930459922053185487518550465365697823900750476436563810979110476884247098144849939896727154242029381980394749956),(49,158857376011154544186724048588015180155868366338482015797383348523672761595861081557427274155127891128329447535656964),(1017,48010560188526949619162002573816649372660543343980755109273353427598894715943207311344387728944170035615551502181880090105182416707099123716)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 223710503538723909 298718997806123446 216809577722872006 168534197038026774) (.w4 164453814859401150 91554127978111922 269305502671375442 26951695032582278)) (.seq (.w4 56648524887164110 59893793536804590 351906301804546 115904105768363218) (.w4 56684860337757474 322649490639622941 36381128536428814 50596516642499030))) (.seq (.seq (.w4 56651853597974862 160095410724997414 64109656210217130 114357217454660074) (.w4 224970835848531458 222443819070718086 213011064750290 362901385855476826)) (.seq (.w4 160089118627670270 91551873188963882 215688028601523314 64109351381180482) (.w4 214140152553871850 269305502810316066 14390635047747586 142219614998698194)))) (.seq (.seq (.seq (.w4 327007907375685178 41456443842701566 15270079770464158 351987610878114) (.w4 327435888054304774 222164615959223782 91551873128536238 213576966374491934)) (.seq (.w4 271419459891697606 7428221346454818 205125282460018189 212255192066746) (.w4 61582089404219394 50319989518309546 321489588259194630 2322651791034102))) (.seq (.seq (.w4 48484088360796174 142216699020510554 39346107485593898 222159011028214882) (.w4 64108720029243566 114357217454660074 224970835848531458 57211178483778966)) (.seq (.w4 52573910863610307 53417043028547782 493257691825506 15839219065619646) (.seq (.w4 143906012787312218 50320431825624354 48770425326997406 314202750103749059) (.w4 48202609089119294 39336770137687398 50319989518443618 356101857819821418)))))) (.seq (.seq (.seq (.seq (.w4 32867308126929726 270853679454034722 166010212041558806 172338021954815298) (.w4 15411775085809858 351846136874814 15975004195328274 27098218184647642)) (.seq (.w4 168534196728694378 242570215968149402 48766023052101502 91556515915044790) (.w4 233415080908754002 115901614527289286 160091729906834722 100559609125962179))) (.seq (.seq (.w4 113935601922942402 231025842229682178 213573616141673990 122233105005350906) (.w4 262407106552073438 11753292127307583 299984084742506302 15837981974923134)) (.seq (.w4 160092429986499154 91558504558044714 233415080899452994 213576966371482010) (.w4 271419459891697606 64390890829585698 7390253798983458 148137281204814275)))) (.seq (.seq (.seq (.w4 213571069523208726 34551879159484410 16125517343429302 213571129435427394) (.w4 382881474986086394 172478338540306890 15844235347431998 143910599587987666)) (.seq (.w4 91551873241518534 233415080914001010 262411582077344318 57499399741873698) (.w4 299986754996372438 156969169619460282 213580823189855158 382914358483423186))) (.seq (.seq (.w4 80223739126497 222162344092705198 372181269413012195 277193845859621066) (.w4 341363083856642518 143910612540005878 115901614594264334 57493194628078882)) (.seq (.w4 156817252177745678 355715700529365530 35963223867328026 144891123367743474) (.seq (.w4 294776728861999574 222301642595833782 262408584035633182 63263045143038246) (.w4 107737318679086690 157172939049210222 60306419650070173 353005553255778))))))) (.seq (.seq (.seq (.seq (.seq (.w4 322923470593523726 55241369186670270 16959427858204134 314196449241137922) (.w4 34552984032586426 294779499257860090 67485753953163190 160091407951924446)) (.seq (.w4 143345927495422350 262411564737964674 87053173936951750 382918387007817510) (.w4 168262900894601717 121817094480660530 152773088487610318 242148424360202158))) (.seq (.seq (.w4 157277800477691898 161747355140036534 139122050380277982 34976639805362774) (.w4 81560662445723630 320252954417111466 92401786899343538 80433611548463058)) (.seq (.w4 122233895303580018 230183199726438174 214138606391598202 59884284526139378) (.w4 262409438701487150 368101484366696819 288302993380020794 117872304589311366)))) (.seq (.seq (.seq (.w4 314203832380752338 78587298125750 50596392174560314 327425773150603014) (.w4 99856260975593519 143482936929882650 215688209069967406 117026933561593766)) (.seq (.w4 47362822876499826 233976231307575762 83389210398755402 108440723822938230) (.w4 156993933410631802 15837762908656162 5701489663608486 326309867583373314))) (.seq (.seq (.w4 343755707162764378 85078266352703666 233415080908754002 213576966371482010) (.w4 262412260636956614 64391483399150934 63263045265983266 71985945675823)) (.seq (.w4 327708442123502938 57211277269735602 70019720335527882 256501195790551594) (.seq (.w4 262411582030159190 245204685624514546 246366047927600658 502375926400754) (.w4 42718489902907402 16396723005105258 321665092679312346 140531177644567090)))))) (.seq (.seq (.seq (.seq (.w4 148129494330051082 249883750718968182 343755664096299586 91551873128405162) (.w4 64109351452871402 264242462179793386 215688209070495670 48771876998284702)) (.seq (.w4 206683461115283034 38212055788099318 48626273253654530 206824198502586126) (.w4 60036283672363374 53128404001817778 12914410519725538 327708725583218005))) (.seq (.seq (.w4 57211277269735602 100419292717679711 16400304844639510 142216432780387222) (.w4 277186836415716286 119840297190229462 156993933229236790 142501502428451362)) (.seq (.w4 110974303519311814 64391483360611618 64530112057116450 48767470350047482) (.seq (.w4 382878585498043994 256220425233309762 214139211795598898 264243402783004658) (.w4 271412472099182518 262409438849470918 233837031495340403 321662339364495046))))) (.seq (.seq (.seq (.w4 207659708316068178 52566716906252627 142222857830337090 48485905187416402) (.w4 42573105260201270 47641544927020222 384847488689051326 57210182152291286)) (.seq (.w4 50597057720157546 222158474172370938 7400402682447814 256220425233309762) (.w4 214139211795598898 264243402783004658 343759598396708790 162765974139865135))) (.seq (.seq (.w4 260857740109615298 1628056954020546 352137975627834 331657892140875778) (.w4 213577357304079418 41453974428389370 162799144276664746 167267499220992929)) (.seq (.w4 153759303362219950 259732501506363382 352026302153654 322923470593523726) (.seq (.w4 48767302824433342 168534196871562646 140530722266884274 119840791064812478) (.w4 164458874090096910 143906330397577618 68653510 0))))))))
def a22 : List (Nat × Nat) := [(2323,12756615576855029846726130080511210751576861490401608999346180),(192,23021260195673694288995087689235221084140158074884),(463,437994318762496900771003512385597808920397323615786668173012993338895403881020347723580432413),(52,3855450510997990127193118139196937869041316656439838025266246896593735710308091289629),(112,517283036565139924715466812763372278489092),(2232,23020078205815883421468547405023907647482235420706),(2720,167473558172444706843050619716950065382540782705942649373107981269902669641454881929024476958341672303206857191964701),(345,898782856528153828067314827268),(91,4114830514858786292154992103538263384165777437),(279,2609407712305877689776789804894914831014182916),(2644,47499954920948980245927194098379643779824376519778911913117851898136853320690254674673669),(523,14229442020020025486317038227184206639691419520161840961586575336481963778363969437447674086861739277205284498685757152307511990433630140241789176376942132677820445)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70023680195364909 230601761343474218 64248628506332450 290552770551945466) (.w4 127867827397659766 215686735914665758 213577202647898686 73721750236503330)) (.seq (.w4 270854358051787021 288164386158346706 100562189280322262 146720766644653122) (.w4 33997400137466606 211108388996582 269311176513234018 222444853891237278))) (.seq (.seq (.w4 339531091211883027 222444854157836562 270851961445974983 259731535266515750) (.w4 42718790551011498 204852977346609902 168397372140225478 249883699232180606)) (.seq (.w4 107737367020636682 164316281276008718 7400402665804174 343755664111374330) (.w4 85077948724615338 127867827262130730 233415080899452994 213576966371482010)))) (.seq (.seq (.seq (.w4 271419459891697606 334427683509968162 633625803424190 309272548668932098) (.w4 155173941080950330 82409202087563162 222164615957515486 264243402770028718)) (.seq (.w4 156149632811074974 377644726772373430 85502759429538910 249880675447017418) (.w4 143905471596662874 64108719887290322 215686735936166378 63263045302557246))) (.seq (.seq (.w4 92402169270702422 368103618072651306 154885851603079502 34130462379286034) (.w4 327435355173359598 299103389769077074 154604861938404098 143764149694827798)) (.seq (.w4 320539446168855566 57492305568138334 85499289385111866 90850543547518922) (.seq (.w4 107738204775189002 92405021073672462 156152965693900550 160093284615131474) (.w4 287322362403426258 256215984224143914 64109351452872242 213576966371875306)))))) (.seq (.seq (.seq (.seq (.w4 271419459891697606 133774592847846690 7430768075802406 57503008637257453) (.w4 159808807481583886 143913077931708770 160797491799988394 214422936546154422)) (.seq (.w4 159528432095928914 36381738235531618 33848373149634546 34552808140636182) (.w4 369795376447689150 154323507206097474 204427436130898398 64248628388632182))) (.seq (.seq (.w4 143910612579981562 287326073067737542 80433611542173622 64109656234461738) (.w4 214140152553871850 321761309564673314 321837969186163282 61999246662501405)) (.seq (.w4 234862850145453782 142499475151063557 34562411487726099 65233756746226194) (.seq (.w4 202316923544339818 22174372882749122 53411356491580726 37367643591606286) (.w4 322923466259236594 158084525389584062 90428975297014246 164315563963787338))))) (.seq (.seq (.seq (.w4 22205687576467382 233274875994114265 22168145168109970 202316919361050550) (.w4 343754083546766822 372185022104048070 63271519364914650 156152965992482154)) (.seq (.w4 90709651330109778 60307386060579770 46937410553054702 42715126943907850) (.w4 204849670171861978 225257228664116854 213576957574060298 222164615975604218))) (.seq (.seq (.w4 127862802121955502 264241848002086686 7432185599563718 379680733241092645) (.w4 110413050095538285 32725788942074874 34552816484035042 133074629034577866)) (.seq (.w4 213580724391184962 269304476306444282 322923466259235766 147886695656527550) (.seq (.w4 156855300267380973 5419198739972562 57774205909672526 41454524123779018) (.w4 156997167324663494 213570626923077498 225253642451226618 204990343173707382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48484247525328278 204853269143420942 158087896938910522 147849278093729658) (.w4 107882064564262838 117133287781898498 110411624208468778 26392602095193474)) (.seq (.w4 48068683706597530 240313996700616298 48768359485080730 147849492632637530) (.w4 42713842753799522 204992370510202262 202316326600119998 119707685940564794))) (.seq (.seq (.w4 213569364194036730 222164615975606210 110974303519315954 137433887667588214) (.w4 264241848002086686 7432185599563718 252421466440798453 243127277613426534)) (.seq (.w4 260583630886342602 71088443430718 141511688431281698 142360361274906550) (.w4 2886190151567954 157249789905937506 236516768801164258 22698720783568850)))) (.seq (.seq (.seq (.w4 71088497432382 142357900095857722 327707329714914682 249602765524015282) (.w4 143910599588651178 252382164386516946 243128810977034818 213579139741061366)) (.seq (.w4 64108720029241338 92964148562041322 158688134835644263 23155601088646310) (.w4 60446766303347334 322928478678227590 63272846171899058 204145961198096862))) (.seq (.seq (.w4 222158517171857254 142362504481539870 92959625869987742 341042826285614458) (.w4 143625873346200846 237498851890499958 492591969011442 322923702521889978)) (.seq (.w4 204849670171862546 49329561284449910 91556520282888118 23193036216665886) (.seq (.w4 142365545295970949 277187445394473630 270854358095432466 341081681780608070) (.w4 99857935129347554 34692278610629226 140430404904488942 358653393436717)))))) (.seq (.seq (.seq (.seq (.w4 207664544551083718 222163241569423254 73205646825646 2885262401283618) (.w4 267762646410039770 277185749795275726 9228787355026078 277217755884486790)) (.seq (.w4 277187308811921953 160795095356482658 99723348871126727 107039976214564810) (.w4 34270637280793194 99750531830321134 310408167791207453 23996147648891666))) (.seq (.seq (.w4 42291630283489282 326582834269455546 204849670171861978 277188653225285262) (.w4 143904788526073246 80438254521094598 127867827262130730 213576966374491934)) (.seq (.w4 63832514990381042 125892339877611282 224970835848531458 214140371383947214) (.seq (.w4 369933218092260642 154885851602161998 143482932485627410 211108438147494) (.w4 142216432731366458 383444022325223722 82406092385879310 50596632593500754))))) (.seq (.seq (.seq (.w4 213573899695884038 107746127998721314 262411565008490782 383476986306700842) (.w4 35681688731980061 156012271465211410 160091729947595042 222301642783264722)) (.seq (.w4 7392104805632238 233415080914001010 214138606384388506 262413330103080946) (.w4 62286746494278998 2885262401283618 325994910322336866 383445650155570330))) (.seq (.seq (.w4 143910599502136294 324331442706224935 16114582011716050 50596516524269994) (.w4 160797844067132514 107033619543562022 369227568939081898 142501098762735542)) (.seq (.w4 40435638681934002 326309751661594006 23573531484816666 41447991336043146) (.seq (.w4 252417515194879310 35115508863277226 158301278528667730 71088393888469) (.w4 203725140428656598 2889948334462618 4830897185890 0))))))))
def a23 : List (Nat × Nat) := [(2286,2698696457384213508071022914014692610946252879),(644,129968307128042668787286158),(2697,356561189869368498175724363781),(52,103678840525978552225198702000938649218659022246215618395808202796),(1117,71450690505292024546522194576866230302),(1793,1434537060644341943911546868036431660431581163088978878468),(2521,4506031574142267046159138367388349511815881381409563560378448045458422751687993248583402293272580),(2423,702360751444401496331421128467260438052868),(997,116709083713267066581765193150650900344335358258500944434534139592993423851524),(896,7013023625400801624333540783840249550268287296576565432073064841919135808),(2724,993160384755186761230981178637472384359740392997577269252),(1481,7012983171493007469289553988886203696011914092184700377707207994865065988),(2047,240801680880438706293459466532156469156694457095763045570397765588837624309328380720036579808246927433732),(1124,132381071250408145155212554957686714798340263334642607794596639372672460371624558229538294526716718029942341217861636)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 35118347911238033 26247642733121939 147564800640222362 158265535695884766) (.w4 60878993683481978 775660657910786 23574270230855682 222162124766773254)) (.seq (.w4 50604423653038254 54542088242502939 30893323950694042 52570707061310950) (.w4 141099586447282034 102530140198078490 168394730619604902 119841259207989234))) (.seq (.seq (.w4 262411564805853582 143482928119614075 50604423766547738 34312770952040922) (.w4 165860730038723917 172157702803882514 336015231081323762 18648428056482410)) (.seq (.w4 266486934721335566 13018937384566934 211108385326566 48916269748790162) (.w4 249882238962303950 80433705895792594 233415080898267690 215686735936163790)))) (.seq (.seq (.seq (.w4 64390542937233982 63685661369239330 107737036551952634 304631179390554510) (.w4 222445601180943514 148971432585266590 1021393933244342 16400193176404498)) (.seq (.w4 23581631760237206 70413846644198 48916269748781062 142362757801254170) (.w4 26248806493262298 5319357937025146 165862143039309849 5282034564800018))) (.seq (.seq (.w4 76212083768758182 215681247003093694 64109312602474526 87050481106622954) (.w4 327714107200440102 222440507484479914 160099383562144014 236375129452907854)) (.seq (.w4 94330348714532130 313778609039671934 343472668567212558 142215852795567038) (.seq (.w4 26247672858477518 327708785714733482 158264212816334986 142501592619098110) (.w4 73115262153991722 256215984217852142 230605497933172274 215686735896190074)))))) (.seq (.seq (.seq (.seq (.w4 102957536777411134 129691556231973290 73155175137216278 237498864681425853) (.w4 288199540466721318 23014868003392017 148971896316437194 42713842770583550)) (.seq (.w4 204851633021846894 160091124428641934 91551873128277546 64109828162260942) (.w4 213576966371875306 262412260636956614 206815561346162006 44834745146353974))) (.seq (.seq (.w4 212396913526442 52567069005381634 50597057690141418 156012271245264250) (.w4 213572989085487394 222301642707505146 90392503415021090 23999008108646358)) (.seq (.w4 42716484153581738 123366263391455014 203160816016625610 173180247730886278) (.w4 126178041205430602 343755664111377522 64109828008908970 214140152553871850)))) (.seq (.seq (.seq (.w4 7393062750854434 142641784736353795 173178551302036062 379648027197342351) (.w4 143910599477629066 24003960230058242 204853269143420942 154144227902952250)) (.seq (.w4 155173550026465470 147292246276119786 492763790905682 202879341089850558) (.w4 225255635258381954 107878938013016766 122230734239895394 233415080869825066))) (.seq (.seq (.w4 262411582030158398 222164616072597958 314161485193484462 63262555483734786) (.w4 90848005176200707 234260815769708422 150380826086412474 35962850000935427)) (.seq (.w4 98448336567601378 91693276189624110 59613684491951666 353276137637554) (.seq (.w4 62418379647811598 12877486927709514 204845903335064938 126175730595867322) (.w4 234258604138104418 264239270851446534 151791868937443498 230323937137201306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 32697954457946690 321378231548448830 230464665987387202 111509083921387590) (.w4 87472560471477350 339678902585862714 64109394238312150 67485723897439150)) (.seq (.w4 143910599564134694 230464666096966998 142218524204534338 7818839011592574) (.w4 263953651527647386 137292801108709302 81568625271572714 150240337578496162))) (.seq (.seq (.w4 313072482048741590 208931624227379702 41456765951743798 2050501275753166) (.w4 15271638848832438 70379482972322 327435724849217542 150660535707828994)) (.seq (.w4 234121152023170970 222158474157296150 151791868937443502 210621479116151194) (.w4 92400747637054806 222445601277415266 102502069408829610 143344295212944234)))) (.seq (.seq (.seq (.w4 107878079038818078 321374340537559123 150660535916890018 138567140533537150) (.w4 212731141265889274 92397453412474198 213573770915942354 80857434547463087)) (.seq (.w4 149818726747148070 146867495814500282 33426620423545774 492591952233826) (.w4 48767302838977722 269305782031156630 142217841306572478 363175861320361050))) (.seq (.seq (.w4 382458597943086074 142501098703882818 212871938883655850 230602938214324218) (.w4 210621479116282258 215827473384545622 64109063514263731 271984784846426174)) (.seq (.w4 150663821368036322 143914082792184838 150103027667114162 213573770760356838) (.seq (.w4 133639228212288519 271977990182603626 493313522339786 322926764833573858) (.w4 202879289440282130 23718748672826374 222301642597142750 150103122156525470)))))) (.seq (.seq (.seq (.seq (.w4 151786452831506382 122797664637917110 120271434593536250 107879513356175630) (.w4 110833840936750427 91410937923965142 82409219236368558 146866954427892454)) (.seq (.w4 313785571203816686 352563162973862 20628524220612610 4714987312710210) (.w4 222164126202931858 142360550261201070 58516242938660218 110412259822738913))) (.seq (.seq (.w4 110834356343742450 243128596096550678 26111144262306086 267050077928230870) (.w4 492583379085634 204853269143422130 149816841102104206 146582322617847130)) (.seq (.w4 142357474890160122 256501101456199858 210620139013214362 213569364263114742) (.seq (.w4 262409438842001346 222164616072597958 87611673152167458 281971894006123306) (.w4 171354508738235558 146720758222231974 9219359955296678 70725404860810250))))) (.seq (.seq (.seq (.w4 82403859143401806 171493021296037086 122233302592063302 160517893970268986) (.w4 230183199753443254 110380400884517442 166849521643883274 35962905836982662)) (.seq (.w4 305901067889607690 70766063716006 34552807894361522 4296833538921126) (.w4 230180700070814122 142501592619092546 287320816101959210 110974303509618006))) (.seq (.seq (.w4 114354107906073698 173184344986289958 114392401826222286 167974532516224561) (.w4 209353394351833734 343469842500625110 160515497077702918 4756407997497426)) (.seq (.w4 4719522766072353 327711860949453394 379540339484596402 343474193280607753) (.seq (.w4 160515497081897094 213574140071314406 209357030870450298 378936381282260722) (.w4 59919705109366438 326309871925665829 100562163523749210 3069979069506))))))))
def a24 : List (Nat × Nat) := [(1862,808894672376564737360736916055742233149776538577679931304145412259851),(2047,2636190176652709294896026890340725186854547583904612851717),(163,71452089966790434083943370138170269725),(896,1544930619580101655497663943366051260561862819854562861060),(1664,23204148715955979143921445706971790708212205305900),(2717,57450689539287069844295794118676427168834229136640060090987471315352202838060),(2580,21645016249883797063321564320065721152052127673069161910845574),(1534,856081985623084380009869585480378375274896504871653230079436246065181),(854,5172623587369892536396350661804182),(415,31832512187626367040686676642287399616209483544214727419979589282117812146685523764944900),(52,1544935115068831327933053702110185242333450920857594036288),(812,1007911342766976710481332494013617684246664885214796018658073994676592079829966852),(2696,796743209338847214605494135390905176646485528038348811946261024239000783935479812),(33,11871812609917968048944826992323825794624338851464608044452166164975542276),(425,212282743585986843675509760013447541622060200197466769272359452676),(342,85407645127502652441561370471870840866),(714,40924900667355000488436363627997439818728045281320)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 279298023203343145 171493528105191078 63156667505381938 54678230312230353) (.w4 206818216771130118 73820524760241902 72836742099962946 205132278784397574)) (.seq (.w4 47500626808084278 80010733156369454 249883750913345654 222301642595831802) (.w4 87049866830219206 2891984076343078 157840750455490830 35125584862445702))) (.seq (.seq (.w4 256497562263425586 222445601377817402 233415080880181714 160099383621523398) (.w4 262411564792355390 206537354845986134 165579877852063054 17526496676094874)) (.seq (.w4 23292554978727622 47500626996567130 48202591931139118 2886190255118510) (.w4 47538903573795378 71088393888469 162342142559069730 119840413156313674)))) (.seq (.seq (.seq (.w4 4292637423242230 35114091744923778 327715069319778866 343756200967213882) (.w4 215685434471684274 64109312612829422 213573758036679146 111014702106221910)) (.seq (.w4 36381875738313633 140527771576893706 242569494495695526 115899836638503246) (.w4 51021731331772318 153343288391402923 377537647639856126 42713842783688326))) (.seq (.seq (.w4 42573100977292978 377392392021418970 213573530328175270 139130172166276155) (.w4 35962137108648010 307166112006083206 107738204536115118 167981709453887758)) (.seq (.w4 148696782294288766 230600335382742442 213999178831700034 287320330696462330) (.seq (.w4 91552190814164978 122234097186310890 151370382341113630 328278410208157014) (.w4 204989389709185802 42152125649326546 62558833668456462 204853269143289866)))))) (.seq (.seq (.seq (.seq (.w4 157803819091171498 148692444401314278 225260170639648842 143906901547620618) (.w4 91554484468387794 233415080914001010 264241152140974654 240317087929178054)) (.seq (.w4 142641784612265522 49055164613464742 62562815096071698 322923470554333866) (.w4 171632753821818342 222301642783265222 91556318372237638 151370382341113630))) (.seq (.seq (.w4 214140152532631762 157808492182314274 213573886799585146 237464145268381954) (.w4 163893145286935922 167974545425373870 16125925016018478 5982075559416198)) (.seq (.w4 42715126943907850 203020078528275418 312934343152312746 138559349489739270) (.w4 112241877270468594 233415080869825066 160515853715315262 222443883196911822)))) (.seq (.seq (.seq (.w4 262411582030157994 222199800444686790 318601006953997149 9368301033038809) (.w4 300095879395346018 274232118087719006 141512036548946174 170930423531638778)) (.seq (.w4 213997997746098182 148556482921435338 317828098607355830 107743272675514338) (.w4 125475135384783118 63967144967604802 122374387978930654 64248628447086730))) (.seq (.seq (.w4 64530112057122914 256361197190977786 173184126179809218 251189296342175946) (.w4 206679248926218885 325746771609458422 3318671837562034 247739862985409914)) (.seq (.w4 53128408601663218 315613951805431134 157698844749139970 26249046997014622) (.seq (.w4 144336016105216994 256361197248518534 143910612543934498 63266244956462422) (.w4 64391135555556090 64530112057116450 213573753682860282 12179997092913251))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206673128364114882 322922190909019898 36389898797131686 140527436590809354) (.w4 299989358952387234 155448947645030586 140673637383344890 14678200060939486)) (.seq (.w4 233835682658322126 342345768139556006 332071390166843830 208924816496197634) (.w4 42574381147690766 63271356102411454 141512616181567438 208793983551308987))) (.seq (.seq (.w4 342343942611207466 42579401874413242 271982341057220506 35118429367373778) (.w4 70993965261847 33857813705589666 322922190846099846 57491549891010158)) (.seq (.w4 325037612470440610 63266395271794682 213574354961761254 99293388354921495) (.w4 36666790943727938 80357020991942 234121152074425822 143910599555882546)))) (.seq (.seq (.seq (.w4 327324532346785746 36387858563278757 327290151192823394 205697840071245906) (.w4 160374716938000570 91693864699496198 98588571305445802 63967144919638082)) (.seq (.w4 64954124250847290 151227716404578098 35115508863276998 142397671615566146) (.w4 157700012930834589 82404636450688974 63268031644503262 91692662108525310))) (.seq (.seq (.w4 64248628456787350 236792767689985290 64954124250847290 151227716404578098) (.w4 32688471229536182 60277146220037130 375005326625801810 63271356010796786)) (.seq (.w4 166705966672030115 143764441852087574 9640567374939038 375001834813727146) (.seq (.w4 107738204718698394 2323201690243458 57500522050420758 85503146265740246) (.w4 264237454265880522 171068347833061330 70161247950541562 98588571305447130)))))) (.seq (.seq (.seq (.seq (.w4 112247013983717174 151229296802596638 148552845137613626 324196619462938331) (.w4 15130450416182314 375557990017078970 170754077542263106 214421799377641346)) (.seq (.w4 57079172728300038 356308392682530 23863364430135318 22872167604486834) (.w4 143910612473553066 118293593595908558 117447394745059754 218217901718046486))) (.seq (.seq (.w4 64811595630189910 163754602655455482 151229657631885582 57219909055780790) (.w4 23890916900405258 208790280959370269 238902206501559650 371764387137519618)) (.seq (.w4 23863527881515490 279329801653520134 321099874818925137 167835843822159990) (.seq (.w4 146298365103120902 151230495060205162 163749573146382798 157700012942758650) (.w4 117874190168130187 260583819979989926 20623164077967478 222727076174955074))))) (.seq (.seq (.seq (.w4 271978024633704194 81560662410986162 26247642641797506 133775979922129894) (.w4 218217901725519998 123640789337184842 122374856120012042 63826433181944686)) (.seq (.w4 64248606967269158 214138619191695610 151226780138278906 171068347828474318) (.w4 63725415624676090 107040766289842849 218217910502363122 64107908188015158))) (.seq (.seq (.w4 225258379620714494 264241169476557066 171071311351975890 82408055242692534) (.w4 36391538390698578 167833743442116874 294783824308932994 115901614679331582)) (.seq (.w4 62277057205078310 57214129302084746 107038498719991186 145036628400345066) (.seq (.w4 9369940514932090 140530765237260674 294213474154256962 163749139429266082) (.w4 71567806785986746 233415085149587238 145037208242168290 8379))))))))
def a25 : List (Nat × Nat) := [(1467,34349302961262108688587753087354709676561781030967),(988,285869814282172655170591476761965240123426997541519415),(1121,309813504061978573459675350212391286264097891418701854),(1578,188590712288675699210577844495872221887968090174062656),(2263,2698703266188772685169031263546929803890344070),(1948,188580480684348545575137469802336071681498812657147908),(1559,66650267004937057629528432309503733942480293067966530820421853188),(302,3825014766367703039107601850241216172589399780100567466385878653590463629238485499908),(1470,6369137167629134723148576859611165),(2664,139057791165251320462794607224665545036745467187911163680209059874),(169,225257960410548649171023584174511276824359507182501892),(1984,56996167751018737926766840715960685632936681516199529384161576298648243896324),(452,856081985522558792032903407231262590188260975375861516557259947704324),(1869,856072934494210656766317331394077645976234881802916664356543775965189),(2094,640591053202425785032820991081306168932663602889044398260512945750146412039329672200897018976744773737730561153079418885)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 263115381154324665 142501098763258450 171068347833061578 294816109542971318) (.w4 299422152659634737 318282294669680978 14144545200481290 334608500444827546)) (.seq (.w4 143904573967506766 202879255049080786 327566510647613066 204990669551767586) (.seq (.w4 327604508177274558 285911925088396105 229760965651926422 63973050455099166) (.w4 213576004323182370 125505144291268546 116462735046543577 91552538701006638)))) (.seq (.seq (.w4 125474345173850798 327571316733840374 213996348324776326 325736919090666838) (.w4 213574032835285026 26256931530446450 63266395266288006 155453551835812606)) (.seq (.w4 9370511691978678 107735601804022146 362894373397008370 160374716769307202) (.seq (.w4 362933315868496194 294223180814029185 256215365995270702 127862355451514102) (.w4 64389374534945322 123499102599452930 218220599136947634 143910616715958858))))) (.seq (.seq (.seq (.w4 160374983055973718 148554674738235142 155449772185559226 153160190757901042) (.w4 334608465968833442 325746823140541438 171071311351975930 204990403302725558)) (.seq (.w4 39624911077286923 48773741013303302 167831209660188050 140537650101946750) (.seq (.w4 142499526943775678 202174622614098242 230323851312828542 143908508091357590) (.w4 91551873112282814 236797947420805866 217797798221517002 72265222490859)))) (.seq (.seq (.w4 307723237742675546 163749573111914494 64108062777346794 145037208316877290) (.seq (.w4 148551036944456010 63689964996599994 143910616795383558 155449763685667018) (.w4 136415032393798394 116750622411267998 64673074344954998 64530103418947358))) (.seq (.w4 224970835848922906 290836778265579590 64107908188015158 92959273641379838) (.seq (.w4 214136381460384038 369053172833783762 123219225426202442 91833167569422126) (.w4 163715682659535406 90428189303710246 325736918967847470 142504770896203298)))))) (.seq (.seq (.seq (.seq (.w4 202172694264221898 48767303038570019 13025010163718258 143910616986495462) (.w4 204990347468805746 157698844709918403 85504279952003459 90426613100253130)) (.seq (.w4 160374716881373762 121496532210618690 5000856042801442 643173505770614) (.seq (.w4 23010581516059826 163749573111916866 122235321162469838 119699190278720042) (.w4 148552303977503210 202738543361986462 225257228714971962 107879758242453770)))) (.seq (.seq (.w4 155449772285562722 213575918325928690 262409438842001346 222199800444686790) (.seq (.w4 283376863400371101 213573719303328578 222301144381591546 320780536391080114) (.w4 327715889610948886 143910599593627790 222442384438136846 9791044882367718))) (.seq (.w4 205832990103773046 320847635757471918 54966933814972829 61577034197438902) (.seq (.w4 55100622968784610 37648435628802058 63271291587335878 213570682661963358) (.w4 222301144438870010 168534338536511255 255267530934262870 335275046048178565))))) (.seq (.seq (.seq (.w4 245385691651706954 53551024528361142 35114804377092778 209073327971570242) (.w4 283384186319607614 147569602504631394 76915496315456242 230039825111124438)) (.seq (.w4 63826415977044358 224976737370318146 151230237626539958 262409438841870262) (.seq (.w4 144614059584855382 173184267824076506 52958771182377006 4295403478122498) (.w4 50597057788710914 318569546547011446 206114615242854742 213997868859985954)))) (.seq (.seq (.w4 144615833330585594 173184267824076506 372884617713195183 230605403577582686) (.seq (.w4 151224181495890198 151931412465648870 236375198164390058 143910616834971822) (.w4 144618259988815138 173217948957742810 276202575892123273 310963958083558862))) (.seq (.w4 164315980732506502 142638245484103138 4302391430676482 148975031818328034) (.seq (.w4 122093729082710402 318567953121479126 217795697843051674 255799101769057538) (.w4 151790644978850366 213997868818436570 160096901104736198 144647367056235862)))))))
def a26 : List (Nat × Nat) := [(891,54736343095332253484024608013146058451063046533574972208533969939054526300190),(1041,191585237989281612489727308003793139003219791022473350),(999,347128227970279501012658195563081576333448),(651,586689174622988579116374645487942382010506),(904,57676376594268169748598588025678843168892242063086647292851749692349001998341),(1120,4616560547116323389559131832159760321297842206),(1578,23021327183676232813791240783187527085933604700224),(1074,23204148665579066660174903030486525603355920932868),(1048,1557204057034294347196888358144942399093130912974998994948),(2279,188583586386480970430214653267963426818774729731842052),(1477,811528412064671392626413535676510728356295930280052249299365714161917258333560836),(1813,231841607084870349846574151335590855443008956445810817091458036704160095743708903728291416828009779388420),(736,1059747705584222242542745657484),(1027,470636048705809341698378679101187973921510221058815536012616553180186100134625284)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 46).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 32 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc90a0209e41387498d6018be30d458e8b0e15ec2a1053e8a7914ee29cc5390a6b141c21183e206ed0d0614e0288850c0974112c205040807980ed415b020b0214036006b009000b800ac00c0014 else 0x289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410) else (if page < 3 then 0x291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450 else 0x299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490)) else (if page < 6 then (if page < 5 then 0x2a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0 else 0x2a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a889510) else (if page < 7 then 0x2b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad05598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa89550 else 0x2ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac91591))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d1 else 0x2ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b099612) else (if page < 11 then 0x2d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b299652 else 0x2da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b499692)) else (if page < 14 then (if page < 13 then 0x2e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d2 else 0x2ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b899712) else (if page < 15 then 0x2f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa1753 else 0x2fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca1793)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x30246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d3 else 0x30a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a1813) else (if page < 19 then 0x31246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a1853 else 0x31a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a1893)) else (if page < 22 then (if page < 21 then 0x32246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d3 else 0x32a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a1913) else (if page < 23 then 0x33246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa1953 else 0x33a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca1993))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x34266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d3 else 0x34a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a14) else (if page < 27 then 0x35266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a54 else 0x35aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a95)) else (if page < 30 then (if page < 29 then 0x362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad6 else 0x36aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16) else (if page < 31 then 0x372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b56 else 0x37ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96))))) else (if page < 48 then (if page < 40 then (if page < 36 then (if page < 34 then (if page < 33 then 0x382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd7 else 0x38b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18) else (if page < 35 then 0x3930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c59 else 0x39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c99)) else (if page < 38 then (if page < 37 then 0x3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47380e6f9cde39ba7370e6d9cda else 0x3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c) else (if page < 39 then 0x3b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a764cec91d913b20763cec69d8c3b167628ec49d883b0e7614ec21d833b047600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e else 0x3bcc7794ef21de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee91dd03b9e7738ee69dcc3b967728ee49dc83b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da63b4a7690ed19da2))) else (if page < 44 then (if page < 42 then (if page < 41 then 0x3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f079e0e3c1a7830f059e0a3c127820f021e033c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de7 else 0x3ce879ccf391e713ce079bcf371e6d3cd879acf349e683cce7994f321e633cc47984f301e5f3cbc7970f2d9e5a3cb27960f2b1e553ca67948f289e503c9e7938f269e4c3c947924f241e473c8c7910f219e423c827900f1f9e3e3c7878ecf1d1e393c7078dcf1a9e343c6678c8f181e2f3c5c78b4f161e2b) else (if page < 43 then 0x3d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf279e0f3b1e75 else 0x3dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb7)) else (if page < 46 then (if page < 45 then 0x3e707cdcf9b1f353e667cc8f989f303e5e7cb8f969f2c3e567ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef7 else 0x3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d0cfa09f3e3e7a7cf0f9d9f3a) else (if page < 47 then 0x3f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e04fc01f7f else 0x40048000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc2)))) else (if page < 56 then (if page < 52 then (if page < 50 then (if page < 49 then 0x40868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a02f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003 else 0x410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281bd037206d40d881ad035206940d0819d033206540c88189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a044) else (if page < 51 then 0x41948321063a0c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a0413e827904ea09c4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086 else 0x4236845908aa11342248445088210e421a8431085a10a4212842108321054208840d0812101420083fd07f20fd41f883ed07ca0f741ec83d107920f141de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906da0da41b2836106ba0d641aa8351069a0d141a0833d06720cd)) else (if page < 54 then (if page < 53 then 0x42ce85990b2a16342c485850b0215f42bc856d0ad215942ae85590aaa15442a685490a8a150429e85390a6a14b429485250a421454288850d0a12141428084fd09ea13c427684e509c2137426c84d509a2133426084bd097212d425884ad0952128424e8499092a12442468489090a120423e847908ea11c else 0x436a86d10d9a1b2436086bd0d721ad435886ad0d521a94350869d0d321a4434686890d0a1a0433e86790cea19a433286610cba1964328864d0c921914320863d0c7218d431686290c42186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10baa17242e085bd0b6a16c42d685a90b4a168) else (if page < 55 then 0x4404880510021ff43fa87f10fda1f943f087dd0faa1f443e687c90f821ee43da87ad0f521e943d0879d0f321e543c687850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821ce439a87310e5a1ca439287210e3a1c64388870d0e0a1c0437e86f90dea1bb437486e50dc21b6 else 0x449c8935126224a44928921123a246448a8911121a2424482890111fa23e447a88f111da239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d113222444468889110a220443e887910da21a4432886110b221544268849108a210441e882d1052208440e8819102a204))) else (if page < 60 then (if page < 58 then (if page < 57 then 0x45348a6114ba296452a8a51149a29145208a3d147228d45188a29144a288450e8a19142228345048a0113fa27e44f889ed13d227744ec89d5139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25c44b6896912ca25844ae895912aa25344a48945128224f else 0x45c48b8517022df45bc8b7516e22db45b48b6516c22d645aa8b51169a2d145a08b39166a2cc45968b2916422c7458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac5156a2ac45568aa9154a2a8454e8a9915222a345448a85150229f453c8a7514e229b) else (if page < 59 then 0x46788ce519c2337466c8cd519a233346628cc1197a32d46588ca91942327464c8c95192232246408c7d18e231b46328c6118ba316462a8c51189a31246228c41187230c46168c29184a307460a8c0d181230045fe8bf917ea2fc45f48be117b22f445e28bc1177a2ee45da8bad17522e845ce8b9917222e3 else 0x47128e211c3238547088e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36446c68d891b0a36046be8d791ae235b46b48d651ac235746ac8d551aa235346a48d451a7a34e469a8d2d1a5234646888d0d19f233d)) else (if page < 62 then (if page < 61 then 0x532cac715c826c74876aac558fa9b854d09d1d564aad555acb7213d22df54934b6ad3032bd74d2eb9dd75fa4525af69dc55a22ae459989a4d57926c357c8b21d29126915716b9f559d2ba6592cba6955c26cb4b2ea98d4de2d4c5856941572aa50456f2aa91630ae5f5bdeb9214d327c94b46acd9766a38a else 0x5960b17959da5e14ae891a15f4a6da55d0b789277abe54bf8ae6d4ab28c955ecb5452ac279d4a74b69d71e27664d0698396ecab824c1a9f016d7ab254f7e9b91626abd04cb4ab8d4e1acb14a10ae7d515ab265cb2abdd6f6a4a256069e7d293262552eeac113792d014d9eb505326accf553cba1d2c02445) else (if page < 63 then 0x4a40a8255c72cc950a69f394d6a5484b36b9e92c8a74853e0b819747aa724ee4925559c29bb5d2c9f5d6b4adcb509eb9ed33b2ce05c8c9425226a54b595491892592d054ee09991201ae094c84b355285282257bcb509431aa2159329c8123da65849408ff922dae4e4ba49c515a0ade45b3eaca15fd2c75 else 0x9fd53692b07536eb36540528245438a1493bd267d4fb2a00d3b6ab3f5764926d72d29b0))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9202 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9202)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 19, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4051) : wantedMask i=outRhs i := by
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
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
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
