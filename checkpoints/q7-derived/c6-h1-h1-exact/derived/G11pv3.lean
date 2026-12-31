import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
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
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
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

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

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
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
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

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

namespace C6Projection
def evens : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
def mkStore : Nat → List Nat → Replay.Store
  | 0, xs => .tip (Replay.readBits 40 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 40 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
end C6Projection

/- Direct consequences of the no-triangle fork hypotheses at five and
   six crossings. The final theorems specialize their fourth-port tests.
   No private replay modules or assumed exclusions. -/

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
theorem exclude6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃


namespace Higher
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
variable {k : Nat} {p : Path} {w d : List Nat}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)


end Higher

-- Tight
namespace Higher
open Wedge
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from Wedge.pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Higher

-- Slack
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Higher.Slack

-- RootBounds
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Higher.Slack

-- OneLoss
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Higher.Slack

-- Glued
namespace Higher.Glued
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- Phase
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- Residue
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x y z m i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem chooseC (h : Labels f idx p m) (hm : Nat.lt 0 m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : Nat.lt i m) (hj : Nat.lt j m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : Nat.lt i m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Higher.Glued

-- Extend
namespace Higher.Glued
open Wedge
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def ind (n x i : Nat) := n + 128*i + x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Higher.Glued

-- SixEnds
namespace Higher
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Higher

-- SixPorts
namespace Higher
open Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Higher

-- SixCap
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def track (b : Bool) := Slack.side b
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def H (x : Nat) := 257+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen] <;> exact Nat.le_refl _),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Higher.Six

-- SixClauses
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Higher.Six

-- SixAssignment
namespace Higher.Six
open Wedge
open Wedge Glued
open scoped Classical
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def E (x : Nat) := 129+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def D (x : Nat) := 193+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endC (h : Sheet p 6 w d) (c : crossings p = 6) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Higher.Six

-- SixGraph
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lower (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lowerC (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- SixLink
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Higher.Glued

-- SixPhase
namespace Higher.Glued
open Wedge
open Wedge
open Higher.Six
variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- SixPair
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Higher.Glued

-- Forty
namespace Higher.Forty
open Wedge
open Wedge Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
omit h in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega

end Higher.Forty

-- Family
namespace Higher.Family
open Wedge
open Wedge Glued Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Pairs := List (Nat × Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Done (r : List Nat) (ps : Pairs) := ∀ q ∈ ps, Banned 6 (r ++ [q.1,q.2])
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Fits (r : List Nat) (ps : Pairs) (d : List Nat) :=
  ∃ q ∈ ps, d.Perm (r ++ [q.1,q.2])
variable {r d w : List Nat} {ps : Pairs} {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pickC (fit : Fits r ps d) (xs : List Nat)
    (ok : ∀ q ∈ ps, ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨q,hq,e⟩ := fit
  obtain ⟨x,m,b,v⟩ := ok q hq
  exact anyOk (g:=fun x => pos (D x)) m
    (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edgeC (fit : Fits r ps d) (a : Nat) (xs : List Nat)
    (ok : a < 64 ∧ ∀ q ∈ ps, a ∈ r ++ [q.1,q.2] → ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (neg (D a) ||| lits (fun x => pos (D x)) xs) := by
  by_cases u : model p d w (D a)
  · obtain ⟨q,hq,e⟩ := fit
    obtain ⟨x,m,b,v⟩ := ok.2 q hq (e.mem_iff.mp ((portD ok.1).mp u))
    exact right (anyOk (g:=fun x => pos (D x)) m
      (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v))))))
  exact left (negOk u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gone (h : Sheet p 6 w d) (fit : Fits r ps d) (x : Nat)
    (ok : x<64 ∧ ∀ q ∈ ps, x ∉ r ++ [q.1,q.2]) :
    Glued.Valid (model p d w) (notD x) := by
  obtain ⟨q,hq,e⟩ := fit
  exact absentC h x ok.1 (fun m => ok.2 q hq (e.mem_iff.mp m))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem doneOf (nd : ∀ q ∈ ps, (r ++ [q.1,q.2]).Nodup) (len : r.length=4)
    (f : ∀ {p : Path} {d w}, Sheet p 6 w d → crossings p = 6 → r ⊆ d → Fits r ps d → False) :
    Done r ps := by
  intro q hq p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [q.1,q.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have z : d ⊆ r ++ [q.1,q.2] := by
    intro x hx
    apply Classical.byContradiction;intro bad
    have t := (List.nodup_cons.mpr ⟨bad,nd _ hq⟩).length_le_of_subset
      (show x :: (r ++ [q.1,q.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | m
        · exact hx
        · exact sub m)
    simp [len,h.size] at t
  exact f h e (fun x hx => sub (List.mem_append.mpr (.inl hx)))
    ⟨q,hq,List.perm_ext_iff_of_nodup h.distinct (nd _ hq) |>.mpr (fun _ => ⟨fun m => z m,fun m => sub m⟩)⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Wedge.near t)) :
    Banned 6 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big

end Higher.Family

namespace DonorSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | dbl (x s : Nat)
  | absent (x : Nat)
  | extra (a : Nat) (xs : List Nat)
  | pair (x s y a : Nat)
  | nth (x y z : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
def Rule.good (root : List Nat) : Rule → Prop
  | .pin x s => x ∈ root ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .dbl x s => x<64 ∧ s<2
  | .absent x => x<64 ∧ x ∉ root ∧ x ∉ sixChoices root
  | .extra a xs => ∀ x ∈ sixChoices root, x≠a → x ∈ xs
  | .pair x s y a => trouble x s ∧ trouble y a ∧ x≠y
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (x s : Nat) : Decidable (trouble x s) := by unfold trouble; infer_instance
instance (root : List Nat) (r : Rule) : Decidable (r.good root) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .absent x => notD x
  | .extra a xs => lits (fun x => pos (D x)) xs
  | .pair x s y a => fixC x s ||| fixC y a
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
theorem Rule.sound {p : Path} {d w root : List Nat}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) (base : [0,12,48] ⊆ root)
    (rootND : root.Nodup) (rootLen : root.length=4)
    (r : Rule) (ok : r.good root) : Replay.Sat (model p d w) r.val := by
  change Higher.Glued.Valid (model p d w) r.val
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | absent x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    apply absentC h x ok.1
    intro hx
    obtain ⟨u,hu,v,hv,ne,m⟩ := exactExtras h sub rootND rootLen
    rw [m.mem_iff] at hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact ok.2.2 hu
    rcases List.mem_cons.mp q with rfl|q
    · exact ok.2.2 hv
    exact ok.2.1 q
  | extra a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact extraC h sub rootND rootLen a xs ok
  | pair x s y a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pairC h (fun x hx => sub (base hx)) x s y a ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub rootND rootLen x y z ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (Nat.zero_lt_succ 2) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (Nat.zero_lt_succ 4) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
end DonorSeed
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
def wordOf (x : Fin 64) : Wedge.Word 6 := fun j => x.val.testBit j.val
theorem packWord (x : Fin 64) : Wedge.pack (wordOf x) = x.val := by
  have h : ∀ x : Fin 64, Wedge.pack (wordOf x) = x.val := by decide +kernel
  exact h x
def ofZ (z : Fin 52 → Bool × Fin 64) : Wedge.Path := fun i => ((z i).1, wordOf (z i).2)
theorem colOfZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Wedge.col (ofZ z) i = (z i).2.val := packWord _
theorem wordEq (z : Fin 52 → Bool × Fin 64) (i j : Fin 52) :
    ((ofZ z) i).2 = ((ofZ z) j).2 ↔ (z i).2 = (z j).2 := by
  constructor
  · intro h
    apply Fin.ext
    have e := congrArg Wedge.pack h
    exact (colOfZ z i).symm.trans (e.trans (colOfZ z j))
  · intro h
    change wordOf (z i).2 = wordOf (z j).2
    rw [h]
theorem goodOfZ (z : Fin 52 → Bool × Fin 64) (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) :
    Wedge.Good (ofZ z) := by
  constructor
  · intro i j e
    apply inj
    have es : (ofZ z i).1 = (ofZ z j).1 := congrArg Prod.fst e
    change (z i).1 = (z j).1 at es
    exact Prod.ext es ((wordEq z i j).mp (congrArg Prod.snd e))
  intro i j
  rw [← Wedge.adj_pack, wordEq z i j]
  change (((z i).1=(z j).1 ∧ Wedge.adjacent (Wedge.col (ofZ z) i) (Wedge.col (ofZ z) j)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val
  rw [colOfZ z i,colOfZ z j]
  exact adj i j
def seenZ (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
theorem modelSeenZ (z : Fin 52 → Bool × Fin 64) (d w : List Nat) (n : Nat) (hn : Higher.Glued.inside n) :
    Higher.Six.model (ofZ z) d w n = true ↔ seenZ z n := by
  classical
  rw [Higher.Six.occ n hn, Higher.Glued.assign, decide_eq_true_eq]
  unfold Higher.Glued.Seen seenZ
  simp only [colOfZ, Higher.Glued.layer, ofZ]
  rfl
theorem sheetZ (z : Fin 52 → Bool × Fin 64) (w d : List Nat)
    (h : Function.Injective z ∧
      (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
      (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
      (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
      (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
        (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
      ([0,40,48,11] : List Nat) ⊆ d) :
    ∃ w' d' : List Nat, Wedge.Sheet (ofZ z) 6 w' d' ∧
      Higher.crossings (ofZ z)=6 ∧ ([0,40,48,11] : List Nat) ⊆ d' := by
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub⟩
  have g := goodOfZ z inj adj
  obtain ⟨w',d',hs⟩ := Higher.sheetOf g
  have ports : ∀ x, x ∈ d' ↔ x ∈ d := by
    intro x
    rw [hs.ports x, dm x]
    unfold Wedge.Double
    simp only [colOfZ,ofZ]
  have perm : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr ports
  have c : Higher.crossings (ofZ z) = 6 := hs.size.symm.trans (perm.length_eq.trans dl)
  refine ⟨w',d',?_,c,fun x hx => (ports x).mpr (sub hx)⟩
  simpa only [c] using hs

end C6Projection
namespace TriangleSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | gone (x : Nat)
  | dbl (x s : Nat)
  | pick (xs : List Nat)
  | link (a : Nat) (xs : List Nat)
  | nth (x y z : Nat)
  | loss1 (x a : Nat)
  | loss2 (x a y b : Nat)
  | loss3 (x a y b z c : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
  | bind (v : Nat) (b : Bool)
def Rule.good (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) : Rule → Prop
  | .pin x s => x ∈ fixed ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .gone x => x<64 ∧ ∀ q ∈ ps, x ∉ root ++ [q.1,q.2]
  | .dbl x s => x<64 ∧ s<2
  | .pick xs => ∀ q ∈ ps, ∃ x ∈ xs, x<64 ∧ x ∈ [q.1,q.2]
  | .link a xs => a<64 ∧ ∀ q ∈ ps, a ∈ root ++ [q.1,q.2] → ∃ x ∈ xs, x<64 ∧ x ∈ [q.1,q.2]
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .loss1 x a => x ∈ side true ∧ a<2 ∧ k < cost support x
  | .loss2 x a y b => x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost support x + cost support y
  | .loss3 x a y b z c => x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧ x≠y ∧ x≠z ∧ y≠z ∧ k < cost support x + cost support y + cost support z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
  | .bind v b => (v,b) ∈ bindings
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) (r : Rule) : Decidable (r.good fixed root support ps k bindings) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val (support : List Nat) : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .gone x => notD x
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .pick xs => lits (fun x => pos (D x)) xs
  | .link a xs => neg (D a) ||| lits (fun x => pos (D x)) xs
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .loss1 x a => lit support x a
  | .loss2 x a y b => lit support x a ||| lit support y b
  | .loss3 x a y b z c => lit support x a ||| (lit support y b ||| lit support z c)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
  | .bind v b => if b then pos v else neg v
theorem Rule.sound {p : Path} {d w : List Nat} {fixed root support : List Nat} {ps : Higher.Family.Pairs} {k : Nat} {bindings : List (Nat × Bool)}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : fixed ⊆ d) (sub4 : root ⊆ d) (rootND : root.Nodup) (rootLen : root.length=4)
    (fit : Higher.Family.Fits root ps d) (lim0 : ((side true).map (penalty support w)).sum ≤ k)
    (assigned : ∀ v b, (v,b)∈bindings → model p d w v=b)
    (r : Rule) (ok : r.good fixed root support ps k bindings) : Replay.Sat (model p d w) (r.val support) := by
  change Higher.Glued.Valid (model p d w) (r.val support)
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | gone x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact Higher.Family.gone h fit x ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | pick xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact Higher.Family.pickC fit xs ok
  | link a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact Higher.Family.edgeC fit a xs ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub4 rootND rootLen x y z ok
  | loss1 x a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact one h lim0 x a ok
  | loss2 x a y b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact two h lim0 x a y b ok
  | loss3 x a y b z c =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact three h lim0 x a y b z c ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (Nat.zero_lt_succ 2) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (Nat.zero_lt_succ 4) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
  | bind v b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    cases b
    · exact negOk (by rw [assigned v false ok]; decide)
    · exact posOk (assigned v true ok)
inductive SeedTree where
  | leaf (r : Rule)
  | fork (a b : SeedTree)
def SeedTree.store (support : List Nat) : SeedTree → Replay.Store
  | .leaf r => .tip (r.val support)
  | .fork a b => .fork (a.store support) (b.store support)
def SeedTree.checked (fixed root support : List Nat) (ps : Higher.Family.Pairs) (k : Nat) (bindings : List (Nat × Bool)) : SeedTree → Bool
  | .leaf r => decide (r.good fixed root support ps k bindings)
  | .fork a b => a.checked fixed root support ps k bindings && b.checked fixed root support ps k bindings
theorem SeedTree.valid {p : Path} {d w : List Nat} {fixed root support : List Nat} {ps : Higher.Family.Pairs} {k : Nat} {bindings : List (Nat × Bool)}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : fixed ⊆ d) (sub4 : root ⊆ d) (rootND : root.Nodup) (rootLen : root.length=4)
    (fit : Higher.Family.Fits root ps d) (lim0 : ((side true).map (penalty support w)).sum ≤ k)
    (assigned : ∀ v b, (v,b)∈bindings → model p d w v=b)
    (tree : SeedTree) (ok : tree.checked fixed root support ps k bindings = true) :
    Replay.Claims (model p d w) (tree.store support) := by
  induction tree with
  | leaf r =>
    exact Rule.sound h c sub sub4 rootND rootLen fit lim0 assigned r (of_decide_eq_true ok)
  | fork a b ia ib =>
    have t := Bool.and_eq_true_iff.mp ok
    exact ⟨ia t.1, ib t.2⟩
end TriangleSeed

namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
open scoped Classical
def hitCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=n
noncomputable def rankCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) : Nat :=
  if h : hitCompact z n then (Classical.choose h).val else 0
def ACompact (z : Fin 52 → Bool × Fin 64) (w d : List Nat) (n : Nat) : Prop :=
  if n≤128 then hitCompact z n
  else if n≤192 then n-129=(z 0).2.val∨n-129=(z 51).2.val
  else if n≤256 then n-193∈d else if n≤320 then n-257∉w
  else if n≤980 then (n-321)%10+1≤(((((List.range 64).filter fun x=>((List.range 6).countP x.testBit%2==1)==(decide (650<n))).take ((n-321)%330/10)).filter fun x=> !w.contains x).length)
  else if n≤1108 then rankCompact z (n-980)/2%2=1
  else if n≤1492 then hitCompact z ((n-1109)%128+1)∧rankCompact z ((n-1109)%128+1)%3=(n-1109)/128
  else hitCompact z ((n-1493)%128+1)∧rankCompact z ((n-1493)%128+1)%5=(n-1493)/128

theorem idAtZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Higher.Glued.idAt (ofZ z) i = (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1 := by
  unfold Higher.Glued.idAt Higher.Glued.slot Higher.Glued.layer
  rw [colOfZ]
  change 1+(z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1) = _
  omega

theorem assignCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) (lo : 0<n) (hi : n≤128) :
    Higher.Glued.assign (ofZ z) n = true ↔ hitCompact z n := by
  rw [Higher.Glued.hit (show Higher.Glued.inside n from ⟨by omega,hi⟩)]
  simp only [idAtZ,hitCompact]

theorem chooseAgree (P Q : Fin 52 → Prop) (dP : Decidable (∃ i, P i)) (dQ : Decidable (∃ i, Q i))
    (e : P = Q) :
    @dite Nat (∃ i, P i) dP (fun h => (Classical.choose h).val) (fun _ => 0) =
    @dite Nat (∃ i, Q i) dQ (fun h => (Classical.choose h).val) (fun _ => 0) := by
  subst Q
  have ds : dP = dQ := Subsingleton.elim _ _
  subst dQ
  rfl
theorem rankCompactEq (z : Fin 52 → Bool × Fin 64) (n : Nat) :
    Higher.Glued.rank (ofZ z) n = rankCompact z n := by
  unfold Higher.Glued.rank rankCompact hitCompact
  apply chooseAgree
  funext i
  rw [idAtZ]

set_option maxHeartbeats 8000000 in
theorem modelCompact (z : Fin 52 → Bool × Fin 64) (w d w' d' : List Nat)
    (wm : ∀ x, x∈w' ↔ x∈w) (dm : ∀ x,x∈d' ↔ x∈d)
    (n : Nat) (lo : 0<n) :
    Higher.Six.model (ofZ z) d' w' n = true ↔ ACompact z w d n := by
  classical
  have contains : w'.contains = w.contains := by
    funext x
    have e : (w'.contains x = true) ↔ (w.contains x = true) := by
      simp only [List.contains_iff_mem]
      exact wm x
    cases h1 : w'.contains x <;> cases h2 : w.contains x <;> simp_all
  unfold ACompact
  by_cases b128 : n≤128
  · rw [if_pos b128,Higher.Six.occ n ⟨by omega,b128⟩]
    exact assignCompact z n lo b128
  rw [if_neg b128]
  by_cases b192 : n≤192
  · rw [if_pos b192]
    have he := Higher.Six.endE (p:=ofZ z) (d:=d') (w:=w') (x:=n-129) (by omega)
    have hn : Higher.Six.E (n-129)=n := by unfold Higher.Six.E;omega
    rw [hn] at he
    rw [he]
    simp only [Higher.isSixEnd,colOfZ]
  rw [if_neg b192]
  by_cases b256 : n≤256
  · rw [if_pos b256]
    have he := Higher.Six.portD (p:=ofZ z) (d:=d') (w:=w') (x:=n-193) (by omega)
    have hn : Higher.Six.D (n-193)=n := by unfold Higher.Six.D;omega
    rw [hn] at he
    exact he.trans (dm (n-193))
  rw [if_neg b256]
  by_cases b320 : n≤320
  · rw [if_pos b320,Higher.Six.small (by omega),Higher.Six.aux,if_neg b256,if_pos b320,contains]
    simp [List.contains_iff_mem]
  rw [if_neg b320]
  by_cases b980 : n≤980
  · rw [if_pos b980,Higher.Six.small b980,Higher.Six.aux,if_neg b256,if_neg b320,decide_eq_true_eq]
    unfold Higher.Six.missing Higher.Six.track Higher.Slack.side Wedge.cube Wedge.shade Wedge.odd6
    rw [contains]
  rw [if_neg b980]
  by_cases b1108 : n≤1108
  · rw [if_pos b1108,Higher.Six.model,Higher.Glued.extend,if_pos b1108,Higher.Six.mid,if_neg b980,Higher.Glued.phase,decide_eq_true_eq,rankCompactEq]
  rw [if_neg b1108]
  by_cases b1492 : n≤1492
  · rw [if_pos b1492,Higher.Six.model,Higher.Glued.extend,if_neg b1108,if_pos (by omega),Higher.Glued.fill,decide_eq_true_eq,Higher.Glued.label]
    rw [show n-1108-1=n-1109 by omega,assignCompact z _ (by omega) (by omega),rankCompactEq]
  rw [if_neg b1492,Higher.Six.model,Higher.Glued.extend,if_neg b1108,if_neg (by omega),Higher.Glued.fill,decide_eq_true_eq,Higher.Glued.label]
  rw [show n-(1108+384)-1=n-1493 by omega,assignCompact z _ (by omega) (by omega),rankCompactEq]

theorem boolAgree (a b : Bool) (e : a=true↔b=true) : a=b := by
  cases a <;> cases b <;> simp_all

theorem transferMask (f g : Nat→Bool) (eq : ∀ n,0<n → f n=g n) (m : Nat)
  (low : m &&& 3 = 0) (s : Replay.Sat g m) : Replay.Sat f m := by
  obtain ⟨k,hk,hv⟩ := s
  have hp : 0<k/2 := by
    by_contra h
    have lt : k<2 := by omega
    have e := congrArg (fun x : Nat => x.testBit k) low
    have q : (3 : Nat).testBit k = true := by interval_cases k <;> decide
    rw [Nat.testBit_and,hk,q] at e
    simp at e
  exact ⟨k,hk,by rw [eq _ hp,hv]⟩
end C6Projection

namespace G11PhysicalProvider
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack TriangleSeed
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def rowsPage (page : Nat) : List Rule := (if page < 53 then (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then [(.pin 40 0), (.pin 40 1), (.pin 48 0), (.pin 48 1), (.pin 11 0), (.pin 11 1), (.up 1 [2, 3, 65]), (.up 1 [2, 5, 65]), (.up 1 [2, 9, 65]), (.up 1 [2, 17, 65]), (.up 1 [3, 5, 65]), (.up 1 [3, 9, 65]), (.up 1 [3, 17, 65]), (.up 1 [5, 9, 65]), (.up 1 [5, 17, 65]), (.up 1 [9, 17, 65]), (.low 1 [2, 3, 5, 9, 17, 33]), (.cycle [1, 3, 65, 67]), (.up 2 [1, 4, 6]), (.up 2 [1, 4, 18]), (.up 2 [1, 4, 34]), (.up 2 [1, 6, 10]), (.up 2 [1, 6, 18]), (.up 2 [1, 6, 34]), (.up 2 [1, 10, 18]), (.up 2 [1, 10, 34]), (.up 2 [1, 18, 34]), (.low 2 [4, 6, 10, 18, 34, 66]), (.up 3 [4, 1, 7]), (.up 3 [4, 1, 19]), (.up 3 [4, 1, 35]), (.up 3 [1, 7, 11]), (.up 3 [1, 7, 19]), (.up 3 [1, 7, 35]), (.up 3 [1, 11, 19]), (.up 3 [1, 11, 35]), (.up 3 [1, 19, 35]), (.low 3 [4, 7, 11, 19, 35, 67]), (.up 4 [3, 8, 12]), (.up 4 [3, 12, 20]), (.up 4 [3, 12, 36]), (.up 4 [2, 8, 12]), (.up 4 [2, 12, 20]), (.up 4 [2, 12, 36]), (.up 4 [8, 12, 20]), (.up 4 [8, 12, 36]), (.up 4 [12, 20, 36]), (.low 4 [3, 2, 8, 20, 36, 68]), (.endpt 3 0), (.up 5 [6, 7, 1]), (.up 5 [6, 1, 13]), (.up 5 [6, 1, 21]), (.up 5 [6, 1, 37]), (.up 5 [7, 1, 13]), (.up 5 [7, 1, 21]), (.up 5 [7, 1, 37]), (.up 5 [1, 13, 21]), (.up 5 [1, 13, 37]), (.up 5 [1, 21, 37]), (.low 5 [6, 7, 13, 21, 37, 69]), (.up 6 [5, 8, 14]), (.up 6 [5, 8, 22]), (.up 6 [5, 8, 38]), (.up 6 [5, 14, 22])] else (if page < 2 then [(.up 6 [5, 14, 38]), (.up 6 [5, 22, 38]), (.up 6 [8, 2, 14]), (.up 6 [8, 2, 22]), (.up 6 [8, 2, 38]), (.up 6 [8, 14, 22]), (.up 6 [8, 14, 38]), (.up 6 [8, 22, 38]), (.up 6 [2, 14, 22]), (.up 6 [2, 14, 38]), (.up 6 [2, 22, 38]), (.up 6 [14, 22, 38]), (.low 6 [8, 2, 14, 22, 38, 70]), (.low 6 [5, 2, 14, 22, 38, 70]), (.low 6 [5, 8, 14, 22, 38, 70]), (.low 6 [5, 8, 2, 22, 38, 70]), (.low 6 [5, 8, 2, 14, 38, 70]), (.low 6 [5, 8, 2, 14, 22, 70]), (.cycle [6, 8, 22, 24]), (.cycle [6, 8, 38, 40]), (.cycle [6, 14, 22, 30]), (.cycle [6, 14, 38, 46]), (.cycle [6, 22, 38, 54]), (.endpt 5 0), (.endpt 5 3), (.up 7 [8, 5, 15]), (.up 7 [8, 5, 23]), (.up 7 [8, 5, 39]), (.up 7 [8, 3, 15]), (.up 7 [8, 3, 23]), (.up 7 [8, 3, 39]), (.up 7 [8, 15, 23]), (.up 7 [8, 15, 39]), (.up 7 [8, 23, 39]), (.up 7 [5, 15, 23]), (.up 7 [5, 15, 39]), (.up 7 [5, 23, 39]), (.up 7 [3, 15, 23]), (.up 7 [3, 15, 39]), (.up 7 [3, 23, 39]), (.up 7 [15, 23, 39]), (.low 7 [5, 3, 15, 23, 39, 71]), (.low 7 [8, 3, 15, 23, 39, 71]), (.low 7 [8, 5, 15, 23, 39, 71]), (.low 7 [8, 5, 3, 23, 39, 71]), (.low 7 [8, 5, 3, 15, 39, 71]), (.low 7 [8, 5, 3, 15, 23, 71]), (.cycle [7, 8, 23, 24]), (.cycle [7, 8, 39, 40]), (.cycle [7, 15, 23, 31]), (.cycle [7, 15, 39, 47]), (.cycle [7, 23, 39, 55]), (.endpt 6 0), (.endpt 6 3), (.endpt 6 5), (.up 8 [7, 6, 4]), (.up 8 [7, 6, 16]), (.up 8 [7, 6, 24]), (.up 8 [7, 6, 40]), (.up 8 [7, 4, 24]), (.up 8 [7, 4, 40]), (.up 8 [7, 16, 24]), (.up 8 [7, 16, 40]), (.up 8 [7, 24, 40])] else [(.up 8 [6, 4, 24]), (.up 8 [6, 4, 40]), (.up 8 [6, 16, 24]), (.up 8 [6, 16, 40]), (.up 8 [6, 24, 40]), (.up 8 [4, 24, 40]), (.up 8 [16, 24, 40]), (.low 8 [6, 4, 16, 24, 40, 72]), (.low 8 [7, 4, 16, 24, 40, 72]), (.low 8 [7, 6, 16, 24, 40, 72]), (.low 8 [7, 6, 4, 24, 40, 72]), (.low 8 [7, 6, 4, 16, 40, 72]), (.low 8 [7, 6, 4, 16, 24, 72]), (.cycle [8, 24, 40, 56]), (.endpt 7 1), (.endpt 7 2), (.endpt 7 4), (.up 9 [10, 1, 41]), (.up 9 [11, 1, 41]), (.up 9 [13, 1, 41]), (.up 9 [1, 25, 41]), (.up 10 [12, 14, 2]), (.up 10 [12, 14, 26]), (.up 10 [12, 14, 42]), (.up 10 [12, 2, 26]), (.up 10 [12, 2, 42]), (.up 10 [12, 26, 42]), (.low 10 [9, 14, 2, 26, 42, 74]), (.endpt 9 0), (.endpt 9 5), (.up 11 [12, 15, 3]), (.up 11 [12, 15, 27]), (.up 11 [12, 15, 43]), (.up 11 [12, 3, 27]), (.up 11 [12, 3, 43]), (.up 11 [12, 27, 43]), (.low 11 [9, 15, 3, 27, 43, 75]), (.cycle [11, 12, 75, 76]), (.endpt 10 0), (.endpt 10 5), (.endpt 10 6), (.up 12 [11, 10, 76]), (.up 12 [11, 16, 76]), (.up 12 [11, 4, 76]), (.up 12 [11, 28, 76]), (.up 12 [11, 44, 76]), (.up 12 [10, 16, 76]), (.up 12 [10, 4, 76]), (.up 12 [10, 28, 76]), (.up 12 [10, 44, 76]), (.up 12 [16, 4, 76]), (.up 12 [16, 28, 76]), (.up 12 [16, 44, 76]), (.up 12 [4, 28, 76]), (.up 12 [4, 44, 76]), (.up 12 [28, 44, 76]), (.low 12 [11, 10, 16, 4, 28, 44]), (.endpt 11 1), (.endpt 11 2), (.endpt 11 4), (.endpt 11 7), (.up 13 [14, 15, 5]), (.up 13 [14, 15, 29]), (.up 13 [14, 15, 45])])) else (if page < 4 then [(.up 13 [14, 5, 29]), (.up 13 [14, 5, 45]), (.up 13 [14, 29, 45]), (.up 13 [15, 5, 29]), (.up 13 [15, 5, 45]), (.up 13 [15, 29, 45]), (.up 13 [5, 29, 45]), (.low 13 [15, 9, 5, 29, 45, 77]), (.low 13 [14, 9, 5, 29, 45, 77]), (.low 13 [14, 15, 9, 29, 45, 77]), (.low 13 [14, 15, 9, 5, 45, 77]), (.low 13 [14, 15, 9, 5, 29, 77]), (.cycle [13, 14, 29, 30]), (.cycle [13, 15, 29, 31]), (.endpt 12 0), (.endpt 12 5), (.endpt 12 6), (.endpt 12 9), (.endpt 12 10), (.up 14 [13, 16, 6]), (.up 14 [13, 16, 30]), (.up 14 [13, 16, 46]), (.up 14 [13, 16, 78]), (.up 14 [13, 10, 6]), (.up 14 [13, 10, 30]), (.up 14 [13, 10, 46]), (.up 14 [13, 10, 78]), (.up 14 [13, 6, 30]), (.up 14 [13, 6, 46]), (.up 14 [13, 6, 78]), (.up 14 [13, 30, 46]), (.up 14 [13, 30, 78]), (.up 14 [13, 46, 78]), (.up 14 [16, 6, 30]), (.up 14 [16, 6, 46]), (.up 14 [16, 6, 78]), (.up 14 [16, 30, 46]), (.up 14 [16, 30, 78]), (.up 14 [16, 46, 78]), (.up 14 [10, 6, 30]), (.up 14 [10, 6, 46]), (.up 14 [10, 6, 78]), (.up 14 [10, 30, 46]), (.up 14 [10, 30, 78]), (.up 14 [10, 46, 78]), (.up 14 [6, 30, 46]), (.up 14 [6, 30, 78]), (.up 14 [6, 46, 78]), (.up 14 [30, 46, 78]), (.low 14 [16, 10, 6, 30, 46, 78]), (.low 14 [13, 10, 6, 30, 46, 78]), (.low 14 [13, 16, 6, 30, 46, 78]), (.low 14 [13, 16, 10, 30, 46, 78]), (.low 14 [13, 16, 10, 6, 46, 78]), (.low 14 [13, 16, 10, 6, 30, 78]), (.low 14 [13, 16, 10, 6, 30, 46]), (.cycle [14, 30, 46, 62]), (.endpt 13 1), (.endpt 13 2), (.endpt 13 4), (.endpt 13 7), (.endpt 13 11), (.up 15 [16, 13, 7]), (.up 15 [16, 13, 31])] else (if page < 5 then [(.up 15 [16, 13, 47]), (.up 15 [16, 7, 31]), (.up 15 [16, 7, 47]), (.up 15 [16, 7, 79]), (.up 15 [16, 31, 47]), (.up 15 [16, 47, 79]), (.up 15 [13, 11, 7]), (.up 15 [13, 11, 31]), (.up 15 [13, 11, 47]), (.up 15 [13, 11, 79]), (.up 15 [13, 7, 31]), (.up 15 [13, 7, 47]), (.up 15 [13, 7, 79]), (.up 15 [13, 31, 47]), (.up 15 [13, 31, 79]), (.up 15 [13, 47, 79]), (.up 15 [11, 7, 31]), (.up 15 [11, 7, 47]), (.up 15 [11, 7, 79]), (.up 15 [11, 31, 47]), (.up 15 [11, 31, 79]), (.up 15 [11, 47, 79]), (.up 15 [7, 31, 47]), (.up 15 [7, 31, 79]), (.up 15 [7, 47, 79]), (.up 15 [31, 47, 79]), (.low 15 [13, 11, 7, 31, 47, 79]), (.low 15 [16, 11, 7, 31, 47, 79]), (.low 15 [16, 13, 7, 31, 47, 79]), (.low 15 [16, 13, 11, 31, 47, 79]), (.low 15 [16, 13, 11, 7, 47, 79]), (.low 15 [16, 13, 11, 7, 31, 79]), (.low 15 [16, 13, 11, 7, 31, 47]), (.cycle [15, 31, 47, 63]), (.endpt 14 1), (.endpt 14 2), (.endpt 14 4), (.endpt 14 7), (.endpt 14 11), (.endpt 14 13), (.up 16 [15, 14, 12]), (.up 16 [15, 12, 8]), (.up 16 [15, 12, 32]), (.up 16 [15, 12, 48]), (.up 16 [14, 12, 8]), (.up 16 [14, 12, 32]), (.up 16 [14, 12, 48]), (.up 16 [12, 8, 32]), (.up 16 [12, 8, 48]), (.up 16 [12, 32, 48]), (.low 16 [15, 14, 8, 32, 48, 80]), (.endpt 15 0), (.up 17 [18, 1, 49]), (.up 17 [19, 1, 49]), (.up 17 [21, 1, 49]), (.up 17 [25, 1, 49]), (.up 18 [20, 22, 26]), (.up 18 [20, 22, 2]), (.up 18 [20, 22, 50]), (.up 18 [20, 26, 2]), (.up 18 [20, 26, 50]), (.up 18 [20, 2, 50]), (.up 18 [22, 26, 2]), (.up 18 [22, 26, 50])] else [(.up 18 [22, 2, 50]), (.up 18 [26, 2, 50]), (.low 18 [17, 22, 26, 2, 50, 82]), (.low 18 [17, 20, 26, 2, 50, 82]), (.low 18 [17, 20, 22, 2, 50, 82]), (.low 18 [17, 20, 22, 26, 50, 82]), (.cycle [18, 20, 22, 24]), (.cycle [18, 22, 26, 30]), (.endpt 17 0), (.endpt 17 3), (.endpt 17 5), (.endpt 17 6), (.endpt 17 9), (.endpt 17 12), (.up 19 [20, 23, 27]), (.up 19 [20, 23, 3]), (.up 19 [20, 23, 51]), (.up 19 [20, 27, 3]), (.up 19 [20, 27, 51]), (.up 19 [20, 3, 51]), (.up 19 [23, 27, 3]), (.up 19 [23, 27, 51]), (.up 19 [23, 3, 51]), (.up 19 [27, 3, 51]), (.low 19 [17, 23, 27, 3, 51, 83]), (.low 19 [20, 17, 27, 3, 51, 83]), (.low 19 [20, 17, 23, 3, 51, 83]), (.low 19 [20, 17, 23, 27, 51, 83]), (.low 19 [20, 17, 23, 27, 3, 83]), (.cycle [19, 20, 23, 24]), (.cycle [19, 23, 27, 31]), (.endpt 18 0), (.endpt 18 3), (.endpt 18 5), (.endpt 18 6), (.endpt 18 9), (.endpt 18 10), (.endpt 18 12), (.endpt 18 17), (.up 20 [19, 18, 24]), (.up 20 [19, 18, 28]), (.up 20 [19, 18, 4]), (.up 20 [19, 18, 52]), (.up 20 [19, 18, 84]), (.up 20 [19, 24, 28]), (.up 20 [19, 24, 4]), (.up 20 [19, 24, 52]), (.up 20 [19, 24, 84]), (.up 20 [19, 28, 52]), (.up 20 [19, 28, 84]), (.up 20 [19, 4, 52]), (.up 20 [19, 4, 84]), (.up 20 [19, 52, 84]), (.up 20 [18, 24, 28]), (.up 20 [18, 24, 4]), (.up 20 [18, 24, 52]), (.up 20 [18, 24, 84]), (.up 20 [18, 28, 52]), (.up 20 [18, 28, 84]), (.up 20 [18, 4, 52]), (.up 20 [18, 4, 84]), (.up 20 [18, 52, 84]), (.up 20 [24, 28, 52]), (.up 20 [24, 28, 84])]))) else (if page < 9 then (if page < 7 then [(.up 20 [24, 4, 52]), (.up 20 [24, 4, 84]), (.up 20 [24, 52, 84]), (.up 20 [28, 52, 84]), (.up 20 [4, 52, 84]), (.low 20 [18, 24, 28, 4, 52, 84]), (.low 20 [19, 24, 28, 4, 52, 84]), (.low 20 [19, 18, 28, 4, 52, 84]), (.low 20 [19, 18, 24, 4, 52, 84]), (.low 20 [19, 18, 24, 28, 52, 84]), (.low 20 [19, 18, 24, 28, 4, 84]), (.low 20 [19, 18, 24, 28, 4, 52]), (.cycle [20, 24, 52, 56]), (.endpt 19 1), (.endpt 19 2), (.endpt 19 4), (.endpt 19 7), (.endpt 19 11), (.endpt 19 13), (.endpt 19 14), (.up 21 [22, 23, 29]), (.up 21 [22, 23, 5]), (.up 21 [22, 23, 53]), (.up 21 [22, 29, 5]), (.up 21 [22, 29, 53]), (.up 21 [22, 5, 53]), (.up 21 [23, 29, 5]), (.up 21 [23, 29, 53]), (.up 21 [23, 5, 53]), (.up 21 [29, 5, 53]), (.low 21 [23, 17, 29, 5, 53, 85]), (.low 21 [22, 17, 29, 5, 53, 85]), (.low 21 [22, 23, 17, 5, 53, 85]), (.low 21 [22, 23, 17, 29, 53, 85]), (.cycle [21, 22, 23, 24]), (.cycle [21, 22, 29, 30]), (.cycle [21, 23, 29, 31]), (.endpt 20 0), (.endpt 20 5), (.endpt 20 6), (.endpt 20 12), (.endpt 20 17), (.endpt 20 18), (.up 22 [21, 24, 18]), (.up 22 [21, 24, 30]), (.up 22 [21, 24, 6]), (.up 22 [21, 24, 54]), (.up 22 [21, 24, 86]), (.up 22 [21, 18, 30]), (.up 22 [21, 18, 6]), (.up 22 [21, 18, 54]), (.up 22 [21, 18, 86]), (.up 22 [21, 30, 6]), (.up 22 [21, 30, 54]), (.up 22 [21, 30, 86]), (.up 22 [21, 6, 54]), (.up 22 [21, 6, 86]), (.up 22 [21, 54, 86]), (.up 22 [24, 18, 30]), (.up 22 [24, 18, 6]), (.up 22 [24, 18, 54]), (.up 22 [24, 18, 86]), (.up 22 [24, 30, 6]), (.up 22 [24, 30, 54])] else (if page < 8 then [(.up 22 [24, 30, 86]), (.up 22 [24, 6, 54]), (.up 22 [24, 6, 86]), (.up 22 [24, 54, 86]), (.up 22 [18, 30, 6]), (.up 22 [18, 30, 54]), (.up 22 [18, 30, 86]), (.up 22 [18, 6, 54]), (.up 22 [18, 6, 86]), (.up 22 [18, 54, 86]), (.up 22 [30, 6, 54]), (.up 22 [30, 6, 86]), (.up 22 [30, 54, 86]), (.up 22 [6, 54, 86]), (.low 22 [24, 18, 30, 6, 54, 86]), (.low 22 [21, 18, 30, 6, 54, 86]), (.low 22 [21, 24, 30, 6, 54, 86]), (.low 22 [21, 24, 18, 6, 54, 86]), (.low 22 [21, 24, 18, 30, 54, 86]), (.low 22 [21, 24, 18, 30, 6, 86]), (.low 22 [21, 24, 18, 30, 6, 54]), (.cycle [22, 24, 30, 32]), (.cycle [22, 24, 54, 56]), (.cycle [22, 30, 54, 62]), (.endpt 21 1), (.endpt 21 2), (.endpt 21 4), (.endpt 21 7), (.endpt 21 11), (.endpt 21 13), (.endpt 21 14), (.endpt 21 19), (.up 23 [24, 21, 19]), (.up 23 [24, 21, 31]), (.up 23 [24, 21, 7]), (.up 23 [24, 21, 55]), (.up 23 [24, 19, 31]), (.up 23 [24, 19, 7]), (.up 23 [24, 19, 55]), (.up 23 [24, 31, 7]), (.up 23 [24, 31, 55]), (.up 23 [24, 7, 55]), (.up 23 [21, 19, 31]), (.up 23 [21, 19, 7]), (.up 23 [21, 19, 55]), (.up 23 [21, 31, 7]), (.up 23 [21, 31, 55]), (.up 23 [21, 7, 55]), (.up 23 [19, 31, 7]), (.up 23 [19, 31, 55]), (.up 23 [19, 7, 55]), (.up 23 [31, 7, 55]), (.low 23 [21, 19, 31, 7, 55, 87]), (.low 23 [24, 19, 31, 7, 55, 87]), (.low 23 [24, 21, 31, 7, 55, 87]), (.low 23 [24, 21, 19, 7, 55, 87]), (.low 23 [24, 21, 19, 31, 55, 87]), (.low 23 [24, 21, 19, 31, 7, 87]), (.cycle [23, 24, 31, 32]), (.cycle [23, 24, 55, 56]), (.cycle [23, 31, 55, 63]), (.endpt 22 1), (.endpt 22 2), (.endpt 22 4)] else [(.endpt 22 7), (.endpt 22 11), (.endpt 22 13), (.endpt 22 14), (.endpt 22 19), (.endpt 22 21), (.up 24 [23, 22, 20]), (.up 24 [23, 22, 32]), (.up 24 [23, 22, 8]), (.up 24 [23, 22, 56]), (.up 24 [23, 20, 32]), (.up 24 [23, 20, 8]), (.up 24 [23, 20, 56]), (.up 24 [23, 32, 8]), (.up 24 [23, 32, 56]), (.up 24 [23, 8, 56]), (.up 24 [22, 20, 32]), (.up 24 [22, 20, 8]), (.up 24 [22, 20, 56]), (.up 24 [22, 32, 8]), (.up 24 [22, 32, 56]), (.up 24 [22, 8, 56]), (.up 24 [20, 32, 8]), (.up 24 [20, 32, 56]), (.up 24 [20, 8, 56]), (.up 24 [32, 8, 56]), (.low 24 [22, 20, 32, 8, 56, 88]), (.low 24 [23, 20, 32, 8, 56, 88]), (.low 24 [23, 22, 32, 8, 56, 88]), (.low 24 [23, 22, 20, 8, 56, 88]), (.low 24 [23, 22, 20, 32, 56, 88]), (.low 24 [23, 22, 20, 32, 8, 88]), (.cycle [24, 32, 56, 64]), (.endpt 23 0), (.endpt 23 5), (.endpt 23 6), (.endpt 23 9), (.endpt 23 12), (.endpt 23 17), (.endpt 23 18), (.endpt 23 20), (.up 25 [26, 27, 29]), (.up 25 [26, 27, 89]), (.up 25 [26, 29, 89]), (.up 25 [27, 29, 89]), (.low 25 [27, 29, 17, 9, 57, 89]), (.low 25 [26, 29, 17, 9, 57, 89]), (.low 25 [26, 27, 17, 9, 57, 89]), (.low 25 [26, 27, 29, 17, 9, 57]), (.cycle [25, 26, 29, 30]), (.cycle [25, 26, 89, 90]), (.cycle [25, 27, 29, 31]), (.cycle [25, 27, 89, 91]), (.cycle [25, 29, 89, 93]), (.endpt 24 0), (.endpt 24 5), (.endpt 24 6), (.endpt 24 9), (.endpt 24 10), (.endpt 24 12), (.endpt 24 17), (.endpt 24 18), (.endpt 24 20), (.endpt 24 23)])) else (if page < 11 then (if page < 10 then [(.up 26 [25, 28, 30]), (.up 26 [25, 28, 18]), (.up 26 [25, 28, 58]), (.up 26 [25, 28, 90]), (.up 26 [25, 30, 18]), (.up 26 [25, 30, 10]), (.up 26 [25, 30, 58]), (.up 26 [25, 30, 90]), (.up 26 [25, 18, 10]), (.up 26 [25, 18, 58]), (.up 26 [25, 18, 90]), (.up 26 [25, 10, 58]), (.up 26 [25, 10, 90]), (.up 26 [25, 58, 90]), (.up 26 [28, 30, 58]), (.up 26 [28, 30, 90]), (.up 26 [28, 18, 58]), (.up 26 [28, 18, 90]), (.up 26 [28, 58, 90]), (.up 26 [30, 18, 10]), (.up 26 [30, 18, 58]), (.up 26 [30, 18, 90]), (.up 26 [30, 10, 58]), (.up 26 [30, 10, 90]), (.up 26 [30, 58, 90]), (.up 26 [18, 10, 58]), (.up 26 [18, 10, 90]), (.up 26 [18, 58, 90]), (.up 26 [10, 58, 90]), (.low 26 [28, 30, 18, 10, 58, 90]), (.low 26 [25, 30, 18, 10, 58, 90]), (.low 26 [25, 28, 18, 10, 58, 90]), (.low 26 [25, 28, 30, 10, 58, 90]), (.low 26 [25, 28, 30, 18, 58, 90]), (.low 26 [25, 28, 30, 18, 10, 90]), (.low 26 [25, 28, 30, 18, 10, 58]), (.cycle [26, 30, 58, 62]), (.endpt 25 1), (.endpt 25 2), (.endpt 25 4), (.endpt 25 7), (.endpt 25 11), (.endpt 25 13), (.endpt 25 14), (.endpt 25 19), (.endpt 25 21), (.endpt 25 22), (.up 27 [28, 25, 31]), (.up 27 [28, 25, 19]), (.up 27 [28, 25, 59]), (.up 27 [28, 31, 19]), (.up 27 [28, 31, 59]), (.up 27 [28, 31, 91]), (.up 27 [28, 19, 59]), (.up 27 [25, 31, 19]), (.up 27 [25, 31, 11]), (.up 27 [25, 31, 59]), (.up 27 [25, 31, 91]), (.up 27 [25, 19, 11]), (.up 27 [25, 19, 59]), (.up 27 [25, 19, 91]), (.up 27 [25, 11, 59]), (.up 27 [25, 11, 91]), (.up 27 [25, 59, 91])] else [(.up 27 [31, 19, 11]), (.up 27 [31, 19, 59]), (.up 27 [31, 19, 91]), (.up 27 [31, 11, 59]), (.up 27 [31, 11, 91]), (.up 27 [31, 59, 91]), (.up 27 [19, 11, 59]), (.up 27 [19, 11, 91]), (.up 27 [19, 59, 91]), (.up 27 [11, 59, 91]), (.low 27 [25, 31, 19, 11, 59, 91]), (.low 27 [28, 31, 19, 11, 59, 91]), (.low 27 [28, 25, 19, 11, 59, 91]), (.low 27 [28, 25, 31, 11, 59, 91]), (.low 27 [28, 25, 31, 19, 59, 91]), (.low 27 [28, 25, 31, 19, 11, 91]), (.low 27 [28, 25, 31, 19, 11, 59]), (.cycle [27, 31, 59, 63]), (.endpt 26 1), (.endpt 26 2), (.endpt 26 4), (.endpt 26 7), (.endpt 26 11), (.endpt 26 13), (.endpt 26 14), (.endpt 26 19), (.endpt 26 21), (.endpt 26 22), (.endpt 26 25), (.up 28 [27, 26, 12]), (.up 28 [27, 32, 12]), (.up 28 [27, 20, 12]), (.up 28 [27, 12, 60]), (.up 28 [26, 32, 12]), (.up 28 [26, 20, 12]), (.up 28 [26, 12, 60]), (.up 28 [32, 20, 12]), (.up 28 [32, 12, 60]), (.up 28 [20, 12, 60]), (.up 29 [30, 31, 25]), (.up 29 [30, 31, 21]), (.up 29 [30, 31, 13]), (.up 29 [30, 31, 61]), (.up 29 [30, 31, 93]), (.up 29 [30, 25, 21]), (.up 29 [30, 25, 13]), (.up 29 [30, 25, 61]), (.up 29 [30, 25, 93]), (.up 29 [30, 21, 13]), (.up 29 [30, 21, 61]), (.up 29 [30, 21, 93]), (.up 29 [30, 13, 61]), (.up 29 [30, 13, 93]), (.up 29 [30, 61, 93]), (.up 29 [31, 25, 21]), (.up 29 [31, 25, 13]), (.up 29 [31, 25, 61]), (.up 29 [31, 25, 93]), (.up 29 [31, 21, 13]), (.up 29 [31, 21, 61]), (.up 29 [31, 21, 93]), (.up 29 [31, 13, 61]), (.up 29 [31, 13, 93]), (.up 29 [31, 61, 93])]) else (if page < 12 then [(.up 29 [25, 21, 13]), (.up 29 [25, 21, 61]), (.up 29 [25, 21, 93]), (.up 29 [25, 13, 61]), (.up 29 [25, 13, 93]), (.up 29 [25, 61, 93]), (.up 29 [21, 13, 61]), (.up 29 [21, 13, 93]), (.up 29 [21, 61, 93]), (.up 29 [13, 61, 93]), (.low 29 [31, 25, 21, 13, 61, 93]), (.low 29 [30, 25, 21, 13, 61, 93]), (.low 29 [30, 31, 21, 13, 61, 93]), (.low 29 [30, 31, 25, 13, 61, 93]), (.low 29 [30, 31, 25, 21, 61, 93]), (.low 29 [30, 31, 25, 21, 13, 93]), (.low 29 [30, 31, 25, 21, 13, 61]), (.cycle [29, 30, 31, 32]), (.cycle [29, 30, 61, 62]), (.cycle [29, 31, 61, 63]), (.endpt 28 1), (.endpt 28 2), (.endpt 28 4), (.endpt 28 7), (.endpt 28 11), (.endpt 28 13), (.endpt 28 14), (.endpt 28 19), (.endpt 28 21), (.endpt 28 22), (.endpt 28 25), (.endpt 28 26), (.up 30 [29, 32, 26]), (.up 30 [29, 32, 22]), (.up 30 [29, 32, 14]), (.up 30 [29, 32, 62]), (.up 30 [29, 26, 22]), (.up 30 [29, 26, 14]), (.up 30 [29, 26, 62]), (.up 30 [29, 22, 14]), (.up 30 [29, 22, 62]), (.up 30 [29, 14, 62]), (.up 30 [32, 26, 22]), (.up 30 [32, 26, 14]), (.up 30 [32, 26, 62]), (.up 30 [32, 22, 14]), (.up 30 [32, 22, 62]), (.up 30 [32, 14, 62]), (.up 30 [26, 22, 14]), (.up 30 [26, 22, 62]), (.up 30 [26, 14, 62]), (.up 30 [22, 14, 62]), (.low 30 [29, 26, 22, 14, 62, 94]), (.low 30 [29, 32, 22, 14, 62, 94]), (.low 30 [29, 32, 26, 14, 62, 94]), (.low 30 [29, 32, 26, 22, 62, 94]), (.low 30 [29, 32, 26, 22, 14, 94]), (.cycle [30, 32, 62, 64]), (.endpt 29 0), (.endpt 29 6), (.endpt 29 9), (.endpt 29 10), (.endpt 29 12), (.endpt 29 17)] else [(.endpt 29 18), (.endpt 29 20), (.endpt 29 23), (.endpt 29 24), (.up 31 [32, 29, 27]), (.up 31 [32, 29, 23]), (.up 31 [32, 29, 15]), (.up 31 [32, 29, 63]), (.up 31 [32, 27, 23]), (.up 31 [32, 27, 15]), (.up 31 [32, 27, 63]), (.up 31 [32, 23, 15]), (.up 31 [32, 23, 63]), (.up 31 [32, 15, 63]), (.up 31 [29, 27, 23]), (.up 31 [29, 27, 15]), (.up 31 [29, 27, 63]), (.up 31 [29, 23, 15]), (.up 31 [29, 23, 63]), (.up 31 [29, 15, 63]), (.up 31 [27, 23, 15]), (.up 31 [27, 23, 63]), (.up 31 [27, 15, 63]), (.up 31 [23, 15, 63]), (.low 31 [29, 27, 23, 15, 63, 95]), (.low 31 [32, 29, 23, 15, 63, 95]), (.low 31 [32, 29, 27, 15, 63, 95]), (.low 31 [32, 29, 27, 23, 63, 95]), (.low 31 [32, 29, 27, 23, 15, 95]), (.cycle [31, 32, 63, 64]), (.endpt 30 0), (.endpt 30 5), (.endpt 30 6), (.endpt 30 9), (.endpt 30 10), (.endpt 30 12), (.endpt 30 17), (.endpt 30 18), (.endpt 30 20), (.endpt 30 23), (.endpt 30 24), (.up 32 [31, 30, 28]), (.up 32 [31, 30, 24]), (.up 32 [31, 30, 16]), (.up 32 [31, 30, 64]), (.up 32 [31, 30, 96]), (.up 32 [31, 28, 24]), (.up 32 [31, 28, 64]), (.up 32 [31, 28, 96]), (.up 32 [31, 24, 16]), (.up 32 [31, 24, 64]), (.up 32 [31, 24, 96]), (.up 32 [31, 16, 64]), (.up 32 [31, 16, 96]), (.up 32 [31, 64, 96]), (.up 32 [30, 28, 24]), (.up 32 [30, 28, 64]), (.up 32 [30, 28, 96]), (.up 32 [30, 24, 16]), (.up 32 [30, 24, 64]), (.up 32 [30, 24, 96]), (.up 32 [30, 16, 64]), (.up 32 [30, 16, 96]), (.up 32 [30, 64, 96])])))) else (if page < 19 then (if page < 16 then (if page < 14 then [(.up 32 [28, 24, 64]), (.up 32 [28, 24, 96]), (.up 32 [28, 64, 96]), (.up 32 [24, 16, 64]), (.up 32 [24, 16, 96]), (.up 32 [24, 64, 96]), (.up 32 [16, 64, 96]), (.low 32 [30, 28, 24, 16, 64, 96]), (.low 32 [31, 28, 24, 16, 64, 96]), (.low 32 [31, 30, 24, 16, 64, 96]), (.low 32 [31, 30, 28, 16, 64, 96]), (.low 32 [31, 30, 28, 24, 64, 96]), (.low 32 [31, 30, 28, 24, 16, 96]), (.low 32 [31, 30, 28, 24, 16, 64]), (.endpt 31 1), (.endpt 31 2), (.endpt 31 4), (.endpt 31 7), (.endpt 31 11), (.endpt 31 13), (.endpt 31 14), (.endpt 31 19), (.endpt 31 21), (.endpt 31 22), (.endpt 31 25), (.endpt 31 26), (.endpt 31 28), (.up 33 [41, 49, 1]), (.up 34 [36, 38, 42]), (.up 34 [36, 38, 50]), (.up 34 [36, 38, 2]), (.up 34 [36, 38, 98]), (.up 34 [36, 42, 50]), (.up 34 [36, 42, 2]), (.up 34 [36, 42, 98]), (.up 34 [36, 50, 2]), (.up 34 [36, 50, 98]), (.up 34 [36, 2, 98]), (.up 34 [38, 42, 50]), (.up 34 [38, 42, 2]), (.up 34 [38, 42, 98]), (.up 34 [38, 50, 2]), (.up 34 [38, 50, 98]), (.up 34 [38, 2, 98]), (.up 34 [42, 50, 2]), (.up 34 [42, 50, 98]), (.up 34 [42, 2, 98]), (.up 34 [50, 2, 98]), (.low 34 [33, 38, 42, 50, 2, 98]), (.low 34 [33, 36, 42, 50, 2, 98]), (.low 34 [33, 36, 38, 50, 2, 98]), (.low 34 [33, 36, 38, 42, 2, 98]), (.low 34 [33, 36, 38, 42, 50, 98]), (.low 34 [33, 36, 38, 42, 50, 2]), (.cycle [34, 36, 38, 40]), (.cycle [34, 36, 98, 100]), (.endpt 33 0), (.endpt 33 3), (.endpt 33 5), (.endpt 33 6), (.endpt 33 9), (.endpt 33 10), (.endpt 33 12), (.endpt 33 17)] else (if page < 15 then [(.endpt 33 18), (.endpt 33 20), (.endpt 33 23), (.endpt 33 24), (.endpt 33 29), (.endpt 33 30), (.up 35 [36, 39, 43]), (.up 35 [36, 39, 51]), (.up 35 [36, 39, 3]), (.up 35 [36, 39, 99]), (.up 35 [36, 43, 51]), (.up 35 [36, 43, 3]), (.up 35 [36, 43, 99]), (.up 35 [36, 51, 3]), (.up 35 [36, 51, 99]), (.up 35 [36, 3, 99]), (.up 35 [39, 43, 51]), (.up 35 [39, 43, 3]), (.up 35 [39, 43, 99]), (.up 35 [39, 51, 3]), (.up 35 [39, 51, 99]), (.up 35 [39, 3, 99]), (.up 35 [43, 51, 3]), (.up 35 [43, 51, 99]), (.up 35 [43, 3, 99]), (.up 35 [51, 3, 99]), (.low 35 [33, 39, 43, 51, 3, 99]), (.low 35 [36, 33, 43, 51, 3, 99]), (.low 35 [36, 33, 39, 51, 3, 99]), (.low 35 [36, 33, 39, 43, 3, 99]), (.low 35 [36, 33, 39, 43, 51, 99]), (.low 35 [36, 33, 39, 43, 51, 3]), (.cycle [35, 36, 39, 40]), (.cycle [35, 36, 99, 100]), (.cycle [35, 39, 99, 103]), (.endpt 34 0), (.endpt 34 3), (.endpt 34 5), (.endpt 34 6), (.endpt 34 9), (.endpt 34 10), (.endpt 34 12), (.endpt 34 17), (.endpt 34 18), (.endpt 34 20), (.endpt 34 24), (.endpt 34 29), (.endpt 34 33), (.up 36 [35, 34, 40]), (.up 36 [35, 34, 44]), (.up 36 [35, 34, 52]), (.up 36 [35, 34, 4]), (.up 36 [35, 34, 100]), (.up 36 [35, 40, 44]), (.up 36 [35, 40, 52]), (.up 36 [35, 40, 4]), (.up 36 [35, 40, 100]), (.up 36 [35, 44, 52]), (.up 36 [35, 44, 100]), (.up 36 [35, 52, 4]), (.up 36 [35, 52, 100]), (.up 36 [34, 40, 44]), (.up 36 [34, 40, 52]), (.up 36 [34, 40, 4])] else [(.up 36 [34, 40, 100]), (.up 36 [34, 44, 52]), (.up 36 [34, 44, 100]), (.up 36 [34, 52, 4]), (.up 36 [34, 52, 100]), (.up 36 [40, 44, 52]), (.up 36 [40, 44, 100]), (.up 36 [40, 52, 4]), (.up 36 [40, 52, 100]), (.up 36 [40, 4, 100]), (.up 36 [44, 52, 100]), (.low 36 [34, 40, 44, 52, 4, 100]), (.low 36 [35, 40, 44, 52, 4, 100]), (.low 36 [35, 34, 44, 52, 4, 100]), (.low 36 [35, 34, 40, 52, 4, 100]), (.low 36 [35, 34, 40, 44, 4, 100]), (.low 36 [35, 34, 40, 44, 52, 100]), (.low 36 [35, 34, 40, 44, 52, 4]), (.cycle [36, 40, 52, 56]), (.endpt 35 1), (.endpt 35 2), (.endpt 35 4), (.endpt 35 7), (.endpt 35 11), (.endpt 35 13), (.endpt 35 14), (.endpt 35 19), (.endpt 35 21), (.endpt 35 22), (.endpt 35 25), (.endpt 35 26), (.endpt 35 28), (.endpt 35 31), (.up 37 [38, 39, 45]), (.up 37 [38, 39, 53]), (.up 37 [38, 39, 5]), (.up 37 [38, 45, 53]), (.up 37 [38, 45, 5]), (.up 37 [38, 53, 5]), (.up 37 [39, 45, 53]), (.up 37 [39, 45, 5]), (.up 37 [39, 53, 5]), (.up 37 [45, 53, 5]), (.low 37 [39, 33, 45, 53, 5, 101]), (.low 37 [38, 33, 45, 53, 5, 101]), (.low 37 [38, 39, 33, 53, 5, 101]), (.low 37 [38, 39, 33, 45, 5, 101]), (.low 37 [38, 39, 33, 45, 53, 101]), (.cycle [37, 38, 39, 40]), (.endpt 36 0), (.endpt 36 5), (.endpt 36 6), (.endpt 36 12), (.endpt 36 17), (.endpt 36 18), (.endpt 36 20), (.endpt 36 24), (.endpt 36 29), (.endpt 36 30), (.endpt 36 33), (.endpt 36 34), (.up 38 [37, 40, 34]), (.up 38 [37, 40, 46]), (.up 38 [37, 40, 54])])) else (if page < 17 then [(.up 38 [37, 40, 6]), (.up 38 [37, 34, 46]), (.up 38 [37, 34, 54]), (.up 38 [37, 34, 6]), (.up 38 [37, 46, 54]), (.up 38 [37, 46, 6]), (.up 38 [37, 54, 6]), (.up 38 [40, 34, 46]), (.up 38 [40, 34, 54]), (.up 38 [40, 34, 6]), (.up 38 [40, 46, 54]), (.up 38 [40, 46, 6]), (.up 38 [40, 54, 6]), (.up 38 [34, 46, 54]), (.up 38 [34, 46, 6]), (.up 38 [34, 54, 6]), (.up 38 [46, 54, 6]), (.low 38 [40, 34, 46, 54, 6, 102]), (.low 38 [37, 34, 46, 54, 6, 102]), (.low 38 [37, 40, 46, 54, 6, 102]), (.low 38 [37, 40, 34, 54, 6, 102]), (.low 38 [37, 40, 34, 46, 6, 102]), (.low 38 [37, 40, 34, 46, 54, 102]), (.cycle [38, 40, 46, 48]), (.cycle [38, 40, 54, 56]), (.cycle [38, 46, 54, 62]), (.endpt 37 1), (.endpt 37 2), (.endpt 37 4), (.endpt 37 7), (.endpt 37 11), (.endpt 37 13), (.endpt 37 14), (.endpt 37 19), (.endpt 37 21), (.endpt 37 22), (.endpt 37 25), (.endpt 37 26), (.endpt 37 28), (.endpt 37 31), (.endpt 37 35), (.up 39 [40, 37, 35]), (.up 39 [40, 37, 47]), (.up 39 [40, 37, 55]), (.up 39 [40, 37, 7]), (.up 39 [40, 37, 103]), (.up 39 [40, 35, 47]), (.up 39 [40, 35, 55]), (.up 39 [40, 35, 7]), (.up 39 [40, 35, 103]), (.up 39 [40, 47, 55]), (.up 39 [40, 47, 7]), (.up 39 [40, 47, 103]), (.up 39 [40, 55, 7]), (.up 39 [40, 55, 103]), (.up 39 [40, 7, 103]), (.up 39 [37, 35, 47]), (.up 39 [37, 35, 55]), (.up 39 [37, 35, 7]), (.up 39 [37, 35, 103]), (.up 39 [37, 47, 55]), (.up 39 [37, 47, 7]), (.up 39 [37, 47, 103]), (.up 39 [37, 55, 7])] else (if page < 18 then [(.up 39 [37, 55, 103]), (.up 39 [37, 7, 103]), (.up 39 [35, 47, 55]), (.up 39 [35, 47, 7]), (.up 39 [35, 47, 103]), (.up 39 [35, 55, 7]), (.up 39 [35, 55, 103]), (.up 39 [35, 7, 103]), (.up 39 [47, 55, 7]), (.up 39 [47, 55, 103]), (.up 39 [47, 7, 103]), (.up 39 [55, 7, 103]), (.low 39 [37, 35, 47, 55, 7, 103]), (.low 39 [40, 35, 47, 55, 7, 103]), (.low 39 [40, 37, 47, 55, 7, 103]), (.low 39 [40, 37, 35, 55, 7, 103]), (.low 39 [40, 37, 35, 47, 7, 103]), (.low 39 [40, 37, 35, 47, 55, 103]), (.low 39 [40, 37, 35, 47, 55, 7]), (.cycle [39, 40, 47, 48]), (.cycle [39, 40, 55, 56]), (.cycle [39, 47, 55, 63]), (.endpt 38 1), (.endpt 38 2), (.endpt 38 4), (.endpt 38 7), (.endpt 38 11), (.endpt 38 13), (.endpt 38 14), (.endpt 38 19), (.endpt 38 21), (.endpt 38 22), (.endpt 38 25), (.endpt 38 26), (.endpt 38 28), (.endpt 38 31), (.endpt 38 35), (.endpt 38 37), (.up 40 [39, 38, 36]), (.up 40 [39, 38, 48]), (.up 40 [39, 38, 56]), (.up 40 [39, 38, 8]), (.up 40 [39, 36, 48]), (.up 40 [39, 36, 56]), (.up 40 [39, 36, 8]), (.up 40 [39, 48, 56]), (.up 40 [39, 48, 8]), (.up 40 [39, 56, 8]), (.up 40 [38, 36, 48]), (.up 40 [38, 36, 56]), (.up 40 [38, 36, 8]), (.up 40 [38, 48, 56]), (.up 40 [38, 48, 8]), (.up 40 [38, 56, 8]), (.up 40 [36, 48, 56]), (.up 40 [36, 48, 8]), (.up 40 [36, 56, 8]), (.up 40 [48, 56, 8]), (.low 40 [38, 36, 48, 56, 8, 104]), (.low 40 [39, 36, 48, 56, 8, 104]), (.low 40 [39, 38, 48, 56, 8, 104]), (.low 40 [39, 38, 36, 56, 8, 104]), (.low 40 [39, 38, 36, 48, 8, 104]), (.low 40 [39, 38, 36, 48, 56, 104])] else [(.cycle [40, 48, 56, 64]), (.endpt 39 0), (.endpt 39 3), (.endpt 39 5), (.endpt 39 6), (.endpt 39 10), (.endpt 39 12), (.endpt 39 17), (.endpt 39 18), (.endpt 39 20), (.endpt 39 23), (.endpt 39 24), (.endpt 39 33), (.endpt 39 34), (.endpt 39 36), (.up 41 [42, 43, 105]), (.up 41 [42, 45, 105]), (.up 41 [42, 57, 105]), (.up 41 [42, 9, 105]), (.up 41 [43, 45, 105]), (.up 41 [43, 57, 105]), (.up 41 [43, 9, 105]), (.up 41 [45, 57, 105]), (.up 41 [45, 9, 105]), (.up 41 [57, 9, 105]), (.low 41 [42, 43, 45, 33, 57, 9]), (.cycle [41, 42, 105, 106]), (.cycle [41, 43, 105, 107]), (.endpt 40 0), (.endpt 40 3), (.endpt 40 5), (.endpt 40 6), (.endpt 40 9), (.endpt 40 10), (.endpt 40 12), (.endpt 40 17), (.endpt 40 18), (.endpt 40 20), (.endpt 40 23), (.endpt 40 24), (.endpt 40 29), (.endpt 40 30), (.endpt 40 33), (.endpt 40 34), (.endpt 40 36), (.endpt 40 39), (.up 42 [41, 44, 46]), (.up 42 [41, 44, 34]), (.up 42 [41, 44, 58]), (.up 42 [41, 46, 34]), (.up 42 [41, 46, 58]), (.up 42 [41, 46, 10]), (.up 42 [41, 34, 58]), (.up 42 [41, 34, 10]), (.up 42 [41, 58, 10]), (.low 42 [44, 46, 34, 58, 10, 106]), (.endpt 41 1), (.endpt 41 2), (.endpt 41 7), (.endpt 41 11), (.endpt 41 13), (.endpt 41 14), (.endpt 41 19), (.endpt 41 21)]))) else (if page < 22 then (if page < 20 then [(.endpt 41 22), (.endpt 41 25), (.endpt 41 26), (.endpt 41 28), (.endpt 41 31), (.endpt 41 35), (.endpt 41 37), (.endpt 41 38), (.up 43 [44, 41, 47]), (.up 43 [44, 41, 35]), (.up 43 [44, 41, 59]), (.up 43 [41, 47, 35]), (.up 43 [41, 47, 59]), (.up 43 [41, 47, 11]), (.up 43 [41, 35, 59]), (.up 43 [41, 35, 11]), (.up 43 [41, 59, 11]), (.low 43 [44, 47, 35, 59, 11, 107]), (.endpt 42 1), (.endpt 42 2), (.endpt 42 7), (.endpt 42 11), (.endpt 42 13), (.endpt 42 14), (.endpt 42 19), (.endpt 42 21), (.endpt 42 22), (.endpt 42 25), (.endpt 42 26), (.endpt 42 28), (.endpt 42 31), (.endpt 42 35), (.endpt 42 37), (.endpt 42 38), (.up 44 [43, 48, 12]), (.up 44 [43, 36, 12]), (.up 44 [43, 60, 12]), (.up 44 [42, 48, 12]), (.up 44 [42, 36, 12]), (.up 44 [42, 60, 12]), (.up 44 [48, 36, 12]), (.up 44 [48, 60, 12]), (.up 44 [36, 60, 12]), (.low 44 [43, 42, 48, 36, 60, 108]), (.endpt 43 0), (.endpt 43 5), (.endpt 43 6), (.endpt 43 18), (.endpt 43 20), (.endpt 43 24), (.endpt 43 33), (.endpt 43 34), (.endpt 43 39), (.endpt 43 40), (.up 45 [46, 47, 41]), (.up 45 [46, 41, 37]), (.up 45 [46, 41, 61]), (.up 45 [46, 41, 13]), (.up 45 [47, 41, 37]), (.up 45 [47, 41, 61]), (.up 45 [47, 41, 13]), (.up 45 [41, 37, 61]), (.up 45 [41, 37, 13]), (.up 45 [41, 61, 13])] else (if page < 21 then [(.low 45 [46, 47, 37, 61, 13, 109]), (.endpt 44 1), (.endpt 44 4), (.endpt 44 7), (.endpt 44 11), (.endpt 44 13), (.endpt 44 14), (.endpt 44 19), (.endpt 44 21), (.endpt 44 22), (.endpt 44 25), (.endpt 44 26), (.endpt 44 28), (.endpt 44 31), (.endpt 44 35), (.endpt 44 37), (.endpt 44 38), (.up 46 [45, 48, 38]), (.up 46 [45, 48, 62]), (.up 46 [45, 48, 14]), (.up 46 [45, 38, 62]), (.up 46 [45, 38, 14]), (.up 46 [45, 62, 14]), (.up 46 [48, 42, 38]), (.up 46 [48, 42, 62]), (.up 46 [48, 42, 14]), (.up 46 [48, 38, 62]), (.up 46 [48, 38, 14]), (.up 46 [48, 62, 14]), (.up 46 [42, 38, 62]), (.up 46 [42, 38, 14]), (.up 46 [42, 62, 14]), (.up 46 [38, 62, 14]), (.low 46 [48, 42, 38, 62, 14, 110]), (.low 46 [45, 42, 38, 62, 14, 110]), (.low 46 [45, 48, 38, 62, 14, 110]), (.low 46 [45, 48, 42, 62, 14, 110]), (.low 46 [45, 48, 42, 38, 14, 110]), (.low 46 [45, 48, 42, 38, 62, 110]), (.cycle [46, 48, 62, 64]), (.endpt 45 0), (.endpt 45 5), (.endpt 45 6), (.endpt 45 9), (.endpt 45 10), (.endpt 45 12), (.endpt 45 17), (.endpt 45 18), (.endpt 45 20), (.endpt 45 24), (.endpt 45 29), (.endpt 45 33), (.endpt 45 34), (.endpt 45 36), (.endpt 45 39), (.endpt 45 40), (.endpt 45 43), (.up 47 [48, 45, 39]), (.up 47 [48, 45, 63]), (.up 47 [48, 45, 15]), (.up 47 [48, 43, 39]), (.up 47 [48, 43, 63]), (.up 47 [48, 43, 15]), (.up 47 [48, 39, 63])] else [(.up 47 [48, 39, 15]), (.up 47 [48, 63, 15]), (.up 47 [45, 39, 63]), (.up 47 [45, 39, 15]), (.up 47 [45, 63, 15]), (.up 47 [43, 39, 63]), (.up 47 [43, 39, 15]), (.up 47 [43, 63, 15]), (.up 47 [39, 63, 15]), (.low 47 [45, 43, 39, 63, 15, 111]), (.low 47 [48, 43, 39, 63, 15, 111]), (.low 47 [48, 45, 39, 63, 15, 111]), (.low 47 [48, 45, 43, 63, 15, 111]), (.low 47 [48, 45, 43, 39, 15, 111]), (.low 47 [48, 45, 43, 39, 63, 111]), (.cycle [47, 48, 63, 64]), (.endpt 46 0), (.endpt 46 3), (.endpt 46 5), (.endpt 46 6), (.endpt 46 9), (.endpt 46 10), (.endpt 46 12), (.endpt 46 17), (.endpt 46 18), (.endpt 46 20), (.endpt 46 24), (.endpt 46 30), (.endpt 46 33), (.endpt 46 34), (.endpt 46 36), (.endpt 46 39), (.endpt 46 40), (.endpt 46 43), (.endpt 46 45), (.up 48 [47, 46, 44]), (.up 48 [47, 46, 40]), (.up 48 [47, 46, 64]), (.up 48 [47, 46, 16]), (.up 48 [47, 44, 40]), (.up 48 [47, 44, 64]), (.up 48 [47, 40, 64]), (.up 48 [47, 40, 16]), (.up 48 [47, 64, 16]), (.up 48 [46, 44, 40]), (.up 48 [46, 44, 64]), (.up 48 [46, 40, 64]), (.up 48 [46, 40, 16]), (.up 48 [46, 64, 16]), (.up 48 [44, 40, 64]), (.up 48 [40, 64, 16]), (.low 48 [46, 44, 40, 64, 16, 112]), (.low 48 [47, 44, 40, 64, 16, 112]), (.low 48 [47, 46, 40, 64, 16, 112]), (.low 48 [47, 46, 44, 64, 16, 112]), (.low 48 [47, 46, 44, 40, 16, 112]), (.low 48 [47, 46, 44, 40, 64, 112]), (.low 48 [47, 46, 44, 40, 64, 16]), (.endpt 47 1), (.endpt 47 2), (.endpt 47 4), (.endpt 47 7), (.endpt 47 11), (.endpt 47 13)])) else (if page < 24 then (if page < 23 then [(.endpt 47 14), (.endpt 47 19), (.endpt 47 21), (.endpt 47 22), (.endpt 47 25), (.endpt 47 26), (.endpt 47 28), (.endpt 47 31), (.endpt 47 35), (.endpt 47 37), (.endpt 47 38), (.endpt 47 41), (.endpt 47 42), (.endpt 47 44), (.up 49 [50, 51, 113]), (.up 49 [50, 53, 113]), (.up 49 [50, 57, 113]), (.up 49 [50, 17, 113]), (.up 49 [51, 53, 113]), (.up 49 [51, 57, 113]), (.up 49 [51, 17, 113]), (.up 49 [53, 57, 113]), (.up 49 [53, 17, 113]), (.up 49 [57, 17, 113]), (.low 49 [50, 51, 53, 57, 33, 17]), (.endpt 48 0), (.endpt 48 3), (.endpt 48 5), (.endpt 48 6), (.endpt 48 9), (.endpt 48 10), (.endpt 48 12), (.endpt 48 17), (.endpt 48 18), (.endpt 48 20), (.endpt 48 23), (.endpt 48 24), (.endpt 48 29), (.endpt 48 30), (.endpt 48 33), (.endpt 48 34), (.endpt 48 36), (.endpt 48 39), (.endpt 48 40), (.endpt 48 43), (.endpt 48 45), (.endpt 48 46), (.up 50 [49, 52, 54]), (.up 50 [49, 52, 58]), (.up 50 [49, 52, 34]), (.up 50 [49, 52, 18]), (.up 50 [49, 54, 58]), (.up 50 [49, 54, 34]), (.up 50 [49, 54, 18]), (.up 50 [49, 58, 34]), (.up 50 [49, 58, 18]), (.up 50 [49, 34, 18]), (.low 50 [52, 54, 58, 34, 18, 114]), (.endpt 49 1), (.endpt 49 2), (.endpt 49 7), (.endpt 49 11), (.endpt 49 13), (.endpt 49 14)] else [(.endpt 49 19), (.endpt 49 21), (.endpt 49 22), (.endpt 49 25), (.endpt 49 26), (.endpt 49 28), (.endpt 49 31), (.endpt 49 35), (.endpt 49 37), (.endpt 49 38), (.endpt 49 41), (.endpt 49 42), (.endpt 49 47), (.up 51 [52, 49, 55]), (.up 51 [52, 49, 59]), (.up 51 [52, 49, 35]), (.up 51 [52, 49, 19]), (.up 51 [49, 55, 59]), (.up 51 [49, 55, 35]), (.up 51 [49, 55, 19]), (.up 51 [49, 59, 35]), (.up 51 [49, 59, 19]), (.up 51 [49, 35, 19]), (.low 51 [52, 55, 59, 35, 19, 115]), (.endpt 50 1), (.endpt 50 2), (.endpt 50 7), (.endpt 50 11), (.endpt 50 13), (.endpt 50 14), (.endpt 50 19), (.endpt 50 21), (.endpt 50 22), (.endpt 50 25), (.endpt 50 26), (.endpt 50 31), (.endpt 50 35), (.endpt 50 38), (.endpt 50 41), (.endpt 50 42), (.endpt 50 47), (.up 52 [51, 56, 60]), (.up 52 [51, 56, 36]), (.up 52 [51, 56, 20]), (.up 52 [51, 60, 36]), (.up 52 [51, 60, 20]), (.up 52 [51, 36, 20]), (.up 52 [50, 56, 60]), (.up 52 [50, 56, 36]), (.up 52 [50, 56, 20]), (.up 52 [50, 60, 36]), (.up 52 [50, 60, 20]), (.up 52 [50, 36, 20]), (.up 52 [56, 60, 36]), (.up 52 [56, 60, 20]), (.up 52 [56, 36, 20]), (.up 52 [60, 36, 20]), (.low 52 [51, 56, 60, 36, 20, 116]), (.low 52 [51, 50, 60, 36, 20, 116]), (.low 52 [51, 50, 56, 36, 20, 116]), (.low 52 [51, 50, 56, 60, 20, 116]), (.low 52 [51, 50, 56, 60, 36, 116]), (.cycle [52, 56, 60, 64]), (.endpt 51 0)]) else (if page < 25 then [(.endpt 51 3), (.endpt 51 5), (.endpt 51 6), (.endpt 51 9), (.endpt 51 12), (.endpt 51 17), (.endpt 51 18), (.endpt 51 20), (.endpt 51 23), (.endpt 51 24), (.endpt 51 29), (.endpt 51 33), (.endpt 51 34), (.endpt 51 36), (.endpt 51 39), (.endpt 51 40), (.endpt 51 43), (.endpt 51 45), (.endpt 51 46), (.endpt 51 48), (.up 53 [54, 55, 49]), (.up 53 [54, 49, 61]), (.up 53 [54, 49, 37]), (.up 53 [54, 49, 21]), (.up 53 [55, 49, 61]), (.up 53 [55, 49, 37]), (.up 53 [55, 49, 21]), (.up 53 [49, 61, 37]), (.up 53 [49, 61, 21]), (.up 53 [49, 37, 21]), (.low 53 [54, 55, 61, 37, 21, 117]), (.endpt 52 4), (.endpt 52 7), (.endpt 52 14), (.endpt 52 21), (.endpt 52 22), (.endpt 52 28), (.endpt 52 31), (.endpt 52 37), (.endpt 52 38), (.endpt 52 44), (.endpt 52 47), (.up 54 [53, 56, 62]), (.up 54 [53, 56, 38]), (.up 54 [53, 56, 22]), (.up 54 [53, 62, 38]), (.up 54 [53, 62, 22]), (.up 54 [53, 38, 22]), (.up 54 [56, 50, 62]), (.up 54 [56, 50, 38]), (.up 54 [56, 50, 22]), (.up 54 [56, 62, 38]), (.up 54 [56, 62, 22]), (.up 54 [56, 38, 22]), (.up 54 [50, 62, 38]), (.up 54 [50, 62, 22]), (.up 54 [50, 38, 22]), (.up 54 [62, 38, 22]), (.low 54 [53, 50, 62, 38, 22, 118]), (.low 54 [53, 56, 62, 38, 22, 118]), (.low 54 [53, 56, 50, 38, 22, 118]), (.low 54 [53, 56, 50, 62, 22, 118]), (.low 54 [53, 56, 50, 62, 38, 118]), (.cycle [54, 56, 62, 64])] else [(.endpt 53 0), (.endpt 53 5), (.endpt 53 6), (.endpt 53 10), (.endpt 53 12), (.endpt 53 17), (.endpt 53 18), (.endpt 53 20), (.endpt 53 23), (.endpt 53 24), (.endpt 53 30), (.endpt 53 33), (.endpt 53 34), (.endpt 53 36), (.endpt 53 39), (.endpt 53 40), (.endpt 53 45), (.endpt 53 46), (.endpt 53 48), (.endpt 53 51), (.up 55 [56, 53, 63]), (.up 55 [56, 53, 39]), (.up 55 [56, 53, 23]), (.up 55 [56, 51, 63]), (.up 55 [56, 51, 39]), (.up 55 [56, 51, 23]), (.up 55 [56, 63, 39]), (.up 55 [56, 63, 23]), (.up 55 [56, 39, 23]), (.up 55 [53, 63, 39]), (.up 55 [53, 63, 23]), (.up 55 [53, 39, 23]), (.up 55 [51, 63, 39]), (.up 55 [51, 63, 23]), (.up 55 [51, 39, 23]), (.up 55 [63, 39, 23]), (.low 55 [53, 51, 63, 39, 23, 119]), (.low 55 [56, 51, 63, 39, 23, 119]), (.low 55 [56, 53, 51, 39, 23, 119]), (.low 55 [56, 53, 51, 63, 23, 119]), (.low 55 [56, 53, 51, 63, 39, 119]), (.cycle [55, 56, 63, 64]), (.endpt 54 0), (.endpt 54 5), (.endpt 54 6), (.endpt 54 9), (.endpt 54 10), (.endpt 54 12), (.endpt 54 17), (.endpt 54 18), (.endpt 54 20), (.endpt 54 23), (.endpt 54 24), (.endpt 54 29), (.endpt 54 30), (.endpt 54 33), (.endpt 54 34), (.endpt 54 36), (.endpt 54 39), (.endpt 54 40), (.endpt 54 43), (.endpt 54 45), (.endpt 54 46), (.endpt 54 48)]))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then [(.endpt 54 51), (.endpt 54 53), (.up 56 [55, 54, 52]), (.up 56 [55, 54, 64]), (.up 56 [55, 54, 40]), (.up 56 [55, 54, 24]), (.up 56 [55, 52, 64]), (.up 56 [55, 52, 40]), (.up 56 [55, 52, 24]), (.up 56 [55, 64, 40]), (.up 56 [55, 64, 24]), (.up 56 [55, 40, 24]), (.up 56 [54, 52, 64]), (.up 56 [54, 52, 40]), (.up 56 [54, 52, 24]), (.up 56 [54, 64, 40]), (.up 56 [54, 64, 24]), (.up 56 [54, 40, 24]), (.up 56 [52, 64, 40]), (.up 56 [52, 64, 24]), (.up 56 [52, 40, 24]), (.up 56 [64, 40, 24]), (.low 56 [54, 52, 64, 40, 24, 120]), (.low 56 [55, 52, 64, 40, 24, 120]), (.low 56 [55, 54, 64, 40, 24, 120]), (.low 56 [55, 54, 52, 40, 24, 120]), (.low 56 [55, 54, 52, 64, 24, 120]), (.low 56 [55, 54, 52, 64, 40, 120]), (.endpt 55 1), (.endpt 55 2), (.endpt 55 4), (.endpt 55 7), (.endpt 55 11), (.endpt 55 13), (.endpt 55 14), (.endpt 55 19), (.endpt 55 21), (.endpt 55 22), (.endpt 55 25), (.endpt 55 26), (.endpt 55 28), (.endpt 55 31), (.endpt 55 35), (.endpt 55 37), (.endpt 55 38), (.endpt 55 41), (.endpt 55 42), (.endpt 55 44), (.endpt 55 47), (.endpt 55 49), (.endpt 55 50), (.endpt 55 52), (.up 57 [58, 49, 41]), (.up 57 [59, 49, 41]), (.up 57 [61, 49, 41]), (.up 57 [49, 41, 25]), (.up 58 [60, 62, 50]), (.up 58 [60, 62, 42]), (.up 58 [60, 62, 26]), (.up 58 [60, 50, 42]), (.up 58 [60, 50, 26]), (.up 58 [60, 42, 26]), (.up 58 [62, 50, 42]), (.up 58 [62, 50, 26])] else (if page < 28 then [(.up 58 [62, 42, 26]), (.up 58 [50, 42, 26]), (.low 58 [57, 62, 50, 42, 26, 122]), (.low 58 [57, 60, 50, 42, 26, 122]), (.low 58 [57, 60, 62, 42, 26, 122]), (.low 58 [57, 60, 62, 50, 26, 122]), (.low 58 [57, 60, 62, 50, 42, 122]), (.cycle [58, 60, 62, 64]), (.endpt 57 0), (.endpt 57 3), (.endpt 57 5), (.endpt 57 6), (.endpt 57 9), (.endpt 57 10), (.endpt 57 12), (.endpt 57 17), (.endpt 57 18), (.endpt 57 20), (.endpt 57 23), (.endpt 57 24), (.endpt 57 29), (.endpt 57 30), (.endpt 57 33), (.endpt 57 34), (.endpt 57 36), (.endpt 57 39), (.endpt 57 40), (.endpt 57 43), (.endpt 57 45), (.endpt 57 46), (.endpt 57 48), (.endpt 57 51), (.endpt 57 53), (.endpt 57 54), (.up 59 [60, 63, 51]), (.up 59 [60, 63, 43]), (.up 59 [60, 63, 27]), (.up 59 [60, 51, 43]), (.up 59 [60, 51, 27]), (.up 59 [60, 43, 27]), (.up 59 [63, 51, 43]), (.up 59 [63, 51, 27]), (.up 59 [63, 43, 27]), (.up 59 [51, 43, 27]), (.low 59 [57, 63, 51, 43, 27, 123]), (.low 59 [60, 57, 51, 43, 27, 123]), (.low 59 [60, 57, 63, 43, 27, 123]), (.low 59 [60, 57, 63, 51, 27, 123]), (.low 59 [60, 57, 63, 51, 43, 123]), (.cycle [59, 60, 63, 64]), (.endpt 58 0), (.endpt 58 5), (.endpt 58 6), (.endpt 58 9), (.endpt 58 10), (.endpt 58 12), (.endpt 58 17), (.endpt 58 18), (.endpt 58 20), (.endpt 58 23), (.endpt 58 24), (.endpt 58 29), (.endpt 58 33), (.endpt 58 34)] else [(.endpt 58 36), (.endpt 58 39), (.endpt 58 40), (.endpt 58 43), (.endpt 58 45), (.endpt 58 46), (.endpt 58 48), (.endpt 58 51), (.endpt 58 53), (.endpt 58 54), (.endpt 58 57), (.up 60 [59, 58, 64]), (.up 60 [59, 58, 52]), (.up 60 [59, 58, 44]), (.up 60 [59, 58, 28]), (.up 60 [59, 58, 124]), (.up 60 [59, 64, 52]), (.up 60 [59, 64, 44]), (.up 60 [59, 64, 28]), (.up 60 [59, 64, 124]), (.up 60 [59, 52, 44]), (.up 60 [59, 52, 28]), (.up 60 [59, 52, 124]), (.up 60 [59, 44, 124]), (.up 60 [58, 64, 52]), (.up 60 [58, 64, 44]), (.up 60 [58, 64, 28]), (.up 60 [58, 64, 124]), (.up 60 [58, 52, 44]), (.up 60 [58, 52, 28]), (.up 60 [58, 52, 124]), (.up 60 [58, 44, 124]), (.up 60 [64, 52, 44]), (.up 60 [64, 52, 28]), (.up 60 [64, 52, 124]), (.up 60 [64, 44, 124]), (.up 60 [64, 28, 124]), (.up 60 [52, 44, 124]), (.low 60 [58, 64, 52, 44, 28, 124]), (.low 60 [59, 64, 52, 44, 28, 124]), (.low 60 [59, 58, 52, 44, 28, 124]), (.low 60 [59, 58, 64, 44, 28, 124]), (.low 60 [59, 58, 64, 52, 28, 124]), (.low 60 [59, 58, 64, 52, 44, 124]), (.low 60 [59, 58, 64, 52, 44, 28]), (.endpt 59 1), (.endpt 59 2), (.endpt 59 4), (.endpt 59 7), (.endpt 59 11), (.endpt 59 13), (.endpt 59 14), (.endpt 59 19), (.endpt 59 21), (.endpt 59 22), (.endpt 59 25), (.endpt 59 26), (.endpt 59 28), (.endpt 59 31), (.endpt 59 35), (.endpt 59 37), (.endpt 59 38), (.endpt 59 41), (.endpt 59 42)])) else (if page < 30 then [(.endpt 59 44), (.endpt 59 47), (.endpt 59 49), (.endpt 59 50), (.endpt 59 52), (.endpt 59 55), (.up 61 [62, 63, 53]), (.up 61 [62, 63, 45]), (.up 61 [62, 63, 29]), (.up 61 [62, 53, 45]), (.up 61 [62, 53, 29]), (.up 61 [62, 45, 29]), (.up 61 [63, 53, 45]), (.up 61 [63, 53, 29]), (.up 61 [63, 45, 29]), (.up 61 [53, 45, 29]), (.low 61 [63, 57, 53, 45, 29, 125]), (.low 61 [62, 57, 53, 45, 29, 125]), (.low 61 [62, 63, 57, 45, 29, 125]), (.low 61 [62, 63, 57, 53, 29, 125]), (.low 61 [62, 63, 57, 53, 45, 125]), (.cycle [61, 62, 63, 64]), (.endpt 60 0), (.endpt 60 3), (.endpt 60 5), (.endpt 60 6), (.endpt 60 12), (.endpt 60 17), (.endpt 60 18), (.endpt 60 20), (.endpt 60 23), (.endpt 60 24), (.endpt 60 29), (.endpt 60 30), (.endpt 60 33), (.endpt 60 34), (.endpt 60 36), (.endpt 60 39), (.endpt 60 40), (.endpt 60 45), (.endpt 60 46), (.endpt 60 48), (.endpt 60 51), (.endpt 60 53), (.endpt 60 54), (.endpt 60 57), (.endpt 60 58), (.up 62 [61, 64, 58]), (.up 62 [61, 64, 54]), (.up 62 [61, 64, 46]), (.up 62 [61, 64, 30]), (.up 62 [61, 58, 54]), (.up 62 [61, 58, 46]), (.up 62 [61, 58, 30]), (.up 62 [61, 54, 46]), (.up 62 [61, 54, 30]), (.up 62 [61, 46, 30]), (.up 62 [64, 58, 54]), (.up 62 [64, 58, 46]), (.up 62 [64, 58, 30]), (.up 62 [64, 54, 46]), (.up 62 [64, 54, 30]), (.up 62 [64, 46, 30]), (.up 62 [58, 54, 46])] else (if page < 31 then [(.up 62 [58, 54, 30]), (.up 62 [58, 46, 30]), (.up 62 [54, 46, 30]), (.low 62 [64, 58, 54, 46, 30, 126]), (.low 62 [61, 58, 54, 46, 30, 126]), (.low 62 [61, 64, 54, 46, 30, 126]), (.low 62 [61, 64, 58, 46, 30, 126]), (.low 62 [61, 64, 58, 54, 30, 126]), (.low 62 [61, 64, 58, 54, 46, 126]), (.endpt 61 1), (.endpt 61 2), (.endpt 61 4), (.endpt 61 7), (.endpt 61 11), (.endpt 61 13), (.endpt 61 14), (.endpt 61 19), (.endpt 61 21), (.endpt 61 22), (.endpt 61 25), (.endpt 61 26), (.endpt 61 28), (.endpt 61 31), (.endpt 61 35), (.endpt 61 37), (.endpt 61 38), (.endpt 61 41), (.endpt 61 42), (.endpt 61 44), (.endpt 61 47), (.endpt 61 49), (.endpt 61 52), (.endpt 61 55), (.endpt 61 59), (.up 63 [64, 61, 59]), (.up 63 [64, 61, 55]), (.up 63 [64, 61, 47]), (.up 63 [64, 61, 31]), (.up 63 [64, 59, 55]), (.up 63 [64, 59, 47]), (.up 63 [64, 59, 31]), (.up 63 [64, 55, 47]), (.up 63 [64, 55, 31]), (.up 63 [64, 47, 31]), (.up 63 [61, 59, 55]), (.up 63 [61, 59, 47]), (.up 63 [61, 59, 31]), (.up 63 [61, 55, 47]), (.up 63 [61, 55, 31]), (.up 63 [61, 47, 31]), (.up 63 [59, 55, 47]), (.up 63 [59, 55, 31]), (.up 63 [59, 47, 31]), (.up 63 [55, 47, 31]), (.low 63 [61, 59, 55, 47, 31, 127]), (.low 63 [64, 59, 55, 47, 31, 127]), (.low 63 [64, 61, 55, 47, 31, 127]), (.low 63 [64, 61, 59, 47, 31, 127]), (.low 63 [64, 61, 59, 55, 31, 127]), (.low 63 [64, 61, 59, 55, 47, 127]), (.endpt 62 1), (.endpt 62 2), (.endpt 62 4), (.endpt 62 7)] else [(.endpt 62 11), (.endpt 62 13), (.endpt 62 14), (.endpt 62 19), (.endpt 62 21), (.endpt 62 22), (.endpt 62 25), (.endpt 62 26), (.endpt 62 28), (.endpt 62 31), (.endpt 62 35), (.endpt 62 37), (.endpt 62 38), (.endpt 62 41), (.endpt 62 42), (.endpt 62 44), (.endpt 62 47), (.endpt 62 49), (.endpt 62 50), (.endpt 62 52), (.endpt 62 55), (.endpt 62 59), (.endpt 62 61), (.up 64 [63, 62, 60]), (.up 64 [63, 62, 56]), (.up 64 [63, 62, 48]), (.up 64 [63, 62, 32]), (.up 64 [63, 60, 56]), (.up 64 [63, 60, 48]), (.up 64 [63, 60, 32]), (.up 64 [63, 56, 48]), (.up 64 [63, 56, 32]), (.up 64 [63, 48, 32]), (.up 64 [62, 60, 56]), (.up 64 [62, 60, 48]), (.up 64 [62, 60, 32]), (.up 64 [62, 56, 48]), (.up 64 [62, 56, 32]), (.up 64 [62, 48, 32]), (.up 64 [60, 56, 48]), (.up 64 [60, 56, 32]), (.up 64 [60, 48, 32]), (.up 64 [56, 48, 32]), (.low 64 [62, 60, 56, 48, 32, 128]), (.low 64 [63, 60, 56, 48, 32, 128]), (.low 64 [63, 62, 56, 48, 32, 128]), (.low 64 [63, 62, 60, 48, 32, 128]), (.low 64 [63, 62, 60, 56, 32, 128]), (.low 64 [63, 62, 60, 56, 48, 128]), (.endpt 63 0), (.endpt 63 6), (.endpt 63 9), (.endpt 63 12), (.endpt 63 17), (.endpt 63 18), (.endpt 63 20), (.endpt 63 24), (.endpt 63 29), (.endpt 63 30), (.endpt 63 33), (.endpt 63 34), (.endpt 63 36), (.endpt 63 40), (.endpt 63 43)]))) else (if page < 35 then (if page < 33 then [(.endpt 63 45), (.endpt 63 46), (.endpt 63 48), (.endpt 63 51), (.endpt 63 53), (.endpt 63 54), (.endpt 63 57), (.endpt 63 58), (.endpt 63 60), (.up 65 [66, 67, 1]), (.up 65 [66, 69, 1]), (.up 65 [66, 73, 1]), (.up 65 [66, 81, 1]), (.up 65 [67, 69, 1]), (.up 65 [67, 73, 1]), (.up 65 [67, 81, 1]), (.up 65 [69, 73, 1]), (.up 65 [69, 81, 1]), (.up 65 [73, 81, 1]), (.low 65 [66, 67, 69, 73, 81, 97]), (.up 66 [65, 68, 70]), (.up 66 [65, 68, 82]), (.up 66 [65, 68, 98]), (.up 66 [65, 70, 74]), (.up 66 [65, 70, 82]), (.up 66 [65, 70, 98]), (.up 66 [65, 74, 82]), (.up 66 [65, 74, 98]), (.up 66 [65, 82, 98]), (.low 66 [68, 70, 74, 82, 98, 2]), (.up 67 [68, 65, 71]), (.up 67 [68, 65, 83]), (.up 67 [68, 65, 99]), (.up 67 [65, 71, 75]), (.up 67 [65, 71, 83]), (.up 67 [65, 71, 99]), (.up 67 [65, 75, 83]), (.up 67 [65, 75, 99]), (.up 67 [65, 83, 99]), (.low 67 [68, 71, 75, 83, 99, 3]), (.up 68 [67, 72, 76]), (.up 68 [67, 76, 84]), (.up 68 [67, 76, 100]), (.up 68 [66, 72, 76]), (.up 68 [66, 76, 84]), (.up 68 [66, 76, 100]), (.up 68 [72, 76, 84]), (.up 68 [72, 76, 100]), (.up 68 [76, 84, 100]), (.low 68 [67, 66, 72, 84, 100, 4]), (.up 69 [70, 71, 65]), (.up 69 [70, 65, 77]), (.up 69 [70, 65, 85]), (.up 69 [70, 65, 101]), (.up 69 [71, 65, 77]), (.up 69 [71, 65, 85]), (.up 69 [71, 65, 101]), (.up 69 [65, 77, 85]), (.up 69 [65, 77, 101]), (.up 69 [65, 85, 101]), (.low 69 [70, 71, 77, 85, 101, 5]), (.up 70 [69, 72, 78]), (.up 70 [69, 72, 86]), (.up 70 [69, 72, 102])] else (if page < 34 then [(.up 70 [69, 78, 86]), (.up 70 [69, 78, 102]), (.up 70 [69, 86, 102]), (.up 70 [72, 66, 78]), (.up 70 [72, 66, 86]), (.up 70 [72, 66, 102]), (.up 70 [72, 78, 86]), (.up 70 [72, 78, 102]), (.up 70 [72, 86, 102]), (.up 70 [66, 78, 86]), (.up 70 [66, 78, 102]), (.up 70 [66, 86, 102]), (.up 70 [78, 86, 102]), (.up 70 [86, 102, 6]), (.low 70 [72, 66, 78, 86, 102, 6]), (.low 70 [69, 66, 78, 86, 102, 6]), (.low 70 [69, 72, 78, 86, 102, 6]), (.low 70 [69, 72, 66, 86, 102, 6]), (.low 70 [69, 72, 66, 78, 102, 6]), (.low 70 [69, 72, 66, 78, 86, 6]), (.cycle [70, 72, 86, 88]), (.cycle [70, 72, 102, 104]), (.cycle [70, 78, 86, 94]), (.cycle [70, 78, 102, 110]), (.cycle [70, 86, 102, 118]), (.up 71 [72, 69, 79]), (.up 71 [72, 69, 87]), (.up 71 [72, 69, 103]), (.up 71 [72, 67, 79]), (.up 71 [72, 67, 87]), (.up 71 [72, 67, 103]), (.up 71 [72, 79, 87]), (.up 71 [72, 79, 103]), (.up 71 [72, 87, 103]), (.up 71 [69, 79, 87]), (.up 71 [69, 79, 103]), (.up 71 [69, 87, 103]), (.up 71 [67, 79, 87]), (.up 71 [67, 79, 103]), (.up 71 [67, 87, 103]), (.up 71 [79, 87, 103]), (.low 71 [69, 67, 79, 87, 103, 7]), (.low 71 [72, 67, 79, 87, 103, 7]), (.low 71 [72, 69, 79, 87, 103, 7]), (.low 71 [72, 69, 67, 87, 103, 7]), (.low 71 [72, 69, 67, 79, 103, 7]), (.low 71 [72, 69, 67, 79, 87, 7]), (.cycle [71, 72, 87, 88]), (.cycle [71, 72, 103, 104]), (.cycle [71, 79, 87, 95]), (.cycle [71, 79, 103, 111]), (.cycle [71, 87, 103, 119]), (.up 72 [71, 70, 68]), (.up 72 [71, 70, 80]), (.up 72 [71, 70, 88]), (.up 72 [71, 70, 104]), (.up 72 [71, 68, 88]), (.up 72 [71, 68, 104]), (.up 72 [71, 80, 88]), (.up 72 [71, 80, 104]), (.up 72 [71, 88, 104]), (.up 72 [70, 68, 88]), (.up 72 [70, 68, 104]), (.up 72 [70, 80, 88])] else [(.up 72 [70, 80, 104]), (.up 72 [70, 88, 104]), (.up 72 [68, 88, 104]), (.up 72 [80, 88, 104]), (.low 72 [70, 68, 80, 88, 104, 8]), (.low 72 [71, 68, 80, 88, 104, 8]), (.low 72 [71, 70, 80, 88, 104, 8]), (.low 72 [71, 70, 68, 88, 104, 8]), (.low 72 [71, 70, 68, 80, 104, 8]), (.low 72 [71, 70, 68, 80, 88, 8]), (.cycle [72, 88, 104, 120]), (.up 73 [74, 65, 105]), (.up 73 [75, 65, 105]), (.up 73 [77, 65, 105]), (.up 73 [65, 89, 105]), (.up 74 [76, 78, 66]), (.up 74 [76, 78, 90]), (.up 74 [76, 78, 106]), (.up 74 [76, 66, 90]), (.up 74 [76, 66, 106]), (.up 74 [76, 90, 106]), (.low 74 [73, 78, 66, 90, 106, 10]), (.up 75 [76, 79, 67]), (.up 75 [76, 79, 91]), (.up 75 [76, 79, 107]), (.up 75 [76, 67, 91]), (.up 75 [76, 67, 107]), (.up 75 [76, 91, 107]), (.low 75 [73, 79, 67, 91, 107, 11]), (.up 76 [75, 74, 12]), (.up 76 [75, 80, 12]), (.up 76 [75, 68, 12]), (.up 76 [75, 92, 12]), (.up 76 [75, 108, 12]), (.up 76 [74, 80, 12]), (.up 76 [74, 68, 12]), (.up 76 [74, 92, 12]), (.up 76 [74, 108, 12]), (.up 76 [80, 68, 12]), (.up 76 [80, 92, 12]), (.up 76 [80, 108, 12]), (.up 76 [68, 92, 12]), (.up 76 [68, 108, 12]), (.up 76 [92, 108, 12]), (.low 76 [75, 74, 80, 68, 92, 108]), (.up 77 [78, 79, 69]), (.up 77 [78, 79, 93]), (.up 77 [78, 79, 109]), (.up 77 [78, 69, 93]), (.up 77 [78, 69, 109]), (.up 77 [78, 93, 109]), (.up 77 [79, 69, 93]), (.up 77 [79, 69, 109]), (.up 77 [79, 93, 109]), (.up 77 [69, 93, 109]), (.low 77 [79, 73, 69, 93, 109, 13]), (.low 77 [78, 73, 69, 93, 109, 13]), (.low 77 [78, 79, 73, 93, 109, 13]), (.low 77 [78, 79, 73, 69, 109, 13]), (.low 77 [78, 79, 73, 69, 93, 13]), (.cycle [77, 78, 93, 94]), (.cycle [77, 79, 93, 95]), (.up 78 [77, 80, 70]), (.up 78 [77, 80, 94])])) else (if page < 37 then (if page < 36 then [(.up 78 [77, 80, 110]), (.up 78 [77, 80, 14]), (.up 78 [77, 74, 70]), (.up 78 [77, 74, 94]), (.up 78 [77, 74, 110]), (.up 78 [77, 74, 14]), (.up 78 [77, 70, 94]), (.up 78 [77, 70, 110]), (.up 78 [77, 70, 14]), (.up 78 [77, 94, 110]), (.up 78 [77, 94, 14]), (.up 78 [77, 110, 14]), (.up 78 [80, 70, 94]), (.up 78 [80, 70, 110]), (.up 78 [80, 70, 14]), (.up 78 [80, 94, 110]), (.up 78 [80, 94, 14]), (.up 78 [80, 110, 14]), (.up 78 [74, 70, 94]), (.up 78 [74, 70, 110]), (.up 78 [74, 70, 14]), (.up 78 [74, 94, 110]), (.up 78 [74, 94, 14]), (.up 78 [74, 110, 14]), (.up 78 [70, 94, 110]), (.up 78 [70, 94, 14]), (.up 78 [70, 110, 14]), (.up 78 [94, 110, 14]), (.low 78 [80, 74, 70, 94, 110, 14]), (.low 78 [77, 74, 70, 94, 110, 14]), (.low 78 [77, 80, 70, 94, 110, 14]), (.low 78 [77, 80, 74, 94, 110, 14]), (.low 78 [77, 80, 74, 70, 110, 14]), (.low 78 [77, 80, 74, 70, 94, 14]), (.low 78 [77, 80, 74, 70, 94, 110]), (.cycle [78, 94, 110, 126]), (.up 79 [80, 77, 71]), (.up 79 [80, 77, 95]), (.up 79 [80, 77, 111]), (.up 79 [80, 77, 15]), (.up 79 [80, 71, 95]), (.up 79 [80, 71, 111]), (.up 79 [80, 71, 15]), (.up 79 [80, 95, 111]), (.up 79 [80, 95, 15]), (.up 79 [77, 75, 71]), (.up 79 [77, 75, 95]), (.up 79 [77, 75, 111]), (.up 79 [77, 75, 15]), (.up 79 [77, 71, 95]), (.up 79 [77, 71, 111]), (.up 79 [77, 71, 15]), (.up 79 [77, 95, 111]), (.up 79 [77, 95, 15]), (.up 79 [77, 111, 15]), (.up 79 [75, 71, 95]), (.up 79 [75, 71, 111]), (.up 79 [75, 71, 15]), (.up 79 [75, 95, 111]), (.up 79 [75, 95, 15]), (.up 79 [75, 111, 15]), (.up 79 [71, 95, 111]), (.up 79 [71, 95, 15]), (.up 79 [71, 111, 15])] else [(.up 79 [95, 111, 15]), (.low 79 [77, 75, 71, 95, 111, 15]), (.low 79 [80, 75, 71, 95, 111, 15]), (.low 79 [80, 77, 71, 95, 111, 15]), (.low 79 [80, 77, 75, 95, 111, 15]), (.low 79 [80, 77, 75, 71, 111, 15]), (.low 79 [80, 77, 75, 71, 95, 15]), (.low 79 [80, 77, 75, 71, 95, 111]), (.cycle [79, 95, 111, 127]), (.up 80 [79, 78, 76]), (.up 80 [79, 76, 72]), (.up 80 [79, 76, 96]), (.up 80 [79, 76, 112]), (.up 80 [78, 76, 72]), (.up 80 [78, 76, 96]), (.up 80 [78, 76, 112]), (.up 80 [76, 72, 96]), (.up 80 [76, 72, 112]), (.up 80 [76, 96, 112]), (.low 80 [79, 78, 72, 96, 112, 16]), (.up 81 [82, 65, 113]), (.up 81 [83, 65, 113]), (.up 81 [85, 65, 113]), (.up 81 [89, 65, 113]), (.up 82 [84, 86, 90]), (.up 82 [84, 86, 66]), (.up 82 [84, 86, 114]), (.up 82 [84, 90, 66]), (.up 82 [84, 90, 114]), (.up 82 [84, 66, 114]), (.up 82 [86, 90, 66]), (.up 82 [86, 90, 114]), (.up 82 [86, 66, 114]), (.up 82 [90, 66, 114]), (.low 82 [81, 86, 90, 66, 114, 18]), (.low 82 [81, 84, 90, 66, 114, 18]), (.low 82 [81, 84, 86, 66, 114, 18]), (.low 82 [81, 84, 86, 90, 114, 18]), (.low 82 [81, 84, 86, 90, 66, 18]), (.cycle [82, 84, 86, 88]), (.cycle [82, 84, 114, 116]), (.cycle [82, 86, 90, 94]), (.up 83 [84, 87, 91]), (.up 83 [84, 87, 67]), (.up 83 [84, 87, 115]), (.up 83 [84, 91, 67]), (.up 83 [84, 91, 115]), (.up 83 [84, 67, 115]), (.up 83 [87, 91, 67]), (.up 83 [87, 91, 115]), (.up 83 [87, 67, 115]), (.up 83 [91, 67, 115]), (.low 83 [81, 87, 91, 67, 115, 19]), (.low 83 [84, 81, 91, 67, 115, 19]), (.low 83 [84, 81, 87, 67, 115, 19]), (.low 83 [84, 81, 87, 91, 115, 19]), (.low 83 [84, 81, 87, 91, 67, 19]), (.cycle [83, 84, 87, 88]), (.cycle [83, 87, 91, 95]), (.cycle [83, 91, 115, 123]), (.up 84 [83, 82, 88]), (.up 84 [83, 82, 92]), (.up 84 [83, 82, 68]), (.up 84 [83, 82, 116])]) else (if page < 38 then [(.up 84 [83, 82, 20]), (.up 84 [83, 88, 92]), (.up 84 [83, 88, 68]), (.up 84 [83, 88, 116]), (.up 84 [83, 88, 20]), (.up 84 [83, 92, 116]), (.up 84 [83, 92, 20]), (.up 84 [83, 68, 116]), (.up 84 [83, 68, 20]), (.up 84 [83, 116, 20]), (.up 84 [82, 88, 92]), (.up 84 [82, 88, 68]), (.up 84 [82, 88, 116]), (.up 84 [82, 88, 20]), (.up 84 [82, 92, 116]), (.up 84 [82, 92, 20]), (.up 84 [82, 68, 116]), (.up 84 [82, 68, 20]), (.up 84 [82, 116, 20]), (.up 84 [88, 92, 116]), (.up 84 [88, 92, 20]), (.up 84 [88, 68, 116]), (.up 84 [88, 68, 20]), (.up 84 [88, 116, 20]), (.up 84 [92, 116, 20]), (.up 84 [68, 116, 20]), (.low 84 [82, 88, 92, 68, 116, 20]), (.low 84 [83, 88, 92, 68, 116, 20]), (.low 84 [83, 82, 92, 68, 116, 20]), (.low 84 [83, 82, 88, 68, 116, 20]), (.low 84 [83, 82, 88, 92, 116, 20]), (.low 84 [83, 82, 88, 92, 68, 20]), (.low 84 [83, 82, 88, 92, 68, 116]), (.cycle [84, 88, 92, 96]), (.cycle [84, 88, 116, 120]), (.up 85 [86, 87, 93]), (.up 85 [86, 87, 69]), (.up 85 [86, 87, 117]), (.up 85 [86, 93, 69]), (.up 85 [86, 93, 117]), (.up 85 [86, 69, 117]), (.up 85 [87, 93, 69]), (.up 85 [87, 93, 117]), (.up 85 [87, 69, 117]), (.up 85 [93, 69, 117]), (.low 85 [87, 81, 93, 69, 117, 21]), (.low 85 [86, 81, 93, 69, 117, 21]), (.low 85 [86, 87, 81, 69, 117, 21]), (.low 85 [86, 87, 81, 93, 117, 21]), (.low 85 [86, 87, 81, 93, 69, 21]), (.cycle [85, 86, 87, 88]), (.cycle [85, 86, 93, 94]), (.cycle [85, 87, 93, 95]), (.up 86 [85, 88, 82]), (.up 86 [85, 88, 94]), (.up 86 [85, 88, 70]), (.up 86 [85, 88, 118]), (.up 86 [85, 88, 22]), (.up 86 [85, 82, 94]), (.up 86 [85, 82, 70]), (.up 86 [85, 82, 118]), (.up 86 [85, 82, 22]), (.up 86 [85, 94, 70]), (.up 86 [85, 94, 118])] else [(.up 86 [85, 94, 22]), (.up 86 [85, 70, 118]), (.up 86 [85, 70, 22]), (.up 86 [85, 118, 22]), (.up 86 [88, 82, 94]), (.up 86 [88, 82, 70]), (.up 86 [88, 82, 118]), (.up 86 [88, 82, 22]), (.up 86 [88, 94, 70]), (.up 86 [88, 94, 118]), (.up 86 [88, 94, 22]), (.up 86 [88, 70, 118]), (.up 86 [88, 70, 22]), (.up 86 [88, 118, 22]), (.up 86 [82, 94, 70]), (.up 86 [82, 94, 118]), (.up 86 [82, 94, 22]), (.up 86 [82, 70, 118]), (.up 86 [82, 70, 22]), (.up 86 [82, 118, 22]), (.up 86 [94, 70, 118]), (.up 86 [94, 70, 22]), (.up 86 [94, 118, 22]), (.up 86 [70, 118, 22]), (.low 86 [88, 82, 94, 70, 118, 22]), (.low 86 [85, 82, 94, 70, 118, 22]), (.low 86 [85, 88, 94, 70, 118, 22]), (.low 86 [85, 88, 82, 70, 118, 22]), (.low 86 [85, 88, 82, 94, 118, 22]), (.low 86 [85, 88, 82, 94, 70, 22]), (.low 86 [85, 88, 82, 94, 70, 118]), (.cycle [86, 88, 94, 96]), (.cycle [86, 88, 118, 120]), (.cycle [86, 94, 118, 126]), (.up 87 [88, 85, 83]), (.up 87 [88, 85, 95]), (.up 87 [88, 85, 71]), (.up 87 [88, 85, 119]), (.up 87 [88, 83, 95]), (.up 87 [88, 83, 71]), (.up 87 [88, 83, 119]), (.up 87 [88, 95, 71]), (.up 87 [88, 95, 119]), (.up 87 [88, 71, 119]), (.up 87 [85, 83, 95]), (.up 87 [85, 83, 71]), (.up 87 [85, 83, 119]), (.up 87 [85, 95, 71]), (.up 87 [85, 95, 119]), (.up 87 [85, 71, 119]), (.up 87 [83, 95, 71]), (.up 87 [83, 95, 119]), (.up 87 [83, 71, 119]), (.up 87 [95, 71, 119]), (.low 87 [85, 83, 95, 71, 119, 23]), (.low 87 [88, 83, 95, 71, 119, 23]), (.low 87 [88, 85, 95, 71, 119, 23]), (.low 87 [88, 85, 83, 71, 119, 23]), (.low 87 [88, 85, 83, 95, 119, 23]), (.low 87 [88, 85, 83, 95, 71, 23]), (.cycle [87, 88, 95, 96]), (.cycle [87, 88, 119, 120]), (.cycle [87, 95, 119, 127]), (.up 88 [87, 86, 84])])))) else (if page < 46 then (if page < 42 then (if page < 40 then [(.up 88 [87, 86, 96]), (.up 88 [87, 86, 72]), (.up 88 [87, 86, 120]), (.up 88 [87, 84, 96]), (.up 88 [87, 84, 72]), (.up 88 [87, 84, 120]), (.up 88 [87, 96, 72]), (.up 88 [87, 96, 120]), (.up 88 [87, 72, 120]), (.up 88 [86, 84, 96]), (.up 88 [86, 84, 72]), (.up 88 [86, 84, 120]), (.up 88 [86, 96, 72]), (.up 88 [86, 96, 120]), (.up 88 [86, 72, 120]), (.up 88 [84, 96, 72]), (.up 88 [84, 96, 120]), (.up 88 [84, 72, 120]), (.up 88 [96, 72, 120]), (.low 88 [86, 84, 96, 72, 120, 24]), (.low 88 [87, 84, 96, 72, 120, 24]), (.low 88 [87, 86, 96, 72, 120, 24]), (.low 88 [87, 86, 84, 72, 120, 24]), (.low 88 [87, 86, 84, 96, 120, 24]), (.low 88 [87, 86, 84, 96, 72, 24]), (.cycle [88, 96, 120, 128]), (.up 89 [90, 91, 93]), (.up 89 [90, 91, 25]), (.up 89 [90, 93, 25]), (.up 89 [91, 93, 25]), (.low 89 [91, 93, 81, 73, 121, 25]), (.low 89 [90, 93, 81, 73, 121, 25]), (.low 89 [90, 91, 81, 73, 121, 25]), (.low 89 [90, 91, 93, 81, 73, 121]), (.cycle [89, 90, 93, 94]), (.cycle [89, 91, 93, 95]), (.up 90 [89, 92, 94]), (.up 90 [89, 92, 82]), (.up 90 [89, 92, 122]), (.up 90 [89, 92, 26]), (.up 90 [89, 94, 82]), (.up 90 [89, 94, 74]), (.up 90 [89, 94, 122]), (.up 90 [89, 94, 26]), (.up 90 [89, 82, 74]), (.up 90 [89, 82, 122]), (.up 90 [89, 82, 26]), (.up 90 [89, 74, 122]), (.up 90 [89, 74, 26]), (.up 90 [89, 122, 26]), (.up 90 [92, 94, 82]), (.up 90 [92, 94, 26]), (.up 90 [92, 82, 122]), (.up 90 [92, 82, 26]), (.up 90 [92, 122, 26]), (.up 90 [94, 82, 74]), (.up 90 [94, 82, 122]), (.up 90 [94, 82, 26]), (.up 90 [94, 74, 122]), (.up 90 [94, 74, 26]), (.up 90 [94, 122, 26]), (.up 90 [82, 74, 122]), (.up 90 [82, 74, 26]), (.up 90 [82, 122, 26])] else (if page < 41 then [(.up 90 [74, 122, 26]), (.low 90 [92, 94, 82, 74, 122, 26]), (.low 90 [89, 94, 82, 74, 122, 26]), (.low 90 [89, 92, 82, 74, 122, 26]), (.low 90 [89, 92, 94, 74, 122, 26]), (.low 90 [89, 92, 94, 82, 122, 26]), (.low 90 [89, 92, 94, 82, 74, 26]), (.low 90 [89, 92, 94, 82, 74, 122]), (.cycle [90, 94, 122, 126]), (.up 91 [92, 89, 95]), (.up 91 [92, 89, 83]), (.up 91 [92, 89, 123]), (.up 91 [92, 95, 83]), (.up 91 [92, 95, 123]), (.up 91 [92, 95, 27]), (.up 91 [92, 83, 123]), (.up 91 [89, 95, 83]), (.up 91 [89, 95, 75]), (.up 91 [89, 95, 123]), (.up 91 [89, 95, 27]), (.up 91 [89, 83, 75]), (.up 91 [89, 83, 123]), (.up 91 [89, 83, 27]), (.up 91 [89, 75, 123]), (.up 91 [89, 75, 27]), (.up 91 [89, 123, 27]), (.up 91 [95, 83, 75]), (.up 91 [95, 83, 123]), (.up 91 [95, 83, 27]), (.up 91 [95, 75, 123]), (.up 91 [95, 75, 27]), (.up 91 [95, 123, 27]), (.up 91 [83, 75, 123]), (.up 91 [83, 75, 27]), (.up 91 [83, 123, 27]), (.up 91 [75, 123, 27]), (.low 91 [89, 95, 83, 75, 123, 27]), (.low 91 [92, 95, 83, 75, 123, 27]), (.low 91 [92, 89, 83, 75, 123, 27]), (.low 91 [92, 89, 95, 75, 123, 27]), (.low 91 [92, 89, 95, 83, 123, 27]), (.low 91 [92, 89, 95, 83, 75, 27]), (.low 91 [92, 89, 95, 83, 75, 123]), (.cycle [91, 95, 123, 127]), (.up 92 [91, 90, 76]), (.up 92 [91, 96, 76]), (.up 92 [91, 84, 76]), (.up 92 [91, 76, 124]), (.up 92 [90, 96, 76]), (.up 92 [90, 84, 76]), (.up 92 [90, 76, 124]), (.up 92 [96, 84, 76]), (.up 92 [96, 76, 124]), (.up 92 [84, 76, 124]), (.low 92 [91, 90, 96, 84, 124, 28]), (.up 93 [94, 95, 89]), (.up 93 [94, 95, 85]), (.up 93 [94, 95, 77]), (.up 93 [94, 95, 125]), (.up 93 [94, 95, 29]), (.up 93 [94, 89, 85]), (.up 93 [94, 89, 77]), (.up 93 [94, 89, 125]), (.up 93 [94, 89, 29])] else [(.up 93 [94, 85, 77]), (.up 93 [94, 85, 125]), (.up 93 [94, 85, 29]), (.up 93 [94, 77, 125]), (.up 93 [94, 77, 29]), (.up 93 [94, 125, 29]), (.up 93 [95, 89, 85]), (.up 93 [95, 89, 77]), (.up 93 [95, 89, 125]), (.up 93 [95, 89, 29]), (.up 93 [95, 85, 77]), (.up 93 [95, 85, 125]), (.up 93 [95, 85, 29]), (.up 93 [95, 77, 125]), (.up 93 [95, 77, 29]), (.up 93 [95, 125, 29]), (.up 93 [89, 85, 77]), (.up 93 [89, 85, 125]), (.up 93 [89, 85, 29]), (.up 93 [89, 77, 125]), (.up 93 [89, 77, 29]), (.up 93 [89, 125, 29]), (.up 93 [85, 77, 125]), (.up 93 [85, 77, 29]), (.up 93 [85, 125, 29]), (.up 93 [77, 125, 29]), (.low 93 [95, 89, 85, 77, 125, 29]), (.low 93 [94, 89, 85, 77, 125, 29]), (.low 93 [94, 95, 85, 77, 125, 29]), (.low 93 [94, 95, 89, 77, 125, 29]), (.low 93 [94, 95, 89, 85, 125, 29]), (.low 93 [94, 95, 89, 85, 77, 29]), (.low 93 [94, 95, 89, 85, 77, 125]), (.cycle [93, 94, 95, 96]), (.cycle [93, 94, 125, 126]), (.cycle [93, 95, 125, 127]), (.up 94 [93, 96, 90]), (.up 94 [93, 96, 86]), (.up 94 [93, 96, 78]), (.up 94 [93, 96, 126]), (.up 94 [93, 90, 86]), (.up 94 [93, 90, 78]), (.up 94 [93, 90, 126]), (.up 94 [93, 86, 78]), (.up 94 [93, 86, 126]), (.up 94 [93, 78, 126]), (.up 94 [96, 90, 86]), (.up 94 [96, 90, 78]), (.up 94 [96, 90, 126]), (.up 94 [96, 86, 78]), (.up 94 [96, 86, 126]), (.up 94 [96, 78, 126]), (.up 94 [90, 86, 78]), (.up 94 [90, 86, 126]), (.up 94 [90, 78, 126]), (.up 94 [86, 78, 126]), (.low 94 [96, 90, 86, 78, 126, 30]), (.low 94 [93, 90, 86, 78, 126, 30]), (.low 94 [93, 96, 86, 78, 126, 30]), (.low 94 [93, 96, 90, 78, 126, 30]), (.low 94 [93, 96, 90, 86, 126, 30]), (.low 94 [93, 96, 90, 86, 78, 30]), (.cycle [94, 96, 126, 128]), (.up 95 [96, 93, 91])])) else (if page < 44 then (if page < 43 then [(.up 95 [96, 93, 87]), (.up 95 [96, 93, 79]), (.up 95 [96, 93, 127]), (.up 95 [96, 91, 87]), (.up 95 [96, 91, 79]), (.up 95 [96, 91, 127]), (.up 95 [96, 87, 79]), (.up 95 [96, 87, 127]), (.up 95 [96, 79, 127]), (.up 95 [93, 91, 87]), (.up 95 [93, 91, 79]), (.up 95 [93, 91, 127]), (.up 95 [93, 87, 79]), (.up 95 [93, 87, 127]), (.up 95 [93, 79, 127]), (.up 95 [91, 87, 79]), (.up 95 [91, 87, 127]), (.up 95 [91, 79, 127]), (.up 95 [87, 79, 127]), (.low 95 [93, 91, 87, 79, 127, 31]), (.low 95 [96, 91, 87, 79, 127, 31]), (.low 95 [96, 93, 87, 79, 127, 31]), (.low 95 [96, 93, 91, 79, 127, 31]), (.low 95 [96, 93, 91, 87, 127, 31]), (.low 95 [96, 93, 91, 87, 79, 31]), (.cycle [95, 96, 127, 128]), (.up 96 [95, 94, 92]), (.up 96 [95, 94, 88]), (.up 96 [95, 94, 80]), (.up 96 [95, 94, 128]), (.up 96 [95, 94, 32]), (.up 96 [95, 92, 88]), (.up 96 [95, 92, 128]), (.up 96 [95, 92, 32]), (.up 96 [95, 88, 80]), (.up 96 [95, 88, 128]), (.up 96 [95, 88, 32]), (.up 96 [95, 80, 128]), (.up 96 [95, 80, 32]), (.up 96 [95, 128, 32]), (.up 96 [94, 92, 88]), (.up 96 [94, 92, 128]), (.up 96 [94, 92, 32]), (.up 96 [94, 88, 80]), (.up 96 [94, 88, 128]), (.up 96 [94, 88, 32]), (.up 96 [94, 80, 128]), (.up 96 [94, 80, 32]), (.up 96 [94, 128, 32]), (.up 96 [92, 88, 128]), (.up 96 [92, 88, 32]), (.up 96 [92, 128, 32]), (.up 96 [88, 80, 128]), (.up 96 [88, 80, 32]), (.up 96 [88, 128, 32]), (.up 96 [80, 128, 32]), (.low 96 [94, 92, 88, 80, 128, 32]), (.low 96 [95, 92, 88, 80, 128, 32]), (.low 96 [95, 94, 88, 80, 128, 32]), (.low 96 [95, 94, 92, 80, 128, 32]), (.low 96 [95, 94, 92, 88, 128, 32]), (.low 96 [95, 94, 92, 88, 80, 32]), (.low 96 [95, 94, 92, 88, 80, 128]), (.up 97 [105, 113, 65])] else [(.up 98 [100, 102, 106]), (.up 98 [100, 102, 114]), (.up 98 [100, 102, 66]), (.up 98 [100, 102, 34]), (.up 98 [100, 106, 114]), (.up 98 [100, 106, 66]), (.up 98 [100, 106, 34]), (.up 98 [100, 114, 66]), (.up 98 [100, 114, 34]), (.up 98 [100, 66, 34]), (.up 98 [102, 106, 114]), (.up 98 [102, 106, 66]), (.up 98 [102, 106, 34]), (.up 98 [102, 114, 66]), (.up 98 [102, 114, 34]), (.up 98 [102, 66, 34]), (.up 98 [106, 114, 66]), (.up 98 [106, 114, 34]), (.up 98 [106, 66, 34]), (.up 98 [114, 66, 34]), (.low 98 [97, 102, 106, 114, 66, 34]), (.low 98 [97, 100, 106, 114, 66, 34]), (.low 98 [97, 100, 102, 114, 66, 34]), (.low 98 [97, 100, 102, 106, 66, 34]), (.low 98 [97, 100, 102, 106, 114, 34]), (.low 98 [97, 100, 102, 106, 114, 66]), (.cycle [98, 100, 102, 104]), (.up 99 [100, 103, 107]), (.up 99 [100, 103, 115]), (.up 99 [100, 103, 67]), (.up 99 [100, 103, 35]), (.up 99 [100, 107, 115]), (.up 99 [100, 107, 67]), (.up 99 [100, 107, 35]), (.up 99 [100, 115, 67]), (.up 99 [100, 115, 35]), (.up 99 [100, 67, 35]), (.up 99 [103, 107, 115]), (.up 99 [103, 107, 67]), (.up 99 [103, 107, 35]), (.up 99 [103, 115, 67]), (.up 99 [103, 115, 35]), (.up 99 [103, 67, 35]), (.up 99 [107, 115, 67]), (.up 99 [107, 115, 35]), (.up 99 [107, 67, 35]), (.up 99 [115, 67, 35]), (.low 99 [97, 103, 107, 115, 67, 35]), (.low 99 [100, 97, 107, 115, 67, 35]), (.low 99 [100, 97, 103, 115, 67, 35]), (.low 99 [100, 97, 103, 107, 67, 35]), (.low 99 [100, 97, 103, 107, 115, 35]), (.low 99 [100, 97, 103, 107, 115, 67]), (.cycle [99, 100, 103, 104]), (.up 100 [99, 98, 104]), (.up 100 [99, 98, 108]), (.up 100 [99, 98, 116]), (.up 100 [99, 98, 68]), (.up 100 [99, 98, 36]), (.up 100 [99, 104, 108]), (.up 100 [99, 104, 116]), (.up 100 [99, 104, 68]), (.up 100 [99, 104, 36]), (.up 100 [99, 108, 116])]) else (if page < 45 then [(.up 100 [99, 108, 36]), (.up 100 [99, 116, 68]), (.up 100 [99, 116, 36]), (.up 100 [98, 104, 108]), (.up 100 [98, 104, 116]), (.up 100 [98, 104, 68]), (.up 100 [98, 104, 36]), (.up 100 [98, 108, 116]), (.up 100 [98, 108, 36]), (.up 100 [98, 116, 68]), (.up 100 [98, 116, 36]), (.up 100 [98, 68, 36]), (.up 100 [104, 108, 116]), (.up 100 [104, 108, 36]), (.up 100 [104, 116, 68]), (.up 100 [104, 116, 36]), (.up 100 [104, 68, 36]), (.up 100 [108, 116, 36]), (.low 100 [98, 104, 108, 116, 68, 36]), (.low 100 [99, 104, 108, 116, 68, 36]), (.low 100 [99, 98, 108, 116, 68, 36]), (.low 100 [99, 98, 104, 116, 68, 36]), (.low 100 [99, 98, 104, 108, 68, 36]), (.low 100 [99, 98, 104, 108, 116, 36]), (.low 100 [99, 98, 104, 108, 116, 68]), (.cycle [100, 104, 116, 120]), (.up 101 [102, 103, 109]), (.up 101 [102, 103, 117]), (.up 101 [102, 103, 69]), (.up 101 [102, 109, 117]), (.up 101 [102, 109, 69]), (.up 101 [102, 117, 69]), (.up 101 [103, 109, 117]), (.up 101 [103, 109, 69]), (.up 101 [103, 117, 69]), (.up 101 [109, 117, 69]), (.low 101 [103, 97, 109, 117, 69, 37]), (.low 101 [102, 97, 109, 117, 69, 37]), (.low 101 [102, 103, 97, 117, 69, 37]), (.low 101 [102, 103, 97, 109, 69, 37]), (.low 101 [102, 103, 97, 109, 117, 37]), (.cycle [101, 102, 103, 104]), (.up 102 [101, 104, 98]), (.up 102 [101, 104, 110]), (.up 102 [101, 104, 118]), (.up 102 [101, 104, 70]), (.up 102 [101, 98, 110]), (.up 102 [101, 98, 118]), (.up 102 [101, 98, 70]), (.up 102 [101, 110, 118]), (.up 102 [101, 110, 70]), (.up 102 [101, 118, 70]), (.up 102 [104, 98, 110]), (.up 102 [104, 98, 118]), (.up 102 [104, 98, 70]), (.up 102 [104, 110, 118]), (.up 102 [104, 110, 70]), (.up 102 [104, 118, 70]), (.up 102 [98, 110, 118]), (.up 102 [98, 110, 70]), (.up 102 [98, 118, 70]), (.up 102 [110, 118, 70]), (.low 102 [104, 98, 110, 118, 70, 38]), (.low 102 [101, 98, 110, 118, 70, 38])] else [(.low 102 [101, 104, 110, 118, 70, 38]), (.low 102 [101, 104, 98, 118, 70, 38]), (.low 102 [101, 104, 98, 110, 70, 38]), (.low 102 [101, 104, 98, 110, 118, 38]), (.cycle [102, 104, 110, 112]), (.cycle [102, 104, 118, 120]), (.cycle [102, 110, 118, 126]), (.up 103 [104, 101, 99]), (.up 103 [104, 101, 111]), (.up 103 [104, 101, 119]), (.up 103 [104, 101, 71]), (.up 103 [104, 101, 39]), (.up 103 [104, 99, 111]), (.up 103 [104, 99, 119]), (.up 103 [104, 99, 71]), (.up 103 [104, 99, 39]), (.up 103 [104, 111, 119]), (.up 103 [104, 111, 71]), (.up 103 [104, 111, 39]), (.up 103 [104, 119, 71]), (.up 103 [104, 119, 39]), (.up 103 [104, 71, 39]), (.up 103 [101, 99, 111]), (.up 103 [101, 99, 119]), (.up 103 [101, 99, 71]), (.up 103 [101, 99, 39]), (.up 103 [101, 111, 119]), (.up 103 [101, 111, 71]), (.up 103 [101, 111, 39]), (.up 103 [101, 119, 71]), (.up 103 [101, 119, 39]), (.up 103 [101, 71, 39]), (.up 103 [99, 111, 119]), (.up 103 [99, 111, 71]), (.up 103 [99, 111, 39]), (.up 103 [99, 119, 71]), (.up 103 [99, 119, 39]), (.up 103 [99, 71, 39]), (.up 103 [111, 119, 71]), (.up 103 [111, 119, 39]), (.up 103 [111, 71, 39]), (.up 103 [119, 71, 39]), (.low 103 [101, 99, 111, 119, 71, 39]), (.low 103 [104, 99, 111, 119, 71, 39]), (.low 103 [104, 101, 111, 119, 71, 39]), (.low 103 [104, 101, 99, 119, 71, 39]), (.low 103 [104, 101, 99, 111, 71, 39]), (.low 103 [104, 101, 99, 111, 119, 39]), (.low 103 [104, 101, 99, 111, 119, 71]), (.cycle [103, 104, 111, 112]), (.cycle [103, 104, 119, 120]), (.cycle [103, 111, 119, 127]), (.up 104 [103, 102, 100]), (.up 104 [103, 102, 112]), (.up 104 [103, 102, 120]), (.up 104 [103, 102, 72]), (.up 104 [103, 100, 112]), (.up 104 [103, 100, 120]), (.up 104 [103, 100, 72]), (.up 104 [103, 112, 120]), (.up 104 [103, 112, 72]), (.up 104 [103, 120, 72]), (.up 104 [102, 100, 112]), (.up 104 [102, 100, 120])]))) else (if page < 49 then (if page < 47 then [(.up 104 [102, 100, 72]), (.up 104 [102, 112, 120]), (.up 104 [102, 112, 72]), (.up 104 [102, 120, 72]), (.up 104 [100, 112, 120]), (.up 104 [100, 112, 72]), (.up 104 [100, 120, 72]), (.up 104 [112, 120, 72]), (.low 104 [102, 100, 112, 120, 72, 40]), (.low 104 [103, 100, 112, 120, 72, 40]), (.low 104 [103, 102, 112, 120, 72, 40]), (.low 104 [103, 102, 100, 120, 72, 40]), (.low 104 [103, 102, 100, 112, 72, 40]), (.low 104 [103, 102, 100, 112, 120, 40]), (.cycle [104, 112, 120, 128]), (.up 105 [106, 107, 41]), (.up 105 [106, 109, 41]), (.up 105 [106, 121, 41]), (.up 105 [106, 73, 41]), (.up 105 [107, 109, 41]), (.up 105 [107, 121, 41]), (.up 105 [107, 73, 41]), (.up 105 [109, 121, 41]), (.up 105 [109, 73, 41]), (.up 105 [121, 73, 41]), (.low 105 [106, 107, 109, 97, 121, 73]), (.up 106 [105, 108, 110]), (.up 106 [105, 108, 98]), (.up 106 [105, 108, 122]), (.up 106 [105, 110, 98]), (.up 106 [105, 110, 122]), (.up 106 [105, 110, 74]), (.up 106 [105, 98, 122]), (.up 106 [105, 98, 74]), (.up 106 [105, 122, 74]), (.low 106 [108, 110, 98, 122, 74, 42]), (.up 107 [108, 105, 111]), (.up 107 [108, 105, 99]), (.up 107 [108, 105, 123]), (.up 107 [105, 111, 99]), (.up 107 [105, 111, 123]), (.up 107 [105, 111, 75]), (.up 107 [105, 99, 123]), (.up 107 [105, 99, 75]), (.up 107 [105, 123, 75]), (.low 107 [108, 111, 99, 123, 75, 43]), (.up 108 [107, 112, 76]), (.up 108 [107, 100, 76]), (.up 108 [107, 124, 76]), (.up 108 [106, 112, 76]), (.up 108 [106, 100, 76]), (.up 108 [106, 124, 76]), (.up 108 [112, 100, 76]), (.up 108 [112, 124, 76]), (.up 108 [100, 124, 76]), (.low 108 [107, 106, 112, 100, 124, 44]), (.up 109 [110, 111, 105]), (.up 109 [110, 105, 101]), (.up 109 [110, 105, 125]), (.up 109 [110, 105, 77]), (.up 109 [111, 105, 101]), (.up 109 [111, 105, 125]), (.up 109 [111, 105, 77]), (.up 109 [105, 101, 125])] else (if page < 48 then [(.up 109 [105, 101, 77]), (.up 109 [105, 125, 77]), (.low 109 [110, 111, 101, 125, 77, 45]), (.up 110 [109, 112, 102]), (.up 110 [109, 112, 126]), (.up 110 [109, 112, 78]), (.up 110 [109, 102, 126]), (.up 110 [109, 102, 78]), (.up 110 [109, 126, 78]), (.up 110 [112, 106, 102]), (.up 110 [112, 106, 126]), (.up 110 [112, 106, 78]), (.up 110 [112, 102, 126]), (.up 110 [112, 102, 78]), (.up 110 [112, 126, 78]), (.up 110 [106, 102, 126]), (.up 110 [106, 102, 78]), (.up 110 [106, 126, 78]), (.up 110 [102, 126, 78]), (.low 110 [112, 106, 102, 126, 78, 46]), (.low 110 [109, 106, 102, 126, 78, 46]), (.low 110 [109, 112, 102, 126, 78, 46]), (.low 110 [109, 112, 106, 126, 78, 46]), (.low 110 [109, 112, 106, 102, 78, 46]), (.low 110 [109, 112, 106, 102, 126, 46]), (.cycle [110, 112, 126, 128]), (.up 111 [112, 109, 103]), (.up 111 [112, 109, 127]), (.up 111 [112, 109, 79]), (.up 111 [112, 107, 103]), (.up 111 [112, 107, 127]), (.up 111 [112, 107, 79]), (.up 111 [112, 103, 127]), (.up 111 [112, 103, 79]), (.up 111 [112, 127, 79]), (.up 111 [109, 103, 127]), (.up 111 [109, 103, 79]), (.up 111 [109, 127, 79]), (.up 111 [107, 103, 127]), (.up 111 [107, 103, 79]), (.up 111 [107, 127, 79]), (.up 111 [103, 127, 79]), (.low 111 [109, 107, 103, 127, 79, 47]), (.low 111 [112, 107, 103, 127, 79, 47]), (.low 111 [112, 109, 103, 127, 79, 47]), (.low 111 [112, 109, 107, 127, 79, 47]), (.low 111 [112, 109, 107, 103, 79, 47]), (.low 111 [112, 109, 107, 103, 127, 47]), (.cycle [111, 112, 127, 128]), (.up 112 [111, 110, 108]), (.up 112 [111, 110, 104]), (.up 112 [111, 110, 128]), (.up 112 [111, 110, 80]), (.up 112 [111, 108, 104]), (.up 112 [111, 108, 128]), (.up 112 [111, 104, 128]), (.up 112 [111, 104, 80]), (.up 112 [111, 128, 80]), (.up 112 [110, 108, 104]), (.up 112 [110, 108, 128]), (.up 112 [110, 104, 128]), (.up 112 [110, 104, 80]), (.up 112 [110, 128, 80]), (.up 112 [108, 104, 128])] else [(.up 112 [104, 128, 80]), (.low 112 [110, 108, 104, 128, 80, 48]), (.low 112 [111, 108, 104, 128, 80, 48]), (.low 112 [111, 110, 104, 128, 80, 48]), (.low 112 [111, 110, 108, 128, 80, 48]), (.low 112 [111, 110, 108, 104, 80, 48]), (.low 112 [111, 110, 108, 104, 128, 48]), (.up 113 [114, 115, 49]), (.up 113 [114, 117, 49]), (.up 113 [114, 121, 49]), (.up 113 [114, 81, 49]), (.up 113 [115, 117, 49]), (.up 113 [115, 121, 49]), (.up 113 [115, 81, 49]), (.up 113 [117, 121, 49]), (.up 113 [117, 81, 49]), (.up 113 [121, 81, 49]), (.low 113 [114, 115, 117, 121, 97, 81]), (.up 114 [113, 116, 118]), (.up 114 [113, 116, 122]), (.up 114 [113, 116, 98]), (.up 114 [113, 116, 82]), (.up 114 [113, 118, 122]), (.up 114 [113, 118, 98]), (.up 114 [113, 118, 82]), (.up 114 [113, 122, 98]), (.up 114 [113, 122, 82]), (.up 114 [113, 98, 82]), (.low 114 [116, 118, 122, 98, 82, 50]), (.up 115 [116, 113, 119]), (.up 115 [116, 113, 123]), (.up 115 [116, 113, 99]), (.up 115 [116, 113, 83]), (.up 115 [113, 119, 123]), (.up 115 [113, 119, 99]), (.up 115 [113, 119, 83]), (.up 115 [113, 123, 99]), (.up 115 [113, 123, 83]), (.up 115 [113, 99, 83]), (.low 115 [116, 119, 123, 99, 83, 51]), (.up 116 [115, 120, 124]), (.up 116 [115, 120, 100]), (.up 116 [115, 120, 84]), (.up 116 [115, 124, 100]), (.up 116 [115, 124, 84]), (.up 116 [115, 100, 84]), (.up 116 [114, 120, 124]), (.up 116 [114, 120, 100]), (.up 116 [114, 120, 84]), (.up 116 [114, 124, 100]), (.up 116 [114, 124, 84]), (.up 116 [114, 100, 84]), (.up 116 [120, 124, 100]), (.up 116 [120, 124, 84]), (.up 116 [120, 100, 84]), (.up 116 [124, 100, 84]), (.low 116 [114, 120, 124, 100, 84, 52]), (.low 116 [115, 120, 124, 100, 84, 52]), (.low 116 [115, 114, 124, 100, 84, 52]), (.low 116 [115, 114, 120, 100, 84, 52]), (.low 116 [115, 114, 120, 124, 84, 52]), (.low 116 [115, 114, 120, 124, 100, 52]), (.cycle [116, 120, 124, 128]), (.up 117 [118, 119, 113])])) else (if page < 51 then (if page < 50 then [(.up 117 [118, 113, 125]), (.up 117 [118, 113, 101]), (.up 117 [118, 113, 85]), (.up 117 [119, 113, 125]), (.up 117 [119, 113, 101]), (.up 117 [119, 113, 85]), (.up 117 [113, 125, 101]), (.up 117 [113, 125, 85]), (.up 117 [113, 101, 85]), (.low 117 [118, 119, 125, 101, 85, 53]), (.up 118 [117, 120, 126]), (.up 118 [117, 120, 102]), (.up 118 [117, 120, 86]), (.up 118 [117, 126, 102]), (.up 118 [117, 126, 86]), (.up 118 [117, 102, 86]), (.up 118 [120, 114, 126]), (.up 118 [120, 114, 102]), (.up 118 [120, 114, 86]), (.up 118 [120, 126, 102]), (.up 118 [120, 126, 86]), (.up 118 [120, 102, 86]), (.up 118 [114, 126, 102]), (.up 118 [114, 126, 86]), (.up 118 [114, 102, 86]), (.up 118 [126, 102, 86]), (.low 118 [120, 114, 126, 102, 86, 54]), (.low 118 [117, 114, 126, 102, 86, 54]), (.low 118 [117, 120, 126, 102, 86, 54]), (.low 118 [117, 120, 114, 102, 86, 54]), (.low 118 [117, 120, 114, 126, 86, 54]), (.low 118 [117, 120, 114, 126, 102, 54]), (.cycle [118, 120, 126, 128]), (.up 119 [120, 117, 127]), (.up 119 [120, 117, 103]), (.up 119 [120, 117, 87]), (.up 119 [120, 115, 127]), (.up 119 [120, 115, 103]), (.up 119 [120, 115, 87]), (.up 119 [120, 127, 103]), (.up 119 [120, 127, 87]), (.up 119 [120, 103, 87]), (.up 119 [117, 127, 103]), (.up 119 [117, 127, 87]), (.up 119 [117, 103, 87]), (.up 119 [115, 127, 103]), (.up 119 [115, 127, 87]), (.up 119 [115, 103, 87]), (.up 119 [127, 103, 87]), (.low 119 [117, 115, 127, 103, 87, 55]), (.low 119 [120, 115, 127, 103, 87, 55]), (.low 119 [120, 117, 127, 103, 87, 55]), (.low 119 [120, 117, 115, 103, 87, 55]), (.low 119 [120, 117, 115, 127, 87, 55]), (.low 119 [120, 117, 115, 127, 103, 55]), (.cycle [119, 120, 127, 128]), (.up 120 [119, 118, 116]), (.up 120 [119, 118, 128]), (.up 120 [119, 118, 104]), (.up 120 [119, 118, 88]), (.up 120 [119, 116, 128]), (.up 120 [119, 116, 104]), (.up 120 [119, 116, 88]), (.up 120 [119, 128, 104])] else [(.up 120 [119, 128, 88]), (.up 120 [119, 104, 88]), (.up 120 [118, 116, 128]), (.up 120 [118, 116, 104]), (.up 120 [118, 116, 88]), (.up 120 [118, 128, 104]), (.up 120 [118, 128, 88]), (.up 120 [118, 104, 88]), (.up 120 [116, 128, 104]), (.up 120 [116, 128, 88]), (.up 120 [116, 104, 88]), (.up 120 [128, 104, 88]), (.low 120 [118, 116, 128, 104, 88, 56]), (.low 120 [119, 116, 128, 104, 88, 56]), (.low 120 [119, 118, 128, 104, 88, 56]), (.low 120 [119, 118, 116, 104, 88, 56]), (.low 120 [119, 118, 116, 128, 88, 56]), (.low 120 [119, 118, 116, 128, 104, 56]), (.up 121 [122, 113, 105]), (.up 121 [123, 113, 105]), (.up 121 [125, 113, 105]), (.up 121 [113, 105, 89]), (.up 122 [124, 126, 114]), (.up 122 [124, 126, 106]), (.up 122 [124, 126, 90]), (.up 122 [124, 114, 106]), (.up 122 [124, 114, 90]), (.up 122 [124, 106, 90]), (.up 122 [126, 114, 106]), (.up 122 [126, 114, 90]), (.up 122 [126, 106, 90]), (.up 122 [114, 106, 90]), (.low 122 [121, 126, 114, 106, 90, 58]), (.low 122 [121, 124, 114, 106, 90, 58]), (.low 122 [121, 124, 126, 106, 90, 58]), (.low 122 [121, 124, 126, 114, 90, 58]), (.low 122 [121, 124, 126, 114, 106, 58]), (.cycle [122, 124, 126, 128]), (.up 123 [124, 127, 115]), (.up 123 [124, 127, 107]), (.up 123 [124, 127, 91]), (.up 123 [124, 115, 107]), (.up 123 [124, 115, 91]), (.up 123 [124, 107, 91]), (.up 123 [127, 115, 107]), (.up 123 [127, 115, 91]), (.up 123 [127, 107, 91]), (.up 123 [115, 107, 91]), (.low 123 [121, 127, 115, 107, 91, 59]), (.low 123 [124, 121, 115, 107, 91, 59]), (.low 123 [124, 121, 127, 107, 91, 59]), (.low 123 [124, 121, 127, 115, 91, 59]), (.low 123 [124, 121, 127, 115, 107, 59]), (.cycle [123, 124, 127, 128]), (.up 124 [123, 122, 128]), (.up 124 [123, 122, 116]), (.up 124 [123, 122, 108]), (.up 124 [123, 122, 92]), (.up 124 [123, 122, 60]), (.up 124 [123, 128, 116]), (.up 124 [123, 128, 108]), (.up 124 [123, 128, 92]), (.up 124 [123, 128, 60]), (.up 124 [123, 116, 108])]) else (if page < 52 then [(.up 124 [123, 116, 92]), (.up 124 [123, 116, 60]), (.up 124 [123, 108, 60]), (.up 124 [123, 92, 60]), (.up 124 [122, 128, 116]), (.up 124 [122, 128, 108]), (.up 124 [122, 128, 92]), (.up 124 [122, 128, 60]), (.up 124 [122, 116, 108]), (.up 124 [122, 116, 92]), (.up 124 [122, 116, 60]), (.up 124 [122, 108, 60]), (.up 124 [128, 116, 108]), (.up 124 [128, 116, 92]), (.up 124 [128, 116, 60]), (.up 124 [128, 108, 60]), (.up 124 [128, 92, 60]), (.up 124 [116, 108, 60]), (.low 124 [122, 128, 116, 108, 92, 60]), (.low 124 [123, 128, 116, 108, 92, 60]), (.low 124 [123, 122, 116, 108, 92, 60]), (.low 124 [123, 122, 128, 108, 92, 60]), (.low 124 [123, 122, 128, 116, 92, 60]), (.low 124 [123, 122, 128, 116, 108, 60]), (.low 124 [123, 122, 128, 116, 108, 92]), (.up 125 [126, 127, 117]), (.up 125 [126, 127, 109]), (.up 125 [126, 127, 93]), (.up 125 [126, 117, 109]), (.up 125 [126, 117, 93]), (.up 125 [126, 109, 93]), (.up 125 [127, 117, 109]), (.up 125 [127, 117, 93]), (.up 125 [127, 109, 93]), (.up 125 [117, 109, 93]), (.low 125 [127, 121, 117, 109, 93, 61]), (.low 125 [126, 121, 117, 109, 93, 61]), (.low 125 [126, 127, 121, 109, 93, 61]), (.low 125 [126, 127, 121, 117, 93, 61]), (.low 125 [126, 127, 121, 117, 109, 61]), (.cycle [125, 126, 127, 128]), (.up 126 [125, 128, 122]), (.up 126 [125, 128, 118]), (.up 126 [125, 128, 110]), (.up 126 [125, 128, 94]), (.up 126 [125, 122, 118]), (.up 126 [125, 122, 110]), (.up 126 [125, 122, 94]), (.up 126 [125, 118, 110]), (.up 126 [125, 118, 94]), (.up 126 [125, 110, 94]), (.up 126 [128, 122, 118]), (.up 126 [128, 122, 110]), (.up 126 [128, 122, 94]), (.up 126 [128, 118, 110]), (.up 126 [128, 118, 94]), (.up 126 [128, 110, 94]), (.up 126 [122, 118, 110]), (.up 126 [122, 118, 94]), (.up 126 [122, 110, 94]), (.up 126 [118, 110, 94]), (.low 126 [128, 122, 118, 110, 94, 62]), (.low 126 [125, 122, 118, 110, 94, 62]), (.low 126 [125, 128, 118, 110, 94, 62])] else [(.low 126 [125, 128, 122, 110, 94, 62]), (.low 126 [125, 128, 122, 118, 94, 62]), (.low 126 [125, 128, 122, 118, 110, 62]), (.up 127 [128, 125, 123]), (.up 127 [128, 125, 119]), (.up 127 [128, 125, 111]), (.up 127 [128, 125, 95]), (.up 127 [128, 123, 119]), (.up 127 [128, 123, 111]), (.up 127 [128, 123, 95]), (.up 127 [128, 119, 111]), (.up 127 [128, 119, 95]), (.up 127 [128, 111, 95]), (.up 127 [125, 123, 119]), (.up 127 [125, 123, 111]), (.up 127 [125, 123, 95]), (.up 127 [125, 119, 111]), (.up 127 [125, 119, 95]), (.up 127 [125, 111, 95]), (.up 127 [123, 119, 111]), (.up 127 [123, 119, 95]), (.up 127 [123, 111, 95]), (.up 127 [119, 111, 95]), (.low 127 [125, 123, 119, 111, 95, 63]), (.low 127 [128, 123, 119, 111, 95, 63]), (.low 127 [128, 125, 119, 111, 95, 63]), (.low 127 [128, 125, 123, 111, 95, 63]), (.low 127 [128, 125, 123, 119, 95, 63]), (.low 127 [128, 125, 123, 119, 111, 63]), (.up 128 [127, 126, 124]), (.up 128 [127, 126, 120]), (.up 128 [127, 126, 112]), (.up 128 [127, 126, 96]), (.up 128 [127, 124, 120]), (.up 128 [127, 124, 112]), (.up 128 [127, 124, 96]), (.up 128 [127, 120, 112]), (.up 128 [127, 120, 96]), (.up 128 [127, 112, 96]), (.up 128 [126, 124, 120]), (.up 128 [126, 124, 112]), (.up 128 [126, 124, 96]), (.up 128 [126, 120, 112]), (.up 128 [126, 120, 96]), (.up 128 [126, 112, 96]), (.up 128 [124, 120, 112]), (.up 128 [124, 120, 96]), (.up 128 [124, 112, 96]), (.up 128 [120, 112, 96]), (.low 128 [126, 124, 120, 112, 96, 64]), (.low 128 [127, 124, 120, 112, 96, 64]), (.low 128 [127, 126, 120, 112, 96, 64]), (.low 128 [127, 126, 124, 112, 96, 64]), (.low 128 [127, 126, 124, 120, 96, 64]), (.low 128 [127, 126, 124, 120, 112, 64]), (.gone 1), (.gone 2), (.gone 3), (.gone 4), (.gone 5), (.gone 6), (.gone 7), (.gone 8), (.gone 9)])))))) else (if page < 79 then (if page < 66 then (if page < 59 then (if page < 56 then (if page < 54 then [(.gone 10), (.gone 12), (.gone 15), (.gone 16), (.gone 17), (.gone 18), (.gone 20), (.gone 22), (.gone 23), (.gone 27), (.gone 29), (.gone 30), (.gone 36), (.gone 37), (.gone 39), (.gone 41), (.gone 42), (.gone 43), (.gone 44), (.gone 45), (.gone 46), (.gone 47), (.gone 49), (.gone 50), (.gone 51), (.gone 52), (.gone 53), (.gone 54), (.gone 55), (.gone 56), (.gone 57), (.gone 58), (.gone 60), (.gone 61), (.gone 62), (.gone 63), (.dbl 13 0), (.dbl 13 1), (.dbl 14 0), (.dbl 14 1), (.dbl 19 0), (.dbl 19 1), (.dbl 21 0), (.dbl 21 1), (.dbl 24 0), (.dbl 24 1), (.dbl 25 0), (.dbl 25 1), (.dbl 26 0), (.dbl 26 1), (.dbl 28 0), (.dbl 28 1), (.dbl 31 0), (.dbl 31 1), (.dbl 33 0), (.dbl 33 1), (.dbl 34 0), (.dbl 34 1), (.dbl 35 0), (.dbl 35 1), (.dbl 38 0), (.dbl 38 1), (.dbl 59 0), (.dbl 59 1)] else (if page < 55 then [(.pick [13, 19, 21, 25, 28, 31, 33]), (.link 13 [14, 24, 31, 33]), (.link 19 [24, 25, 33, 35, 59]), (.link 21 [24, 31, 33]), (.link 25 [19, 26, 33]), (.link 28 [31]), (.link 31 [13, 21, 28, 33]), (.link 33 [13, 19, 21, 25, 31, 34, 38]), (.nth 13 14 19), (.nth 13 14 21), (.nth 13 14 24), (.nth 13 14 25), (.nth 13 14 26), (.nth 13 14 28), (.nth 13 14 31), (.nth 13 14 33), (.nth 13 14 34), (.nth 13 14 35), (.nth 13 14 38), (.nth 13 14 59), (.nth 13 19 21), (.nth 13 19 24), (.nth 13 19 25), (.nth 13 19 26), (.nth 13 19 31), (.nth 13 19 33), (.nth 13 19 34), (.nth 13 19 35), (.nth 13 19 59), (.nth 13 21 24), (.nth 13 21 31), (.nth 13 21 33), (.nth 13 24 31), (.nth 13 24 33), (.nth 13 24 34), (.nth 13 24 35), (.nth 13 24 38), (.nth 13 24 59), (.nth 13 25 26), (.nth 13 25 31), (.nth 13 25 33), (.nth 13 26 31), (.nth 13 26 33), (.nth 13 26 59), (.nth 13 28 31), (.nth 13 28 33), (.nth 13 31 33), (.nth 13 31 34), (.nth 13 31 35), (.nth 13 31 38), (.nth 13 31 59), (.nth 13 33 34), (.nth 13 33 38), (.nth 13 33 59), (.nth 13 35 59), (.nth 14 19 24), (.nth 14 19 25), (.nth 14 19 26), (.nth 14 19 28), (.nth 14 19 33), (.nth 14 19 35), (.nth 14 19 38), (.nth 14 19 59), (.nth 14 21 24)] else [(.nth 14 21 28), (.nth 14 21 31), (.nth 14 21 33), (.nth 14 24 31), (.nth 14 25 26), (.nth 14 25 31), (.nth 14 25 33), (.nth 14 26 28), (.nth 14 26 31), (.nth 14 26 35), (.nth 14 26 59), (.nth 14 28 31), (.nth 14 31 33), (.nth 14 33 34), (.nth 14 33 38), (.nth 19 21 24), (.nth 19 21 25), (.nth 19 21 31), (.nth 19 21 33), (.nth 19 21 35), (.nth 19 21 59), (.nth 19 24 25), (.nth 19 24 31), (.nth 19 24 33), (.nth 19 24 34), (.nth 19 24 35), (.nth 19 24 38), (.nth 19 24 59), (.nth 19 25 26), (.nth 19 25 28), (.nth 19 25 31), (.nth 19 25 33), (.nth 19 25 34), (.nth 19 25 35), (.nth 19 25 38), (.nth 19 25 59), (.nth 19 26 28), (.nth 19 26 31), (.nth 19 26 33), (.nth 19 26 35), (.nth 19 26 59), (.nth 19 28 31), (.nth 19 28 33), (.nth 19 28 35), (.nth 19 28 59), (.nth 19 31 33), (.nth 19 31 35), (.nth 19 31 59), (.nth 19 33 34), (.nth 19 33 38), (.nth 19 33 59), (.nth 19 34 35), (.nth 19 34 59), (.nth 19 35 38), (.nth 19 35 59), (.nth 19 38 59), (.nth 21 24 25), (.nth 21 24 31), (.nth 21 24 33), (.nth 21 24 34), (.nth 21 24 35), (.nth 21 24 38), (.nth 21 24 59), (.nth 21 25 26)])) else (if page < 57 then [(.nth 21 25 28), (.nth 21 25 31), (.nth 21 25 33), (.nth 21 26 31), (.nth 21 26 33), (.nth 21 28 31), (.nth 21 28 33), (.nth 21 31 33), (.nth 21 31 34), (.nth 21 31 35), (.nth 21 31 38), (.nth 21 31 59), (.nth 21 33 34), (.nth 21 33 38), (.nth 21 33 59), (.nth 24 31 33), (.nth 24 33 34), (.nth 24 33 38), (.nth 24 35 38), (.nth 25 26 28), (.nth 25 26 31), (.nth 25 26 33), (.nth 25 26 34), (.nth 25 26 35), (.nth 25 26 38), (.nth 25 26 59), (.nth 25 28 31), (.nth 25 28 33), (.nth 25 31 33), (.nth 25 31 35), (.nth 25 31 38), (.nth 25 31 59), (.nth 25 33 34), (.nth 25 33 38), (.nth 25 33 59), (.nth 26 28 31), (.nth 26 31 33), (.nth 26 33 34), (.nth 26 33 38), (.nth 28 31 33), (.nth 28 31 34), (.nth 28 31 35), (.nth 28 31 38), (.nth 28 31 59), (.nth 28 33 34), (.nth 28 33 38), (.nth 31 33 34), (.nth 31 33 38), (.nth 31 33 59), (.nth 33 34 59), (.nth 33 38 59), (.loss3 7 0 8 0 13 0), (.loss3 7 0 8 1 13 0), (.loss3 7 0 8 0 14 0), (.loss3 7 0 8 1 14 0), (.loss3 7 0 8 0 16 1), (.loss3 7 0 8 1 16 0), (.loss3 7 0 8 0 19 0), (.loss3 7 0 8 1 19 0), (.loss3 7 0 8 0 21 0), (.loss3 7 0 8 1 21 0), (.loss3 7 0 8 0 22 0), (.loss3 7 0 8 1 22 0), (.loss3 7 0 8 0 25 0)] else (if page < 58 then [(.loss3 7 0 8 1 25 0), (.loss3 7 0 8 0 26 0), (.loss3 7 0 8 1 26 0), (.loss3 7 0 8 0 28 0), (.loss3 7 0 8 1 28 0), (.loss3 7 0 8 0 31 0), (.loss3 7 0 8 1 31 0), (.loss3 7 0 8 0 35 0), (.loss3 7 0 8 1 35 0), (.loss3 7 0 8 0 37 0), (.loss3 7 0 8 1 37 0), (.loss3 7 0 8 0 38 0), (.loss3 7 0 8 1 38 0), (.loss3 7 0 8 0 47 0), (.loss3 7 0 8 1 47 0), (.loss3 7 0 8 0 55 0), (.loss3 7 0 8 1 55 0), (.loss3 7 0 8 0 56 1), (.loss3 7 0 8 1 56 0), (.loss3 7 0 8 0 59 0), (.loss3 7 0 8 1 59 0), (.loss3 7 0 8 0 61 0), (.loss3 7 0 8 1 61 0), (.loss3 7 0 8 0 62 0), (.loss3 7 0 8 1 62 0), (.loss3 7 0 13 0 14 0), (.loss3 7 0 13 0 16 0), (.loss3 7 0 13 0 16 1), (.loss3 7 0 13 0 19 0), (.loss3 7 0 13 0 21 0), (.loss3 7 0 13 0 22 0), (.loss3 7 0 13 0 25 0), (.loss3 7 0 13 0 26 0), (.loss3 7 0 13 0 28 0), (.loss3 7 0 13 0 31 0), (.loss3 7 0 13 0 35 0), (.loss3 7 0 13 0 37 0), (.loss3 7 0 13 0 38 0), (.loss3 7 0 13 0 47 0), (.loss3 7 0 13 0 55 0), (.loss3 7 0 13 0 56 0), (.loss3 7 0 13 0 56 1), (.loss3 7 0 13 0 59 0), (.loss3 7 0 13 0 61 0), (.loss3 7 0 13 0 62 0), (.loss3 7 0 14 0 16 0), (.loss3 7 0 14 0 16 1), (.loss3 7 0 14 0 19 0), (.loss3 7 0 14 0 21 0), (.loss3 7 0 14 0 22 0), (.loss3 7 0 14 0 25 0), (.loss3 7 0 14 0 26 0), (.loss3 7 0 14 0 28 0), (.loss3 7 0 14 0 31 0), (.loss3 7 0 14 0 35 0), (.loss3 7 0 14 0 37 0), (.loss3 7 0 14 0 38 0), (.loss3 7 0 14 0 47 0), (.loss3 7 0 14 0 55 0), (.loss3 7 0 14 0 56 0), (.loss3 7 0 14 0 56 1), (.loss3 7 0 14 0 59 0), (.loss3 7 0 14 0 61 0), (.loss3 7 0 14 0 62 0)] else [(.loss3 7 0 16 0 19 0), (.loss3 7 0 16 1 19 0), (.loss3 7 0 16 0 21 0), (.loss3 7 0 16 1 21 0), (.loss3 7 0 16 0 22 0), (.loss3 7 0 16 1 22 0), (.loss3 7 0 16 0 25 0), (.loss3 7 0 16 1 25 0), (.loss3 7 0 16 0 26 0), (.loss3 7 0 16 1 26 0), (.loss3 7 0 16 0 28 0), (.loss3 7 0 16 1 28 0), (.loss3 7 0 16 0 31 0), (.loss3 7 0 16 1 31 0), (.loss3 7 0 16 0 35 0), (.loss3 7 0 16 1 35 0), (.loss3 7 0 16 0 37 0), (.loss3 7 0 16 1 37 0), (.loss3 7 0 16 0 38 0), (.loss3 7 0 16 1 38 0), (.loss3 7 0 16 0 47 0), (.loss3 7 0 16 1 47 0), (.loss3 7 0 16 0 55 0), (.loss3 7 0 16 1 55 0), (.loss3 7 0 16 0 56 1), (.loss3 7 0 16 1 56 0), (.loss3 7 0 16 0 59 0), (.loss3 7 0 16 1 59 0), (.loss3 7 0 16 0 61 0), (.loss3 7 0 16 1 61 0), (.loss3 7 0 16 0 62 0), (.loss3 7 0 16 1 62 0), (.loss3 7 0 19 0 21 0), (.loss3 7 0 19 0 22 0), (.loss3 7 0 19 0 25 0), (.loss3 7 0 19 0 26 0), (.loss3 7 0 19 0 28 0), (.loss3 7 0 19 0 31 0), (.loss3 7 0 19 0 35 0), (.loss3 7 0 19 0 37 0), (.loss3 7 0 19 0 38 0), (.loss3 7 0 19 0 47 0), (.loss3 7 0 19 0 55 0), (.loss3 7 0 19 0 56 0), (.loss3 7 0 19 0 56 1), (.loss3 7 0 19 0 59 0), (.loss3 7 0 19 0 61 0), (.loss3 7 0 19 0 62 0), (.loss3 7 0 21 0 22 0), (.loss3 7 0 21 0 25 0), (.loss3 7 0 21 0 26 0), (.loss3 7 0 21 0 28 0), (.loss3 7 0 21 0 31 0), (.loss3 7 0 21 0 35 0), (.loss3 7 0 21 0 37 0), (.loss3 7 0 21 0 38 0), (.loss3 7 0 21 0 47 0), (.loss3 7 0 21 0 55 0), (.loss3 7 0 21 0 56 0), (.loss3 7 0 21 0 56 1), (.loss3 7 0 21 0 59 0), (.loss3 7 0 21 0 61 0), (.loss3 7 0 21 0 62 0), (.loss3 7 0 22 0 25 0)]))) else (if page < 62 then (if page < 60 then [(.loss3 7 0 22 0 26 0), (.loss3 7 0 22 0 28 0), (.loss3 7 0 22 0 31 0), (.loss3 7 0 22 0 35 0), (.loss3 7 0 22 0 37 0), (.loss3 7 0 22 0 38 0), (.loss3 7 0 22 0 47 0), (.loss3 7 0 22 0 55 0), (.loss3 7 0 22 0 56 0), (.loss3 7 0 22 0 56 1), (.loss3 7 0 22 0 59 0), (.loss3 7 0 22 0 61 0), (.loss3 7 0 22 0 62 0), (.loss3 7 0 25 0 26 0), (.loss3 7 0 25 0 28 0), (.loss3 7 0 25 0 31 0), (.loss3 7 0 25 0 35 0), (.loss3 7 0 25 0 37 0), (.loss3 7 0 25 0 38 0), (.loss3 7 0 25 0 47 0), (.loss3 7 0 25 0 55 0), (.loss3 7 0 25 0 56 0), (.loss3 7 0 25 0 56 1), (.loss3 7 0 25 0 59 0), (.loss3 7 0 25 0 61 0), (.loss3 7 0 25 0 62 0), (.loss3 7 0 26 0 28 0), (.loss3 7 0 26 0 31 0), (.loss3 7 0 26 0 35 0), (.loss3 7 0 26 0 37 0), (.loss3 7 0 26 0 38 0), (.loss3 7 0 26 0 47 0), (.loss3 7 0 26 0 55 0), (.loss3 7 0 26 0 56 0), (.loss3 7 0 26 0 56 1), (.loss3 7 0 26 0 59 0), (.loss3 7 0 26 0 61 0), (.loss3 7 0 26 0 62 0), (.loss3 7 0 28 0 31 0), (.loss3 7 0 28 0 35 0), (.loss3 7 0 28 0 37 0), (.loss3 7 0 28 0 38 0), (.loss3 7 0 28 0 47 0), (.loss3 7 0 28 0 55 0), (.loss3 7 0 28 0 56 0), (.loss3 7 0 28 0 56 1), (.loss3 7 0 28 0 59 0), (.loss3 7 0 28 0 61 0), (.loss3 7 0 28 0 62 0), (.loss3 7 0 31 0 35 0), (.loss3 7 0 31 0 37 0), (.loss3 7 0 31 0 38 0), (.loss3 7 0 31 0 47 0), (.loss3 7 0 31 0 55 0), (.loss3 7 0 31 0 56 0), (.loss3 7 0 31 0 56 1), (.loss3 7 0 31 0 59 0), (.loss3 7 0 31 0 61 0), (.loss3 7 0 31 0 62 0), (.loss3 7 0 35 0 37 0), (.loss3 7 0 35 0 38 0), (.loss3 7 0 35 0 47 0), (.loss3 7 0 35 0 55 0), (.loss3 7 0 35 0 56 0)] else (if page < 61 then [(.loss3 7 0 35 0 56 1), (.loss3 7 0 35 0 59 0), (.loss3 7 0 35 0 61 0), (.loss3 7 0 35 0 62 0), (.loss3 7 0 37 0 38 0), (.loss3 7 0 37 0 47 0), (.loss3 7 0 37 0 55 0), (.loss3 7 0 37 0 56 0), (.loss3 7 0 37 0 56 1), (.loss3 7 0 37 0 59 0), (.loss3 7 0 37 0 61 0), (.loss3 7 0 37 0 62 0), (.loss3 7 0 38 0 47 0), (.loss3 7 0 38 0 55 0), (.loss3 7 0 38 0 56 0), (.loss3 7 0 38 0 56 1), (.loss3 7 0 38 0 59 0), (.loss3 7 0 38 0 61 0), (.loss3 7 0 38 0 62 0), (.loss3 7 0 47 0 55 0), (.loss3 7 0 47 0 56 0), (.loss3 7 0 47 0 56 1), (.loss3 7 0 47 0 59 0), (.loss3 7 0 47 0 61 0), (.loss3 7 0 47 0 62 0), (.loss3 7 0 55 0 56 0), (.loss3 7 0 55 0 56 1), (.loss3 7 0 55 0 59 0), (.loss3 7 0 55 0 61 0), (.loss3 7 0 55 0 62 0), (.loss3 7 0 56 0 59 0), (.loss3 7 0 56 1 59 0), (.loss3 7 0 56 0 61 0), (.loss3 7 0 56 1 61 0), (.loss3 7 0 56 0 62 0), (.loss3 7 0 56 1 62 0), (.loss3 7 0 59 0 61 0), (.loss3 7 0 59 0 62 0), (.loss3 7 0 61 0 62 0), (.loss3 8 0 13 0 14 0), (.loss3 8 1 13 0 14 0), (.loss3 8 0 13 0 16 1), (.loss3 8 1 13 0 16 0), (.loss3 8 0 13 0 19 0), (.loss3 8 1 13 0 19 0), (.loss3 8 0 13 0 21 0), (.loss3 8 1 13 0 21 0), (.loss3 8 0 13 0 22 0), (.loss3 8 1 13 0 22 0), (.loss3 8 0 13 0 25 0), (.loss3 8 1 13 0 25 0), (.loss3 8 0 13 0 26 0), (.loss3 8 1 13 0 26 0), (.loss3 8 0 13 0 28 0), (.loss3 8 1 13 0 28 0), (.loss3 8 0 13 0 31 0), (.loss3 8 1 13 0 31 0), (.loss3 8 0 13 0 35 0), (.loss3 8 1 13 0 35 0), (.loss3 8 0 13 0 37 0), (.loss3 8 1 13 0 37 0), (.loss3 8 0 13 0 38 0), (.loss3 8 1 13 0 38 0), (.loss3 8 0 13 0 47 0)] else [(.loss3 8 1 13 0 47 0), (.loss3 8 0 13 0 55 0), (.loss3 8 1 13 0 55 0), (.loss3 8 0 13 0 56 1), (.loss3 8 1 13 0 56 0), (.loss3 8 0 13 0 59 0), (.loss3 8 1 13 0 59 0), (.loss3 8 0 13 0 61 0), (.loss3 8 1 13 0 61 0), (.loss3 8 0 13 0 62 0), (.loss3 8 1 13 0 62 0), (.loss3 8 0 14 0 16 1), (.loss3 8 1 14 0 16 0), (.loss3 8 1 14 0 19 0), (.loss3 8 0 14 0 21 0), (.loss3 8 1 14 0 21 0), (.loss3 8 0 14 0 22 0), (.loss3 8 1 14 0 22 0), (.loss3 8 0 14 0 25 0), (.loss3 8 1 14 0 25 0), (.loss3 8 0 14 0 26 0), (.loss3 8 1 14 0 26 0), (.loss3 8 0 14 0 28 0), (.loss3 8 1 14 0 28 0), (.loss3 8 0 14 0 31 0), (.loss3 8 1 14 0 31 0), (.loss3 8 0 14 0 35 0), (.loss3 8 1 14 0 35 0), (.loss3 8 0 14 0 37 0), (.loss3 8 1 14 0 37 0), (.loss3 8 0 14 0 38 0), (.loss3 8 1 14 0 38 0), (.loss3 8 0 14 0 47 0), (.loss3 8 1 14 0 47 0), (.loss3 8 0 14 0 55 0), (.loss3 8 1 14 0 55 0), (.loss3 8 0 14 0 56 1), (.loss3 8 1 14 0 56 0), (.loss3 8 0 14 0 59 0), (.loss3 8 1 14 0 59 0), (.loss3 8 1 14 0 61 0), (.loss3 8 0 14 0 62 0), (.loss3 8 1 14 0 62 0), (.loss3 8 0 16 1 19 0), (.loss3 8 1 16 0 19 0), (.loss3 8 0 16 1 21 0), (.loss3 8 1 16 0 21 0), (.loss3 8 0 16 1 22 0), (.loss3 8 1 16 0 22 0), (.loss3 8 0 16 1 25 0), (.loss3 8 1 16 0 25 0), (.loss3 8 0 16 1 26 0), (.loss3 8 1 16 0 26 0), (.loss3 8 0 16 1 28 0), (.loss3 8 1 16 0 28 0), (.loss3 8 0 16 1 31 0), (.loss3 8 1 16 0 31 0), (.loss3 8 0 16 1 35 0), (.loss3 8 1 16 0 35 0), (.loss3 8 0 16 1 37 0), (.loss3 8 1 16 0 37 0), (.loss3 8 0 16 1 38 0), (.loss3 8 1 16 0 38 0), (.loss3 8 0 16 1 47 0)])) else (if page < 64 then (if page < 63 then [(.loss3 8 1 16 0 47 0), (.loss3 8 0 16 1 55 0), (.loss3 8 1 16 0 55 0), (.loss3 8 0 16 1 59 0), (.loss3 8 1 16 0 59 0), (.loss3 8 0 16 1 61 0), (.loss3 8 1 16 0 61 0), (.loss3 8 0 16 1 62 0), (.loss3 8 1 16 0 62 0), (.loss3 8 0 19 0 21 0), (.loss3 8 1 19 0 21 0), (.loss3 8 0 19 0 22 0), (.loss3 8 1 19 0 22 0), (.loss3 8 0 19 0 25 0), (.loss3 8 1 19 0 25 0), (.loss3 8 0 19 0 26 0), (.loss3 8 1 19 0 26 0), (.loss3 8 0 19 0 28 0), (.loss3 8 1 19 0 28 0), (.loss3 8 0 19 0 31 0), (.loss3 8 1 19 0 31 0), (.loss3 8 0 19 0 35 0), (.loss3 8 1 19 0 35 0), (.loss3 8 0 19 0 37 0), (.loss3 8 1 19 0 37 0), (.loss3 8 0 19 0 38 0), (.loss3 8 1 19 0 38 0), (.loss3 8 0 19 0 47 0), (.loss3 8 1 19 0 47 0), (.loss3 8 0 19 0 55 0), (.loss3 8 1 19 0 55 0), (.loss3 8 0 19 0 56 1), (.loss3 8 1 19 0 56 0), (.loss3 8 0 19 0 59 0), (.loss3 8 1 19 0 59 0), (.loss3 8 0 19 0 61 0), (.loss3 8 1 19 0 61 0), (.loss3 8 0 19 0 62 0), (.loss3 8 1 19 0 62 0), (.loss3 8 0 21 0 22 0), (.loss3 8 1 21 0 22 0), (.loss3 8 0 21 0 25 0), (.loss3 8 1 21 0 25 0), (.loss3 8 0 21 0 26 0), (.loss3 8 1 21 0 26 0), (.loss3 8 0 21 0 28 0), (.loss3 8 1 21 0 28 0), (.loss3 8 0 21 0 31 0), (.loss3 8 1 21 0 31 0), (.loss3 8 0 21 0 35 0), (.loss3 8 1 21 0 35 0), (.loss3 8 0 21 0 37 0), (.loss3 8 1 21 0 37 0), (.loss3 8 0 21 0 38 0), (.loss3 8 1 21 0 38 0), (.loss3 8 0 21 0 47 0), (.loss3 8 1 21 0 47 0), (.loss3 8 0 21 0 55 0), (.loss3 8 1 21 0 55 0), (.loss3 8 0 21 0 56 1), (.loss3 8 1 21 0 56 0), (.loss3 8 0 21 0 59 0), (.loss3 8 1 21 0 59 0), (.loss3 8 0 21 0 61 0)] else [(.loss3 8 1 21 0 61 0), (.loss3 8 0 21 0 62 0), (.loss3 8 1 21 0 62 0), (.loss3 8 0 22 0 25 0), (.loss3 8 1 22 0 25 0), (.loss3 8 0 22 0 26 0), (.loss3 8 1 22 0 26 0), (.loss3 8 0 22 0 28 0), (.loss3 8 1 22 0 28 0), (.loss3 8 0 22 0 31 0), (.loss3 8 1 22 0 31 0), (.loss3 8 0 22 0 35 0), (.loss3 8 1 22 0 35 0), (.loss3 8 0 22 0 37 0), (.loss3 8 1 22 0 37 0), (.loss3 8 0 22 0 38 0), (.loss3 8 1 22 0 38 0), (.loss3 8 0 22 0 47 0), (.loss3 8 1 22 0 47 0), (.loss3 8 0 22 0 55 0), (.loss3 8 1 22 0 55 0), (.loss3 8 0 22 0 56 1), (.loss3 8 1 22 0 56 0), (.loss3 8 0 22 0 59 0), (.loss3 8 1 22 0 59 0), (.loss3 8 0 22 0 61 0), (.loss3 8 1 22 0 61 0), (.loss3 8 0 22 0 62 0), (.loss3 8 1 22 0 62 0), (.loss3 8 0 25 0 26 0), (.loss3 8 1 25 0 26 0), (.loss3 8 0 25 0 28 0), (.loss3 8 1 25 0 28 0), (.loss3 8 0 25 0 31 0), (.loss3 8 1 25 0 31 0), (.loss3 8 0 25 0 35 0), (.loss3 8 1 25 0 35 0), (.loss3 8 0 25 0 37 0), (.loss3 8 1 25 0 37 0), (.loss3 8 0 25 0 38 0), (.loss3 8 1 25 0 38 0), (.loss3 8 0 25 0 47 0), (.loss3 8 1 25 0 47 0), (.loss3 8 0 25 0 55 0), (.loss3 8 1 25 0 55 0), (.loss3 8 0 25 0 56 1), (.loss3 8 1 25 0 56 0), (.loss3 8 0 25 0 59 0), (.loss3 8 1 25 0 59 0), (.loss3 8 0 25 0 61 0), (.loss3 8 1 25 0 61 0), (.loss3 8 0 25 0 62 0), (.loss3 8 1 25 0 62 0), (.loss3 8 0 26 0 28 0), (.loss3 8 1 26 0 28 0), (.loss3 8 0 26 0 31 0), (.loss3 8 1 26 0 31 0), (.loss3 8 0 26 0 35 0), (.loss3 8 1 26 0 35 0), (.loss3 8 0 26 0 37 0), (.loss3 8 1 26 0 37 0), (.loss3 8 0 26 0 38 0), (.loss3 8 1 26 0 38 0), (.loss3 8 0 26 0 47 0)]) else (if page < 65 then [(.loss3 8 1 26 0 47 0), (.loss3 8 0 26 0 55 0), (.loss3 8 1 26 0 55 0), (.loss3 8 0 26 0 56 1), (.loss3 8 1 26 0 56 0), (.loss3 8 0 26 0 59 0), (.loss3 8 1 26 0 59 0), (.loss3 8 0 26 0 61 0), (.loss3 8 1 26 0 61 0), (.loss3 8 0 26 0 62 0), (.loss3 8 1 26 0 62 0), (.loss3 8 0 28 0 31 0), (.loss3 8 1 28 0 31 0), (.loss3 8 0 28 0 35 0), (.loss3 8 1 28 0 35 0), (.loss3 8 0 28 0 37 0), (.loss3 8 1 28 0 37 0), (.loss3 8 0 28 0 38 0), (.loss3 8 1 28 0 38 0), (.loss3 8 0 28 0 47 0), (.loss3 8 1 28 0 47 0), (.loss3 8 0 28 0 55 0), (.loss3 8 1 28 0 55 0), (.loss3 8 0 28 0 56 1), (.loss3 8 1 28 0 56 0), (.loss3 8 0 28 0 59 0), (.loss3 8 1 28 0 59 0), (.loss3 8 0 28 0 61 0), (.loss3 8 1 28 0 61 0), (.loss3 8 0 28 0 62 0), (.loss3 8 1 28 0 62 0), (.loss3 8 0 31 0 35 0), (.loss3 8 1 31 0 35 0), (.loss3 8 0 31 0 37 0), (.loss3 8 1 31 0 37 0), (.loss3 8 0 31 0 38 0), (.loss3 8 1 31 0 38 0), (.loss3 8 0 31 0 47 0), (.loss3 8 1 31 0 47 0), (.loss3 8 0 31 0 55 0), (.loss3 8 1 31 0 55 0), (.loss3 8 0 31 0 56 1), (.loss3 8 1 31 0 56 0), (.loss3 8 0 31 0 59 0), (.loss3 8 1 31 0 59 0), (.loss3 8 0 31 0 61 0), (.loss3 8 1 31 0 61 0), (.loss3 8 0 31 0 62 0), (.loss3 8 1 31 0 62 0), (.loss3 8 0 35 0 37 0), (.loss3 8 1 35 0 37 0), (.loss3 8 0 35 0 38 0), (.loss3 8 1 35 0 38 0), (.loss3 8 0 35 0 47 0), (.loss3 8 1 35 0 47 0), (.loss3 8 0 35 0 55 0), (.loss3 8 1 35 0 55 0), (.loss3 8 0 35 0 56 1), (.loss3 8 1 35 0 56 0), (.loss3 8 0 35 0 59 0), (.loss3 8 1 35 0 59 0), (.loss3 8 0 35 0 61 0), (.loss3 8 1 35 0 61 0), (.loss3 8 0 35 0 62 0)] else [(.loss3 8 1 35 0 62 0), (.loss3 8 0 37 0 38 0), (.loss3 8 1 37 0 38 0), (.loss3 8 0 37 0 47 0), (.loss3 8 1 37 0 47 0), (.loss3 8 0 37 0 55 0), (.loss3 8 1 37 0 55 0), (.loss3 8 0 37 0 56 1), (.loss3 8 1 37 0 56 0), (.loss3 8 0 37 0 59 0), (.loss3 8 1 37 0 59 0), (.loss3 8 0 37 0 61 0), (.loss3 8 1 37 0 61 0), (.loss3 8 0 37 0 62 0), (.loss3 8 1 37 0 62 0), (.loss3 8 0 38 0 47 0), (.loss3 8 1 38 0 47 0), (.loss3 8 0 38 0 55 0), (.loss3 8 1 38 0 55 0), (.loss3 8 0 38 0 56 1), (.loss3 8 1 38 0 56 0), (.loss3 8 0 38 0 59 0), (.loss3 8 1 38 0 59 0), (.loss3 8 0 38 0 61 0), (.loss3 8 1 38 0 61 0), (.loss3 8 0 38 0 62 0), (.loss3 8 1 38 0 62 0), (.loss3 8 0 47 0 55 0), (.loss3 8 1 47 0 55 0), (.loss3 8 0 47 0 56 1), (.loss3 8 1 47 0 56 0), (.loss3 8 0 47 0 59 0), (.loss3 8 1 47 0 59 0), (.loss3 8 0 47 0 61 0), (.loss3 8 1 47 0 61 0), (.loss3 8 0 47 0 62 0), (.loss3 8 1 47 0 62 0), (.loss3 8 0 55 0 56 1), (.loss3 8 1 55 0 56 0), (.loss3 8 0 55 0 59 0), (.loss3 8 1 55 0 59 0), (.loss3 8 0 55 0 61 0), (.loss3 8 1 55 0 61 0), (.loss3 8 0 55 0 62 0), (.loss3 8 1 55 0 62 0), (.loss3 8 0 56 1 59 0), (.loss3 8 1 56 0 59 0), (.loss3 8 0 56 1 61 0), (.loss3 8 1 56 0 61 0), (.loss3 8 0 56 1 62 0), (.loss3 8 1 56 0 62 0), (.loss3 8 0 59 0 61 0), (.loss3 8 1 59 0 61 0), (.loss3 8 0 59 0 62 0), (.loss3 8 1 59 0 62 0), (.loss3 8 0 61 0 62 0), (.loss3 8 1 61 0 62 0), (.loss3 13 0 14 0 16 0), (.loss3 13 0 14 0 16 1), (.loss3 13 0 14 0 19 0), (.loss3 13 0 14 0 21 0), (.loss3 13 0 14 0 22 0), (.loss3 13 0 14 0 25 0), (.loss3 13 0 14 0 26 0)])))) else (if page < 72 then (if page < 69 then (if page < 67 then [(.loss3 13 0 14 0 28 0), (.loss3 13 0 14 0 31 0), (.loss3 13 0 14 0 35 0), (.loss3 13 0 14 0 37 0), (.loss3 13 0 14 0 38 0), (.loss3 13 0 14 0 47 0), (.loss3 13 0 14 0 55 0), (.loss3 13 0 14 0 56 0), (.loss3 13 0 14 0 56 1), (.loss3 13 0 14 0 59 0), (.loss3 13 0 14 0 61 0), (.loss3 13 0 14 0 62 0), (.loss3 13 0 16 0 19 0), (.loss3 13 0 16 1 19 0), (.loss3 13 0 16 0 21 0), (.loss3 13 0 16 1 21 0), (.loss3 13 0 16 0 22 0), (.loss3 13 0 16 1 22 0), (.loss3 13 0 16 0 25 0), (.loss3 13 0 16 1 25 0), (.loss3 13 0 16 0 26 0), (.loss3 13 0 16 1 26 0), (.loss3 13 0 16 0 28 0), (.loss3 13 0 16 1 28 0), (.loss3 13 0 16 0 31 0), (.loss3 13 0 16 1 31 0), (.loss3 13 0 16 0 35 0), (.loss3 13 0 16 1 35 0), (.loss3 13 0 16 0 37 0), (.loss3 13 0 16 1 37 0), (.loss3 13 0 16 0 38 0), (.loss3 13 0 16 1 38 0), (.loss3 13 0 16 0 47 0), (.loss3 13 0 16 1 47 0), (.loss3 13 0 16 0 55 0), (.loss3 13 0 16 1 55 0), (.loss3 13 0 16 0 56 1), (.loss3 13 0 16 1 56 0), (.loss3 13 0 16 0 59 0), (.loss3 13 0 16 1 59 0), (.loss3 13 0 16 0 61 0), (.loss3 13 0 16 1 61 0), (.loss3 13 0 16 0 62 0), (.loss3 13 0 16 1 62 0), (.loss3 13 0 19 0 21 0), (.loss3 13 0 19 0 22 0), (.loss3 13 0 19 0 25 0), (.loss3 13 0 19 0 26 0), (.loss3 13 0 19 0 28 0), (.loss3 13 0 19 0 31 0), (.loss3 13 0 19 0 35 0), (.loss3 13 0 19 0 37 0), (.loss3 13 0 19 0 38 0), (.loss3 13 0 19 0 47 0), (.loss3 13 0 19 0 55 0), (.loss3 13 0 19 0 56 0), (.loss3 13 0 19 0 56 1), (.loss3 13 0 19 0 59 0), (.loss3 13 0 19 0 61 0), (.loss3 13 0 19 0 62 0), (.loss3 13 0 21 0 22 0), (.loss3 13 0 21 0 25 0), (.loss3 13 0 21 0 26 0), (.loss3 13 0 21 0 28 0)] else (if page < 68 then [(.loss3 13 0 21 0 31 0), (.loss3 13 0 21 0 35 0), (.loss3 13 0 21 0 37 0), (.loss3 13 0 21 0 38 0), (.loss3 13 0 21 0 47 0), (.loss3 13 0 21 0 55 0), (.loss3 13 0 21 0 56 0), (.loss3 13 0 21 0 56 1), (.loss3 13 0 21 0 59 0), (.loss3 13 0 21 0 61 0), (.loss3 13 0 21 0 62 0), (.loss3 13 0 22 0 25 0), (.loss3 13 0 22 0 26 0), (.loss3 13 0 22 0 28 0), (.loss3 13 0 22 0 31 0), (.loss3 13 0 22 0 35 0), (.loss3 13 0 22 0 37 0), (.loss3 13 0 22 0 38 0), (.loss3 13 0 22 0 47 0), (.loss3 13 0 22 0 55 0), (.loss3 13 0 22 0 56 0), (.loss3 13 0 22 0 56 1), (.loss3 13 0 22 0 59 0), (.loss3 13 0 22 0 61 0), (.loss3 13 0 22 0 62 0), (.loss3 13 0 25 0 26 0), (.loss3 13 0 25 0 28 0), (.loss3 13 0 25 0 31 0), (.loss3 13 0 25 0 35 0), (.loss3 13 0 25 0 37 0), (.loss3 13 0 25 0 38 0), (.loss3 13 0 25 0 47 0), (.loss3 13 0 25 0 55 0), (.loss3 13 0 25 0 56 0), (.loss3 13 0 25 0 56 1), (.loss3 13 0 25 0 59 0), (.loss3 13 0 25 0 61 0), (.loss3 13 0 25 0 62 0), (.loss3 13 0 26 0 28 0), (.loss3 13 0 26 0 31 0), (.loss3 13 0 26 0 35 0), (.loss3 13 0 26 0 37 0), (.loss3 13 0 26 0 38 0), (.loss3 13 0 26 0 47 0), (.loss3 13 0 26 0 55 0), (.loss3 13 0 26 0 56 0), (.loss3 13 0 26 0 56 1), (.loss3 13 0 26 0 59 0), (.loss3 13 0 26 0 61 0), (.loss3 13 0 26 0 62 0), (.loss3 13 0 28 0 31 0), (.loss3 13 0 28 0 35 0), (.loss3 13 0 28 0 37 0), (.loss3 13 0 28 0 38 0), (.loss3 13 0 28 0 47 0), (.loss3 13 0 28 0 55 0), (.loss3 13 0 28 0 56 0), (.loss3 13 0 28 0 56 1), (.loss3 13 0 28 0 59 0), (.loss3 13 0 28 0 61 0), (.loss3 13 0 28 0 62 0), (.loss3 13 0 31 0 35 0), (.loss3 13 0 31 0 37 0), (.loss3 13 0 31 0 38 0)] else [(.loss3 13 0 31 0 47 0), (.loss3 13 0 31 0 55 0), (.loss3 13 0 31 0 56 0), (.loss3 13 0 31 0 56 1), (.loss3 13 0 31 0 59 0), (.loss3 13 0 31 0 61 0), (.loss3 13 0 31 0 62 0), (.loss3 13 0 35 0 37 0), (.loss3 13 0 35 0 38 0), (.loss3 13 0 35 0 47 0), (.loss3 13 0 35 0 55 0), (.loss3 13 0 35 0 56 0), (.loss3 13 0 35 0 56 1), (.loss3 13 0 35 0 59 0), (.loss3 13 0 35 0 61 0), (.loss3 13 0 35 0 62 0), (.loss3 13 0 37 0 38 0), (.loss3 13 0 37 0 47 0), (.loss3 13 0 37 0 55 0), (.loss3 13 0 37 0 56 0), (.loss3 13 0 37 0 56 1), (.loss3 13 0 37 0 59 0), (.loss3 13 0 37 0 61 0), (.loss3 13 0 37 0 62 0), (.loss3 13 0 38 0 47 0), (.loss3 13 0 38 0 55 0), (.loss3 13 0 38 0 56 0), (.loss3 13 0 38 0 56 1), (.loss3 13 0 38 0 59 0), (.loss3 13 0 38 0 61 0), (.loss3 13 0 38 0 62 0), (.loss3 13 0 47 0 55 0), (.loss3 13 0 47 0 56 0), (.loss3 13 0 47 0 56 1), (.loss3 13 0 47 0 59 0), (.loss3 13 0 47 0 61 0), (.loss3 13 0 47 0 62 0), (.loss3 13 0 55 0 56 0), (.loss3 13 0 55 0 56 1), (.loss3 13 0 55 0 59 0), (.loss3 13 0 55 0 61 0), (.loss3 13 0 55 0 62 0), (.loss3 13 0 56 0 59 0), (.loss3 13 0 56 1 59 0), (.loss3 13 0 56 0 61 0), (.loss3 13 0 56 1 61 0), (.loss3 13 0 56 0 62 0), (.loss3 13 0 56 1 62 0), (.loss3 13 0 59 0 61 0), (.loss3 13 0 59 0 62 0), (.loss3 13 0 61 0 62 0), (.loss3 14 0 16 0 19 0), (.loss3 14 0 16 1 19 0), (.loss3 14 0 16 0 21 0), (.loss3 14 0 16 1 21 0), (.loss3 14 0 16 0 22 0), (.loss3 14 0 16 1 22 0), (.loss3 14 0 16 0 25 0), (.loss3 14 0 16 1 25 0), (.loss3 14 0 16 0 26 0), (.loss3 14 0 16 1 26 0), (.loss3 14 0 16 0 28 0), (.loss3 14 0 16 1 28 0), (.loss3 14 0 16 0 31 0)])) else (if page < 70 then [(.loss3 14 0 16 1 31 0), (.loss3 14 0 16 0 35 0), (.loss3 14 0 16 1 35 0), (.loss3 14 0 16 0 37 0), (.loss3 14 0 16 1 37 0), (.loss3 14 0 16 0 38 0), (.loss3 14 0 16 1 38 0), (.loss3 14 0 16 0 47 0), (.loss3 14 0 16 1 47 0), (.loss3 14 0 16 0 55 0), (.loss3 14 0 16 1 55 0), (.loss3 14 0 16 0 56 1), (.loss3 14 0 16 1 56 0), (.loss3 14 0 16 0 59 0), (.loss3 14 0 16 1 59 0), (.loss3 14 0 16 0 61 0), (.loss3 14 0 16 1 61 0), (.loss3 14 0 16 0 62 0), (.loss3 14 0 16 1 62 0), (.loss3 14 0 19 0 21 0), (.loss3 14 0 19 0 22 0), (.loss3 14 0 19 0 25 0), (.loss3 14 0 19 0 26 0), (.loss3 14 0 19 0 28 0), (.loss3 14 0 19 0 31 0), (.loss3 14 0 19 0 35 0), (.loss3 14 0 19 0 37 0), (.loss3 14 0 19 0 38 0), (.loss3 14 0 19 0 47 0), (.loss3 14 0 19 0 55 0), (.loss3 14 0 19 0 56 0), (.loss3 14 0 19 0 56 1), (.loss3 14 0 19 0 59 0), (.loss3 14 0 19 0 61 0), (.loss3 14 0 19 0 62 0), (.loss3 14 0 21 0 22 0), (.loss3 14 0 21 0 25 0), (.loss3 14 0 21 0 26 0), (.loss3 14 0 21 0 28 0), (.loss3 14 0 21 0 31 0), (.loss3 14 0 21 0 35 0), (.loss3 14 0 21 0 37 0), (.loss3 14 0 21 0 38 0), (.loss3 14 0 21 0 47 0), (.loss3 14 0 21 0 55 0), (.loss3 14 0 21 0 56 0), (.loss3 14 0 21 0 56 1), (.loss3 14 0 21 0 59 0), (.loss3 14 0 21 0 61 0), (.loss3 14 0 21 0 62 0), (.loss3 14 0 22 0 25 0), (.loss3 14 0 22 0 26 0), (.loss3 14 0 22 0 28 0), (.loss3 14 0 22 0 31 0), (.loss3 14 0 22 0 35 0), (.loss3 14 0 22 0 37 0), (.loss3 14 0 22 0 38 0), (.loss3 14 0 22 0 47 0), (.loss3 14 0 22 0 55 0), (.loss3 14 0 22 0 56 0), (.loss3 14 0 22 0 56 1), (.loss3 14 0 22 0 59 0), (.loss3 14 0 22 0 61 0), (.loss3 14 0 22 0 62 0)] else (if page < 71 then [(.loss3 14 0 25 0 26 0), (.loss3 14 0 25 0 28 0), (.loss3 14 0 25 0 31 0), (.loss3 14 0 25 0 35 0), (.loss3 14 0 25 0 37 0), (.loss3 14 0 25 0 38 0), (.loss3 14 0 25 0 47 0), (.loss3 14 0 25 0 55 0), (.loss3 14 0 25 0 56 0), (.loss3 14 0 25 0 56 1), (.loss3 14 0 25 0 59 0), (.loss3 14 0 25 0 61 0), (.loss3 14 0 25 0 62 0), (.loss3 14 0 26 0 28 0), (.loss3 14 0 26 0 31 0), (.loss3 14 0 26 0 35 0), (.loss3 14 0 26 0 37 0), (.loss3 14 0 26 0 38 0), (.loss3 14 0 26 0 47 0), (.loss3 14 0 26 0 55 0), (.loss3 14 0 26 0 56 0), (.loss3 14 0 26 0 56 1), (.loss3 14 0 26 0 59 0), (.loss3 14 0 26 0 61 0), (.loss3 14 0 26 0 62 0), (.loss3 14 0 28 0 31 0), (.loss3 14 0 28 0 35 0), (.loss3 14 0 28 0 37 0), (.loss3 14 0 28 0 38 0), (.loss3 14 0 28 0 47 0), (.loss3 14 0 28 0 55 0), (.loss3 14 0 28 0 56 0), (.loss3 14 0 28 0 56 1), (.loss3 14 0 28 0 59 0), (.loss3 14 0 28 0 61 0), (.loss3 14 0 28 0 62 0), (.loss3 14 0 31 0 35 0), (.loss3 14 0 31 0 37 0), (.loss3 14 0 31 0 38 0), (.loss3 14 0 31 0 47 0), (.loss3 14 0 31 0 55 0), (.loss3 14 0 31 0 56 0), (.loss3 14 0 31 0 56 1), (.loss3 14 0 31 0 59 0), (.loss3 14 0 31 0 61 0), (.loss3 14 0 31 0 62 0), (.loss3 14 0 35 0 37 0), (.loss3 14 0 35 0 38 0), (.loss3 14 0 35 0 47 0), (.loss3 14 0 35 0 55 0), (.loss3 14 0 35 0 56 0), (.loss3 14 0 35 0 56 1), (.loss3 14 0 35 0 59 0), (.loss3 14 0 35 0 61 0), (.loss3 14 0 35 0 62 0), (.loss3 14 0 37 0 38 0), (.loss3 14 0 37 0 47 0), (.loss3 14 0 37 0 55 0), (.loss3 14 0 37 0 56 0), (.loss3 14 0 37 0 56 1), (.loss3 14 0 37 0 59 0), (.loss3 14 0 37 0 61 0), (.loss3 14 0 37 0 62 0), (.loss3 14 0 38 0 47 0)] else [(.loss3 14 0 38 0 55 0), (.loss3 14 0 38 0 56 0), (.loss3 14 0 38 0 56 1), (.loss3 14 0 38 0 59 0), (.loss3 14 0 38 0 61 0), (.loss3 14 0 38 0 62 0), (.loss3 14 0 47 0 55 0), (.loss3 14 0 47 0 56 0), (.loss3 14 0 47 0 56 1), (.loss3 14 0 47 0 59 0), (.loss3 14 0 47 0 61 0), (.loss3 14 0 47 0 62 0), (.loss3 14 0 55 0 56 0), (.loss3 14 0 55 0 56 1), (.loss3 14 0 55 0 59 0), (.loss3 14 0 55 0 61 0), (.loss3 14 0 55 0 62 0), (.loss3 14 0 56 0 59 0), (.loss3 14 0 56 1 59 0), (.loss3 14 0 56 0 61 0), (.loss3 14 0 56 1 61 0), (.loss3 14 0 56 0 62 0), (.loss3 14 0 56 1 62 0), (.loss3 14 0 59 0 61 0), (.loss3 14 0 59 0 62 0), (.loss3 14 0 61 0 62 0), (.loss3 16 0 19 0 21 0), (.loss3 16 1 19 0 21 0), (.loss3 16 0 19 0 22 0), (.loss3 16 1 19 0 22 0), (.loss3 16 0 19 0 25 0), (.loss3 16 1 19 0 25 0), (.loss3 16 0 19 0 26 0), (.loss3 16 1 19 0 26 0), (.loss3 16 0 19 0 28 0), (.loss3 16 1 19 0 28 0), (.loss3 16 0 19 0 31 0), (.loss3 16 1 19 0 31 0), (.loss3 16 0 19 0 35 0), (.loss3 16 1 19 0 35 0), (.loss3 16 0 19 0 37 0), (.loss3 16 1 19 0 37 0), (.loss3 16 0 19 0 38 0), (.loss3 16 1 19 0 38 0), (.loss3 16 0 19 0 47 0), (.loss3 16 1 19 0 47 0), (.loss3 16 0 19 0 55 0), (.loss3 16 1 19 0 55 0), (.loss3 16 0 19 0 56 1), (.loss3 16 1 19 0 56 0), (.loss3 16 0 19 0 59 0), (.loss3 16 1 19 0 59 0), (.loss3 16 0 19 0 61 0), (.loss3 16 1 19 0 61 0), (.loss3 16 0 19 0 62 0), (.loss3 16 1 19 0 62 0), (.loss3 16 0 21 0 22 0), (.loss3 16 1 21 0 22 0), (.loss3 16 0 21 0 25 0), (.loss3 16 1 21 0 25 0), (.loss3 16 0 21 0 26 0), (.loss3 16 1 21 0 26 0), (.loss3 16 0 21 0 28 0), (.loss3 16 1 21 0 28 0)]))) else (if page < 75 then (if page < 73 then [(.loss3 16 0 21 0 31 0), (.loss3 16 1 21 0 31 0), (.loss3 16 0 21 0 35 0), (.loss3 16 1 21 0 35 0), (.loss3 16 0 21 0 37 0), (.loss3 16 1 21 0 37 0), (.loss3 16 0 21 0 38 0), (.loss3 16 1 21 0 38 0), (.loss3 16 0 21 0 47 0), (.loss3 16 1 21 0 47 0), (.loss3 16 0 21 0 55 0), (.loss3 16 1 21 0 55 0), (.loss3 16 0 21 0 56 1), (.loss3 16 1 21 0 56 0), (.loss3 16 0 21 0 59 0), (.loss3 16 1 21 0 59 0), (.loss3 16 0 21 0 61 0), (.loss3 16 1 21 0 61 0), (.loss3 16 0 21 0 62 0), (.loss3 16 1 21 0 62 0), (.loss3 16 0 22 0 25 0), (.loss3 16 1 22 0 25 0), (.loss3 16 0 22 0 26 0), (.loss3 16 1 22 0 26 0), (.loss3 16 0 22 0 28 0), (.loss3 16 1 22 0 28 0), (.loss3 16 0 22 0 31 0), (.loss3 16 1 22 0 31 0), (.loss3 16 0 22 0 35 0), (.loss3 16 1 22 0 35 0), (.loss3 16 0 22 0 37 0), (.loss3 16 1 22 0 37 0), (.loss3 16 0 22 0 38 0), (.loss3 16 1 22 0 38 0), (.loss3 16 0 22 0 47 0), (.loss3 16 1 22 0 47 0), (.loss3 16 0 22 0 55 0), (.loss3 16 1 22 0 55 0), (.loss3 16 0 22 0 56 1), (.loss3 16 1 22 0 56 0), (.loss3 16 0 22 0 59 0), (.loss3 16 1 22 0 59 0), (.loss3 16 0 22 0 61 0), (.loss3 16 1 22 0 61 0), (.loss3 16 0 22 0 62 0), (.loss3 16 1 22 0 62 0), (.loss3 16 0 25 0 26 0), (.loss3 16 1 25 0 26 0), (.loss3 16 0 25 0 28 0), (.loss3 16 1 25 0 28 0), (.loss3 16 0 25 0 31 0), (.loss3 16 1 25 0 31 0), (.loss3 16 0 25 0 35 0), (.loss3 16 1 25 0 35 0), (.loss3 16 0 25 0 37 0), (.loss3 16 1 25 0 37 0), (.loss3 16 0 25 0 38 0), (.loss3 16 1 25 0 38 0), (.loss3 16 0 25 0 47 0), (.loss3 16 1 25 0 47 0), (.loss3 16 0 25 0 55 0), (.loss3 16 1 25 0 55 0), (.loss3 16 0 25 0 56 1), (.loss3 16 1 25 0 56 0)] else (if page < 74 then [(.loss3 16 0 25 0 59 0), (.loss3 16 1 25 0 59 0), (.loss3 16 0 25 0 61 0), (.loss3 16 1 25 0 61 0), (.loss3 16 0 25 0 62 0), (.loss3 16 1 25 0 62 0), (.loss3 16 0 26 0 28 0), (.loss3 16 1 26 0 28 0), (.loss3 16 0 26 0 31 0), (.loss3 16 1 26 0 31 0), (.loss3 16 0 26 0 35 0), (.loss3 16 1 26 0 35 0), (.loss3 16 0 26 0 37 0), (.loss3 16 1 26 0 37 0), (.loss3 16 0 26 0 38 0), (.loss3 16 1 26 0 38 0), (.loss3 16 0 26 0 47 0), (.loss3 16 1 26 0 47 0), (.loss3 16 0 26 0 55 0), (.loss3 16 1 26 0 55 0), (.loss3 16 0 26 0 56 1), (.loss3 16 1 26 0 56 0), (.loss3 16 0 26 0 59 0), (.loss3 16 1 26 0 59 0), (.loss3 16 0 26 0 61 0), (.loss3 16 1 26 0 61 0), (.loss3 16 0 26 0 62 0), (.loss3 16 1 26 0 62 0), (.loss3 16 0 28 0 31 0), (.loss3 16 1 28 0 31 0), (.loss3 16 0 28 0 35 0), (.loss3 16 1 28 0 35 0), (.loss3 16 0 28 0 37 0), (.loss3 16 1 28 0 37 0), (.loss3 16 0 28 0 38 0), (.loss3 16 1 28 0 38 0), (.loss3 16 0 28 0 47 0), (.loss3 16 1 28 0 47 0), (.loss3 16 0 28 0 55 0), (.loss3 16 1 28 0 55 0), (.loss3 16 0 28 0 56 1), (.loss3 16 1 28 0 56 0), (.loss3 16 0 28 0 59 0), (.loss3 16 1 28 0 59 0), (.loss3 16 0 28 0 61 0), (.loss3 16 1 28 0 61 0), (.loss3 16 0 28 0 62 0), (.loss3 16 1 28 0 62 0), (.loss3 16 0 31 0 35 0), (.loss3 16 1 31 0 35 0), (.loss3 16 0 31 0 37 0), (.loss3 16 1 31 0 37 0), (.loss3 16 0 31 0 38 0), (.loss3 16 1 31 0 38 0), (.loss3 16 0 31 0 47 0), (.loss3 16 1 31 0 47 0), (.loss3 16 0 31 0 55 0), (.loss3 16 1 31 0 55 0), (.loss3 16 0 31 0 56 1), (.loss3 16 1 31 0 56 0), (.loss3 16 0 31 0 59 0), (.loss3 16 1 31 0 59 0), (.loss3 16 0 31 0 61 0), (.loss3 16 1 31 0 61 0)] else [(.loss3 16 0 31 0 62 0), (.loss3 16 1 31 0 62 0), (.loss3 16 0 35 0 37 0), (.loss3 16 1 35 0 37 0), (.loss3 16 0 35 0 38 0), (.loss3 16 1 35 0 38 0), (.loss3 16 0 35 0 47 0), (.loss3 16 1 35 0 47 0), (.loss3 16 0 35 0 55 0), (.loss3 16 1 35 0 55 0), (.loss3 16 0 35 0 56 1), (.loss3 16 1 35 0 56 0), (.loss3 16 0 35 0 59 0), (.loss3 16 1 35 0 59 0), (.loss3 16 0 35 0 61 0), (.loss3 16 1 35 0 61 0), (.loss3 16 0 35 0 62 0), (.loss3 16 1 35 0 62 0), (.loss3 16 0 37 0 38 0), (.loss3 16 1 37 0 38 0), (.loss3 16 0 37 0 47 0), (.loss3 16 1 37 0 47 0), (.loss3 16 0 37 0 55 0), (.loss3 16 1 37 0 55 0), (.loss3 16 0 37 0 56 1), (.loss3 16 1 37 0 56 0), (.loss3 16 0 37 0 59 0), (.loss3 16 1 37 0 59 0), (.loss3 16 0 37 0 61 0), (.loss3 16 1 37 0 61 0), (.loss3 16 0 37 0 62 0), (.loss3 16 1 37 0 62 0), (.loss3 16 0 38 0 47 0), (.loss3 16 1 38 0 47 0), (.loss3 16 0 38 0 55 0), (.loss3 16 1 38 0 55 0), (.loss3 16 0 38 0 56 1), (.loss3 16 1 38 0 56 0), (.loss3 16 0 38 0 59 0), (.loss3 16 1 38 0 59 0), (.loss3 16 0 38 0 61 0), (.loss3 16 1 38 0 61 0), (.loss3 16 0 38 0 62 0), (.loss3 16 1 38 0 62 0), (.loss3 16 0 47 0 55 0), (.loss3 16 1 47 0 55 0), (.loss3 16 0 47 0 56 1), (.loss3 16 1 47 0 56 0), (.loss3 16 0 47 0 59 0), (.loss3 16 1 47 0 59 0), (.loss3 16 0 47 0 61 0), (.loss3 16 1 47 0 61 0), (.loss3 16 0 47 0 62 0), (.loss3 16 1 47 0 62 0), (.loss3 16 0 55 0 56 1), (.loss3 16 1 55 0 56 0), (.loss3 16 0 55 0 59 0), (.loss3 16 1 55 0 59 0), (.loss3 16 0 55 0 61 0), (.loss3 16 1 55 0 61 0), (.loss3 16 0 55 0 62 0), (.loss3 16 1 55 0 62 0), (.loss3 16 0 56 1 59 0), (.loss3 16 1 56 0 59 0)])) else (if page < 77 then (if page < 76 then [(.loss3 16 0 56 1 61 0), (.loss3 16 1 56 0 61 0), (.loss3 16 0 56 1 62 0), (.loss3 16 1 56 0 62 0), (.loss3 16 0 59 0 61 0), (.loss3 16 1 59 0 61 0), (.loss3 16 0 59 0 62 0), (.loss3 16 1 59 0 62 0), (.loss3 16 0 61 0 62 0), (.loss3 16 1 61 0 62 0), (.loss3 19 0 21 0 22 0), (.loss3 19 0 21 0 25 0), (.loss3 19 0 21 0 26 0), (.loss3 19 0 21 0 28 0), (.loss3 19 0 21 0 31 0), (.loss3 19 0 21 0 35 0), (.loss3 19 0 21 0 37 0), (.loss3 19 0 21 0 38 0), (.loss3 19 0 21 0 47 0), (.loss3 19 0 21 0 55 0), (.loss3 19 0 21 0 56 0), (.loss3 19 0 21 0 56 1), (.loss3 19 0 21 0 59 0), (.loss3 19 0 21 0 61 0), (.loss3 19 0 21 0 62 0), (.loss3 19 0 22 0 25 0), (.loss3 19 0 22 0 26 0), (.loss3 19 0 22 0 28 0), (.loss3 19 0 22 0 31 0), (.loss3 19 0 22 0 35 0), (.loss3 19 0 22 0 37 0), (.loss3 19 0 22 0 38 0), (.loss3 19 0 22 0 47 0), (.loss3 19 0 22 0 55 0), (.loss3 19 0 22 0 56 0), (.loss3 19 0 22 0 56 1), (.loss3 19 0 22 0 59 0), (.loss3 19 0 22 0 61 0), (.loss3 19 0 22 0 62 0), (.loss3 19 0 25 0 26 0), (.loss3 19 0 25 0 28 0), (.loss3 19 0 25 0 31 0), (.loss3 19 0 25 0 35 0), (.loss3 19 0 25 0 37 0), (.loss3 19 0 25 0 38 0), (.loss3 19 0 25 0 47 0), (.loss3 19 0 25 0 55 0), (.loss3 19 0 25 0 56 0), (.loss3 19 0 25 0 56 1), (.loss3 19 0 25 0 59 0), (.loss3 19 0 25 0 61 0), (.loss3 19 0 25 0 62 0), (.loss3 19 0 26 0 28 0), (.loss3 19 0 26 0 31 0), (.loss3 19 0 26 0 35 0), (.loss3 19 0 26 0 37 0), (.loss3 19 0 26 0 38 0), (.loss3 19 0 26 0 47 0), (.loss3 19 0 26 0 55 0), (.loss3 19 0 26 0 56 0), (.loss3 19 0 26 0 56 1), (.loss3 19 0 26 0 59 0), (.loss3 19 0 26 0 61 0), (.loss3 19 0 26 0 62 0)] else [(.loss3 19 0 28 0 31 0), (.loss3 19 0 28 0 35 0), (.loss3 19 0 28 0 37 0), (.loss3 19 0 28 0 38 0), (.loss3 19 0 28 0 47 0), (.loss3 19 0 28 0 55 0), (.loss3 19 0 28 0 56 0), (.loss3 19 0 28 0 56 1), (.loss3 19 0 28 0 59 0), (.loss3 19 0 28 0 61 0), (.loss3 19 0 28 0 62 0), (.loss3 19 0 31 0 35 0), (.loss3 19 0 31 0 37 0), (.loss3 19 0 31 0 38 0), (.loss3 19 0 31 0 47 0), (.loss3 19 0 31 0 55 0), (.loss3 19 0 31 0 56 0), (.loss3 19 0 31 0 56 1), (.loss3 19 0 31 0 59 0), (.loss3 19 0 31 0 61 0), (.loss3 19 0 31 0 62 0), (.loss3 19 0 35 0 37 0), (.loss3 19 0 35 0 38 0), (.loss3 19 0 35 0 47 0), (.loss3 19 0 35 0 55 0), (.loss3 19 0 35 0 56 0), (.loss3 19 0 35 0 56 1), (.loss3 19 0 35 0 59 0), (.loss3 19 0 35 0 61 0), (.loss3 19 0 35 0 62 0), (.loss3 19 0 37 0 38 0), (.loss3 19 0 37 0 47 0), (.loss3 19 0 37 0 55 0), (.loss3 19 0 37 0 56 0), (.loss3 19 0 37 0 56 1), (.loss3 19 0 37 0 59 0), (.loss3 19 0 37 0 61 0), (.loss3 19 0 37 0 62 0), (.loss3 19 0 38 0 47 0), (.loss3 19 0 38 0 55 0), (.loss3 19 0 38 0 56 0), (.loss3 19 0 38 0 56 1), (.loss3 19 0 38 0 59 0), (.loss3 19 0 38 0 61 0), (.loss3 19 0 38 0 62 0), (.loss3 19 0 47 0 55 0), (.loss3 19 0 47 0 56 0), (.loss3 19 0 47 0 56 1), (.loss3 19 0 47 0 59 0), (.loss3 19 0 47 0 61 0), (.loss3 19 0 47 0 62 0), (.loss3 19 0 55 0 56 0), (.loss3 19 0 55 0 56 1), (.loss3 19 0 55 0 59 0), (.loss3 19 0 55 0 61 0), (.loss3 19 0 55 0 62 0), (.loss3 19 0 56 0 59 0), (.loss3 19 0 56 1 59 0), (.loss3 19 0 56 0 61 0), (.loss3 19 0 56 1 61 0), (.loss3 19 0 56 0 62 0), (.loss3 19 0 56 1 62 0), (.loss3 19 0 59 0 61 0), (.loss3 19 0 59 0 62 0)]) else (if page < 78 then [(.loss3 19 0 61 0 62 0), (.loss3 21 0 22 0 25 0), (.loss3 21 0 22 0 26 0), (.loss3 21 0 22 0 28 0), (.loss3 21 0 22 0 31 0), (.loss3 21 0 22 0 35 0), (.loss3 21 0 22 0 37 0), (.loss3 21 0 22 0 38 0), (.loss3 21 0 22 0 47 0), (.loss3 21 0 22 0 55 0), (.loss3 21 0 22 0 56 0), (.loss3 21 0 22 0 56 1), (.loss3 21 0 22 0 59 0), (.loss3 21 0 22 0 61 0), (.loss3 21 0 22 0 62 0), (.loss3 21 0 25 0 26 0), (.loss3 21 0 25 0 28 0), (.loss3 21 0 25 0 31 0), (.loss3 21 0 25 0 35 0), (.loss3 21 0 25 0 37 0), (.loss3 21 0 25 0 38 0), (.loss3 21 0 25 0 47 0), (.loss3 21 0 25 0 55 0), (.loss3 21 0 25 0 56 0), (.loss3 21 0 25 0 56 1), (.loss3 21 0 25 0 59 0), (.loss3 21 0 25 0 61 0), (.loss3 21 0 25 0 62 0), (.loss3 21 0 26 0 28 0), (.loss3 21 0 26 0 31 0), (.loss3 21 0 26 0 35 0), (.loss3 21 0 26 0 37 0), (.loss3 21 0 26 0 38 0), (.loss3 21 0 26 0 47 0), (.loss3 21 0 26 0 55 0), (.loss3 21 0 26 0 56 0), (.loss3 21 0 26 0 56 1), (.loss3 21 0 26 0 59 0), (.loss3 21 0 26 0 61 0), (.loss3 21 0 26 0 62 0), (.loss3 21 0 28 0 31 0), (.loss3 21 0 28 0 35 0), (.loss3 21 0 28 0 37 0), (.loss3 21 0 28 0 38 0), (.loss3 21 0 28 0 47 0), (.loss3 21 0 28 0 55 0), (.loss3 21 0 28 0 56 0), (.loss3 21 0 28 0 56 1), (.loss3 21 0 28 0 59 0), (.loss3 21 0 28 0 61 0), (.loss3 21 0 28 0 62 0), (.loss3 21 0 31 0 35 0), (.loss3 21 0 31 0 37 0), (.loss3 21 0 31 0 38 0), (.loss3 21 0 31 0 47 0), (.loss3 21 0 31 0 55 0), (.loss3 21 0 31 0 56 0), (.loss3 21 0 31 0 56 1), (.loss3 21 0 31 0 59 0), (.loss3 21 0 31 0 61 0), (.loss3 21 0 31 0 62 0), (.loss3 21 0 35 0 37 0), (.loss3 21 0 35 0 38 0), (.loss3 21 0 35 0 47 0)] else [(.loss3 21 0 35 0 55 0), (.loss3 21 0 35 0 56 0), (.loss3 21 0 35 0 56 1), (.loss3 21 0 35 0 59 0), (.loss3 21 0 35 0 61 0), (.loss3 21 0 35 0 62 0), (.loss3 21 0 37 0 38 0), (.loss3 21 0 37 0 47 0), (.loss3 21 0 37 0 55 0), (.loss3 21 0 37 0 56 0), (.loss3 21 0 37 0 56 1), (.loss3 21 0 37 0 59 0), (.loss3 21 0 37 0 61 0), (.loss3 21 0 37 0 62 0), (.loss3 21 0 38 0 47 0), (.loss3 21 0 38 0 55 0), (.loss3 21 0 38 0 56 0), (.loss3 21 0 38 0 56 1), (.loss3 21 0 38 0 59 0), (.loss3 21 0 38 0 61 0), (.loss3 21 0 38 0 62 0), (.loss3 21 0 47 0 55 0), (.loss3 21 0 47 0 56 0), (.loss3 21 0 47 0 56 1), (.loss3 21 0 47 0 59 0), (.loss3 21 0 47 0 61 0), (.loss3 21 0 47 0 62 0), (.loss3 21 0 55 0 56 0), (.loss3 21 0 55 0 56 1), (.loss3 21 0 55 0 59 0), (.loss3 21 0 55 0 61 0), (.loss3 21 0 55 0 62 0), (.loss3 21 0 56 0 59 0), (.loss3 21 0 56 1 59 0), (.loss3 21 0 56 0 61 0), (.loss3 21 0 56 1 61 0), (.loss3 21 0 56 0 62 0), (.loss3 21 0 56 1 62 0), (.loss3 21 0 59 0 61 0), (.loss3 21 0 59 0 62 0), (.loss3 21 0 61 0 62 0), (.loss3 22 0 25 0 26 0), (.loss3 22 0 25 0 28 0), (.loss3 22 0 25 0 31 0), (.loss3 22 0 25 0 35 0), (.loss3 22 0 25 0 37 0), (.loss3 22 0 25 0 38 0), (.loss3 22 0 25 0 47 0), (.loss3 22 0 25 0 55 0), (.loss3 22 0 25 0 56 0), (.loss3 22 0 25 0 56 1), (.loss3 22 0 25 0 59 0), (.loss3 22 0 25 0 61 0), (.loss3 22 0 25 0 62 0), (.loss3 22 0 26 0 28 0), (.loss3 22 0 26 0 31 0), (.loss3 22 0 26 0 35 0), (.loss3 22 0 26 0 37 0), (.loss3 22 0 26 0 38 0), (.loss3 22 0 26 0 47 0), (.loss3 22 0 26 0 55 0), (.loss3 22 0 26 0 56 0), (.loss3 22 0 26 0 56 1), (.loss3 22 0 26 0 59 0)]))))) else (if page < 92 then (if page < 85 then (if page < 82 then (if page < 80 then [(.loss3 22 0 26 0 61 0), (.loss3 22 0 26 0 62 0), (.loss3 22 0 28 0 31 0), (.loss3 22 0 28 0 35 0), (.loss3 22 0 28 0 37 0), (.loss3 22 0 28 0 38 0), (.loss3 22 0 28 0 47 0), (.loss3 22 0 28 0 55 0), (.loss3 22 0 28 0 56 0), (.loss3 22 0 28 0 56 1), (.loss3 22 0 28 0 59 0), (.loss3 22 0 28 0 61 0), (.loss3 22 0 28 0 62 0), (.loss3 22 0 31 0 35 0), (.loss3 22 0 31 0 37 0), (.loss3 22 0 31 0 38 0), (.loss3 22 0 31 0 47 0), (.loss3 22 0 31 0 55 0), (.loss3 22 0 31 0 56 0), (.loss3 22 0 31 0 56 1), (.loss3 22 0 31 0 59 0), (.loss3 22 0 31 0 61 0), (.loss3 22 0 31 0 62 0), (.loss3 22 0 35 0 37 0), (.loss3 22 0 35 0 38 0), (.loss3 22 0 35 0 47 0), (.loss3 22 0 35 0 55 0), (.loss3 22 0 35 0 56 0), (.loss3 22 0 35 0 56 1), (.loss3 22 0 35 0 59 0), (.loss3 22 0 35 0 61 0), (.loss3 22 0 35 0 62 0), (.loss3 22 0 37 0 38 0), (.loss3 22 0 37 0 47 0), (.loss3 22 0 37 0 55 0), (.loss3 22 0 37 0 56 0), (.loss3 22 0 37 0 56 1), (.loss3 22 0 37 0 59 0), (.loss3 22 0 37 0 61 0), (.loss3 22 0 37 0 62 0), (.loss3 22 0 38 0 47 0), (.loss3 22 0 38 0 55 0), (.loss3 22 0 38 0 56 0), (.loss3 22 0 38 0 56 1), (.loss3 22 0 38 0 59 0), (.loss3 22 0 38 0 61 0), (.loss3 22 0 38 0 62 0), (.loss3 22 0 47 0 55 0), (.loss3 22 0 47 0 56 0), (.loss3 22 0 47 0 56 1), (.loss3 22 0 47 0 59 0), (.loss3 22 0 47 0 61 0), (.loss3 22 0 47 0 62 0), (.loss3 22 0 55 0 56 0), (.loss3 22 0 55 0 56 1), (.loss3 22 0 55 0 59 0), (.loss3 22 0 55 0 61 0), (.loss3 22 0 55 0 62 0), (.loss3 22 0 56 0 59 0), (.loss3 22 0 56 1 59 0), (.loss3 22 0 56 0 61 0), (.loss3 22 0 56 1 61 0), (.loss3 22 0 56 0 62 0), (.loss3 22 0 56 1 62 0)] else (if page < 81 then [(.loss3 22 0 59 0 61 0), (.loss3 22 0 59 0 62 0), (.loss3 22 0 61 0 62 0), (.loss3 25 0 26 0 28 0), (.loss3 25 0 26 0 31 0), (.loss3 25 0 26 0 35 0), (.loss3 25 0 26 0 37 0), (.loss3 25 0 26 0 38 0), (.loss3 25 0 26 0 47 0), (.loss3 25 0 26 0 55 0), (.loss3 25 0 26 0 56 0), (.loss3 25 0 26 0 56 1), (.loss3 25 0 26 0 59 0), (.loss3 25 0 26 0 61 0), (.loss3 25 0 26 0 62 0), (.loss3 25 0 28 0 31 0), (.loss3 25 0 28 0 35 0), (.loss3 25 0 28 0 37 0), (.loss3 25 0 28 0 38 0), (.loss3 25 0 28 0 47 0), (.loss3 25 0 28 0 55 0), (.loss3 25 0 28 0 56 0), (.loss3 25 0 28 0 56 1), (.loss3 25 0 28 0 59 0), (.loss3 25 0 28 0 61 0), (.loss3 25 0 28 0 62 0), (.loss3 25 0 31 0 35 0), (.loss3 25 0 31 0 37 0), (.loss3 25 0 31 0 38 0), (.loss3 25 0 31 0 47 0), (.loss3 25 0 31 0 55 0), (.loss3 25 0 31 0 56 0), (.loss3 25 0 31 0 56 1), (.loss3 25 0 31 0 59 0), (.loss3 25 0 31 0 61 0), (.loss3 25 0 31 0 62 0), (.loss3 25 0 35 0 37 0), (.loss3 25 0 35 0 38 0), (.loss3 25 0 35 0 47 0), (.loss3 25 0 35 0 55 0), (.loss3 25 0 35 0 56 0), (.loss3 25 0 35 0 56 1), (.loss3 25 0 35 0 59 0), (.loss3 25 0 35 0 61 0), (.loss3 25 0 35 0 62 0), (.loss3 25 0 37 0 38 0), (.loss3 25 0 37 0 47 0), (.loss3 25 0 37 0 55 0), (.loss3 25 0 37 0 56 0), (.loss3 25 0 37 0 56 1), (.loss3 25 0 37 0 59 0), (.loss3 25 0 37 0 61 0), (.loss3 25 0 37 0 62 0), (.loss3 25 0 38 0 47 0), (.loss3 25 0 38 0 55 0), (.loss3 25 0 38 0 56 0), (.loss3 25 0 38 0 56 1), (.loss3 25 0 38 0 59 0), (.loss3 25 0 38 0 61 0), (.loss3 25 0 38 0 62 0), (.loss3 25 0 47 0 55 0), (.loss3 25 0 47 0 56 0), (.loss3 25 0 47 0 56 1), (.loss3 25 0 47 0 59 0)] else [(.loss3 25 0 47 0 61 0), (.loss3 25 0 47 0 62 0), (.loss3 25 0 55 0 56 0), (.loss3 25 0 55 0 56 1), (.loss3 25 0 55 0 59 0), (.loss3 25 0 55 0 61 0), (.loss3 25 0 55 0 62 0), (.loss3 25 0 56 0 59 0), (.loss3 25 0 56 1 59 0), (.loss3 25 0 56 0 61 0), (.loss3 25 0 56 1 61 0), (.loss3 25 0 56 0 62 0), (.loss3 25 0 56 1 62 0), (.loss3 25 0 59 0 61 0), (.loss3 25 0 59 0 62 0), (.loss3 25 0 61 0 62 0), (.loss3 26 0 28 0 31 0), (.loss3 26 0 28 0 35 0), (.loss3 26 0 28 0 37 0), (.loss3 26 0 28 0 38 0), (.loss3 26 0 28 0 47 0), (.loss3 26 0 28 0 55 0), (.loss3 26 0 28 0 56 0), (.loss3 26 0 28 0 56 1), (.loss3 26 0 28 0 59 0), (.loss3 26 0 28 0 61 0), (.loss3 26 0 28 0 62 0), (.loss3 26 0 31 0 35 0), (.loss3 26 0 31 0 37 0), (.loss3 26 0 31 0 38 0), (.loss3 26 0 31 0 47 0), (.loss3 26 0 31 0 55 0), (.loss3 26 0 31 0 56 0), (.loss3 26 0 31 0 56 1), (.loss3 26 0 31 0 59 0), (.loss3 26 0 31 0 61 0), (.loss3 26 0 31 0 62 0), (.loss3 26 0 35 0 37 0), (.loss3 26 0 35 0 38 0), (.loss3 26 0 35 0 47 0), (.loss3 26 0 35 0 55 0), (.loss3 26 0 35 0 56 0), (.loss3 26 0 35 0 56 1), (.loss3 26 0 35 0 59 0), (.loss3 26 0 35 0 61 0), (.loss3 26 0 35 0 62 0), (.loss3 26 0 37 0 38 0), (.loss3 26 0 37 0 47 0), (.loss3 26 0 37 0 55 0), (.loss3 26 0 37 0 56 0), (.loss3 26 0 37 0 56 1), (.loss3 26 0 37 0 59 0), (.loss3 26 0 37 0 61 0), (.loss3 26 0 37 0 62 0), (.loss3 26 0 38 0 47 0), (.loss3 26 0 38 0 55 0), (.loss3 26 0 38 0 56 0), (.loss3 26 0 38 0 56 1), (.loss3 26 0 38 0 59 0), (.loss3 26 0 38 0 61 0), (.loss3 26 0 38 0 62 0), (.loss3 26 0 47 0 55 0), (.loss3 26 0 47 0 56 0), (.loss3 26 0 47 0 56 1)])) else (if page < 83 then [(.loss3 26 0 47 0 59 0), (.loss3 26 0 47 0 61 0), (.loss3 26 0 47 0 62 0), (.loss3 26 0 55 0 56 0), (.loss3 26 0 55 0 56 1), (.loss3 26 0 55 0 59 0), (.loss3 26 0 55 0 61 0), (.loss3 26 0 55 0 62 0), (.loss3 26 0 56 0 59 0), (.loss3 26 0 56 1 59 0), (.loss3 26 0 56 0 61 0), (.loss3 26 0 56 1 61 0), (.loss3 26 0 56 0 62 0), (.loss3 26 0 56 1 62 0), (.loss3 26 0 59 0 61 0), (.loss3 26 0 59 0 62 0), (.loss3 26 0 61 0 62 0), (.loss3 28 0 31 0 35 0), (.loss3 28 0 31 0 37 0), (.loss3 28 0 31 0 38 0), (.loss3 28 0 31 0 47 0), (.loss3 28 0 31 0 55 0), (.loss3 28 0 31 0 56 0), (.loss3 28 0 31 0 56 1), (.loss3 28 0 31 0 59 0), (.loss3 28 0 31 0 61 0), (.loss3 28 0 31 0 62 0), (.loss3 28 0 35 0 37 0), (.loss3 28 0 35 0 38 0), (.loss3 28 0 35 0 47 0), (.loss3 28 0 35 0 55 0), (.loss3 28 0 35 0 56 0), (.loss3 28 0 35 0 56 1), (.loss3 28 0 35 0 59 0), (.loss3 28 0 35 0 61 0), (.loss3 28 0 35 0 62 0), (.loss3 28 0 37 0 38 0), (.loss3 28 0 37 0 47 0), (.loss3 28 0 37 0 55 0), (.loss3 28 0 37 0 56 0), (.loss3 28 0 37 0 56 1), (.loss3 28 0 37 0 59 0), (.loss3 28 0 37 0 61 0), (.loss3 28 0 37 0 62 0), (.loss3 28 0 38 0 47 0), (.loss3 28 0 38 0 55 0), (.loss3 28 0 38 0 56 0), (.loss3 28 0 38 0 56 1), (.loss3 28 0 38 0 59 0), (.loss3 28 0 38 0 61 0), (.loss3 28 0 38 0 62 0), (.loss3 28 0 47 0 55 0), (.loss3 28 0 47 0 56 0), (.loss3 28 0 47 0 56 1), (.loss3 28 0 47 0 59 0), (.loss3 28 0 47 0 61 0), (.loss3 28 0 47 0 62 0), (.loss3 28 0 55 0 56 0), (.loss3 28 0 55 0 56 1), (.loss3 28 0 55 0 59 0), (.loss3 28 0 55 0 61 0), (.loss3 28 0 55 0 62 0), (.loss3 28 0 56 0 59 0), (.loss3 28 0 56 1 59 0)] else (if page < 84 then [(.loss3 28 0 56 0 61 0), (.loss3 28 0 56 1 61 0), (.loss3 28 0 56 0 62 0), (.loss3 28 0 56 1 62 0), (.loss3 28 0 59 0 61 0), (.loss3 28 0 59 0 62 0), (.loss3 28 0 61 0 62 0), (.loss3 31 0 35 0 37 0), (.loss3 31 0 35 0 38 0), (.loss3 31 0 35 0 47 0), (.loss3 31 0 35 0 55 0), (.loss3 31 0 35 0 56 0), (.loss3 31 0 35 0 56 1), (.loss3 31 0 35 0 59 0), (.loss3 31 0 35 0 61 0), (.loss3 31 0 35 0 62 0), (.loss3 31 0 37 0 38 0), (.loss3 31 0 37 0 47 0), (.loss3 31 0 37 0 55 0), (.loss3 31 0 37 0 56 0), (.loss3 31 0 37 0 56 1), (.loss3 31 0 37 0 59 0), (.loss3 31 0 37 0 61 0), (.loss3 31 0 37 0 62 0), (.loss3 31 0 38 0 47 0), (.loss3 31 0 38 0 55 0), (.loss3 31 0 38 0 56 0), (.loss3 31 0 38 0 56 1), (.loss3 31 0 38 0 59 0), (.loss3 31 0 38 0 61 0), (.loss3 31 0 38 0 62 0), (.loss3 31 0 47 0 55 0), (.loss3 31 0 47 0 56 0), (.loss3 31 0 47 0 56 1), (.loss3 31 0 47 0 59 0), (.loss3 31 0 47 0 61 0), (.loss3 31 0 47 0 62 0), (.loss3 31 0 55 0 56 0), (.loss3 31 0 55 0 56 1), (.loss3 31 0 55 0 59 0), (.loss3 31 0 55 0 61 0), (.loss3 31 0 55 0 62 0), (.loss3 31 0 56 0 59 0), (.loss3 31 0 56 1 59 0), (.loss3 31 0 56 0 61 0), (.loss3 31 0 56 1 61 0), (.loss3 31 0 56 0 62 0), (.loss3 31 0 56 1 62 0), (.loss3 31 0 59 0 61 0), (.loss3 31 0 59 0 62 0), (.loss3 31 0 61 0 62 0), (.loss3 35 0 37 0 38 0), (.loss3 35 0 37 0 47 0), (.loss3 35 0 37 0 55 0), (.loss3 35 0 37 0 56 0), (.loss3 35 0 37 0 56 1), (.loss3 35 0 37 0 59 0), (.loss3 35 0 37 0 61 0), (.loss3 35 0 37 0 62 0), (.loss3 35 0 38 0 47 0), (.loss3 35 0 38 0 55 0), (.loss3 35 0 38 0 56 0), (.loss3 35 0 38 0 56 1), (.loss3 35 0 38 0 59 0)] else [(.loss3 35 0 38 0 61 0), (.loss3 35 0 38 0 62 0), (.loss3 35 0 47 0 55 0), (.loss3 35 0 47 0 56 0), (.loss3 35 0 47 0 56 1), (.loss3 35 0 47 0 59 0), (.loss3 35 0 47 0 61 0), (.loss3 35 0 47 0 62 0), (.loss3 35 0 55 0 56 0), (.loss3 35 0 55 0 56 1), (.loss3 35 0 55 0 59 0), (.loss3 35 0 55 0 61 0), (.loss3 35 0 55 0 62 0), (.loss3 35 0 56 0 59 0), (.loss3 35 0 56 1 59 0), (.loss3 35 0 56 0 61 0), (.loss3 35 0 56 1 61 0), (.loss3 35 0 56 0 62 0), (.loss3 35 0 56 1 62 0), (.loss3 35 0 59 0 61 0), (.loss3 35 0 59 0 62 0), (.loss3 35 0 61 0 62 0), (.loss3 37 0 38 0 47 0), (.loss3 37 0 38 0 55 0), (.loss3 37 0 38 0 56 0), (.loss3 37 0 38 0 56 1), (.loss3 37 0 38 0 59 0), (.loss3 37 0 38 0 61 0), (.loss3 37 0 38 0 62 0), (.loss3 37 0 47 0 55 0), (.loss3 37 0 47 0 56 0), (.loss3 37 0 47 0 56 1), (.loss3 37 0 47 0 59 0), (.loss3 37 0 47 0 61 0), (.loss3 37 0 47 0 62 0), (.loss3 37 0 55 0 56 0), (.loss3 37 0 55 0 56 1), (.loss3 37 0 55 0 59 0), (.loss3 37 0 55 0 61 0), (.loss3 37 0 55 0 62 0), (.loss3 37 0 56 0 59 0), (.loss3 37 0 56 1 59 0), (.loss3 37 0 56 0 61 0), (.loss3 37 0 56 1 61 0), (.loss3 37 0 56 0 62 0), (.loss3 37 0 56 1 62 0), (.loss3 37 0 59 0 61 0), (.loss3 37 0 59 0 62 0), (.loss3 37 0 61 0 62 0), (.loss3 38 0 47 0 55 0), (.loss3 38 0 47 0 56 0), (.loss3 38 0 47 0 56 1), (.loss3 38 0 47 0 59 0), (.loss3 38 0 47 0 61 0), (.loss3 38 0 47 0 62 0), (.loss3 38 0 55 0 56 0), (.loss3 38 0 55 0 56 1), (.loss3 38 0 55 0 59 0), (.loss3 38 0 55 0 61 0), (.loss3 38 0 55 0 62 0), (.loss3 38 0 56 0 59 0), (.loss3 38 0 56 1 59 0), (.loss3 38 0 56 0 61 0), (.loss3 38 0 56 1 61 0)]))) else (if page < 88 then (if page < 86 then [(.loss3 38 0 56 0 62 0), (.loss3 38 0 56 1 62 0), (.loss3 38 0 59 0 61 0), (.loss3 38 0 59 0 62 0), (.loss3 38 0 61 0 62 0), (.loss3 47 0 55 0 56 0), (.loss3 47 0 55 0 56 1), (.loss3 47 0 55 0 59 0), (.loss3 47 0 55 0 61 0), (.loss3 47 0 55 0 62 0), (.loss3 47 0 56 0 59 0), (.loss3 47 0 56 1 59 0), (.loss3 47 0 56 0 61 0), (.loss3 47 0 56 1 61 0), (.loss3 47 0 56 0 62 0), (.loss3 47 0 56 1 62 0), (.loss3 47 0 59 0 61 0), (.loss3 47 0 59 0 62 0), (.loss3 47 0 61 0 62 0), (.loss3 55 0 56 0 59 0), (.loss3 55 0 56 1 59 0), (.loss3 55 0 56 0 61 0), (.loss3 55 0 56 1 61 0), (.loss3 55 0 56 0 62 0), (.loss3 55 0 56 1 62 0), (.loss3 55 0 59 0 61 0), (.loss3 55 0 59 0 62 0), (.loss3 55 0 61 0 62 0), (.loss3 56 0 59 0 61 0), (.loss3 56 1 59 0 61 0), (.loss3 56 0 59 0 62 0), (.loss3 56 1 59 0 62 0), (.loss3 56 0 61 0 62 0), (.loss3 56 1 61 0 62 0), (.loss3 59 0 61 0 62 0), (.hole 3), (.firstc false 1 3), (.hole 5), (.stayc false 2 1), (.firstc false 2 5), (.incc false 2 2 5), (.hole 6), (.stayc false 3 1), (.firstc false 3 6), (.stayc false 3 2), (.incc false 3 2 6), (.incc false 3 3 6), (.hole 9), (.stayc false 4 1), (.firstc false 4 9), (.stayc false 4 2), (.incc false 4 2 9), (.stayc false 4 3), (.incc false 4 3 9), (.incc false 4 4 9), (.hole 10), (.stayc false 5 1), (.firstc false 5 10), (.stayc false 5 2), (.incc false 5 2 10), (.stayc false 5 3), (.incc false 5 3 10), (.stayc false 5 4), (.incc false 5 4 10)] else (if page < 87 then [(.hole 12), (.stayc false 6 1), (.stayc false 6 2), (.incc false 6 2 12), (.stayc false 6 3), (.incc false 6 3 12), (.stayc false 6 4), (.incc false 6 4 12), (.incc false 6 5 12), (.hole 15), (.stayc false 7 1), (.firstc false 7 15), (.stayc false 7 2), (.incc false 7 2 15), (.stayc false 7 3), (.incc false 7 3 15), (.stayc false 7 4), (.incc false 7 4 15), (.stayc false 7 5), (.incc false 7 5 15), (.incc false 7 6 15), (.hole 17), (.stayc false 8 1), (.stayc false 8 2), (.incc false 8 2 17), (.stayc false 8 3), (.incc false 8 3 17), (.stayc false 8 4), (.incc false 8 4 17), (.stayc false 8 5), (.incc false 8 5 17), (.stayc false 8 6), (.incc false 8 6 17), (.hole 18), (.stayc false 9 1), (.stayc false 9 2), (.incc false 9 2 18), (.stayc false 9 3), (.incc false 9 3 18), (.stayc false 9 4), (.incc false 9 4 18), (.stayc false 9 5), (.incc false 9 5 18), (.stayc false 9 6), (.incc false 9 6 18), (.incc false 9 7 18), (.hole 20), (.stayc false 10 1), (.stayc false 10 2), (.stayc false 10 3), (.incc false 10 3 20), (.stayc false 10 4), (.incc false 10 4 20), (.stayc false 10 5), (.incc false 10 5 20), (.stayc false 10 6), (.incc false 10 6 20), (.stayc false 10 7), (.incc false 10 7 20), (.hole 23), (.stayc false 11 2), (.incc false 11 2 23), (.stayc false 11 3), (.incc false 11 3 23)] else [(.stayc false 11 4), (.incc false 11 4 23), (.stayc false 11 5), (.incc false 11 5 23), (.stayc false 11 6), (.incc false 11 6 23), (.stayc false 11 7), (.incc false 11 7 23), (.incc false 11 8 23), (.hole 24), (.stayc false 12 2), (.stayc false 12 3), (.incc false 12 3 24), (.stayc false 12 4), (.incc false 12 4 24), (.stayc false 12 5), (.incc false 12 5 24), (.stayc false 12 6), (.incc false 12 6 24), (.stayc false 12 7), (.incc false 12 7 24), (.stayc false 12 8), (.incc false 12 8 24), (.hole 27), (.stayc false 13 2), (.stayc false 13 3), (.incc false 13 3 27), (.stayc false 13 4), (.incc false 13 4 27), (.stayc false 13 5), (.incc false 13 5 27), (.stayc false 13 6), (.incc false 13 6 27), (.stayc false 13 7), (.incc false 13 7 27), (.stayc false 13 8), (.incc false 13 8 27), (.incc false 13 9 27), (.hole 29), (.stayc false 14 3), (.incc false 14 3 29), (.stayc false 14 4), (.incc false 14 4 29), (.stayc false 14 5), (.incc false 14 5 29), (.stayc false 14 6), (.incc false 14 6 29), (.stayc false 14 7), (.incc false 14 7 29), (.stayc false 14 8), (.incc false 14 8 29), (.stayc false 14 9), (.incc false 14 9 29), (.incc false 14 10 29), (.hole 30), (.stayc false 15 3), (.stayc false 15 4), (.incc false 15 4 30), (.stayc false 15 5), (.incc false 15 5 30), (.stayc false 15 6), (.incc false 15 6 30), (.stayc false 15 7), (.incc false 15 7 30)])) else (if page < 90 then (if page < 89 then [(.stayc false 15 8), (.incc false 15 8 30), (.stayc false 15 9), (.incc false 15 9 30), (.stayc false 15 10), (.incc false 15 10 30), (.hole 33), (.stayc false 16 3), (.stayc false 16 4), (.stayc false 16 5), (.stayc false 16 6), (.incc false 16 6 33), (.stayc false 16 7), (.incc false 16 7 33), (.stayc false 16 8), (.incc false 16 8 33), (.stayc false 16 9), (.incc false 16 9 33), (.stayc false 16 10), (.incc false 16 10 33), (.hole 34), (.stayc false 17 3), (.stayc false 17 4), (.stayc false 17 5), (.incc false 17 5 34), (.stayc false 17 6), (.incc false 17 6 34), (.stayc false 17 7), (.incc false 17 7 34), (.stayc false 17 8), (.incc false 17 8 34), (.stayc false 17 9), (.incc false 17 9 34), (.stayc false 17 10), (.incc false 17 10 34), (.hole 36), (.stayc false 18 3), (.stayc false 18 4), (.stayc false 18 5), (.incc false 18 5 36), (.stayc false 18 6), (.incc false 18 6 36), (.stayc false 18 7), (.incc false 18 7 36), (.stayc false 18 8), (.incc false 18 8 36), (.stayc false 18 9), (.incc false 18 9 36), (.stayc false 18 10), (.incc false 18 10 36), (.hole 39), (.stayc false 19 4), (.incc false 19 4 39), (.stayc false 19 5), (.incc false 19 5 39), (.stayc false 19 6), (.incc false 19 6 39), (.stayc false 19 7), (.incc false 19 7 39), (.stayc false 19 8), (.incc false 19 8 39), (.stayc false 19 9), (.incc false 19 9 39), (.stayc false 19 10)] else [(.incc false 19 10 39), (.stayc false 20 4), (.stayc false 20 5), (.stayc false 20 6), (.stayc false 20 7), (.stayc false 20 8), (.stayc false 20 9), (.stayc false 20 10), (.hole 43), (.stayc false 21 4), (.stayc false 21 5), (.incc false 21 5 43), (.stayc false 21 6), (.incc false 21 6 43), (.stayc false 21 7), (.incc false 21 7 43), (.stayc false 21 8), (.incc false 21 8 43), (.stayc false 21 9), (.incc false 21 9 43), (.stayc false 21 10), (.incc false 21 10 43), (.hole 45), (.stayc false 22 4), (.stayc false 22 5), (.stayc false 22 6), (.incc false 22 6 45), (.stayc false 22 7), (.incc false 22 7 45), (.stayc false 22 8), (.incc false 22 8 45), (.stayc false 22 9), (.incc false 22 9 45), (.stayc false 22 10), (.incc false 22 10 45), (.hole 46), (.stayc false 23 4), (.stayc false 23 5), (.stayc false 23 6), (.incc false 23 6 46), (.stayc false 23 7), (.incc false 23 7 46), (.stayc false 23 8), (.incc false 23 8 46), (.stayc false 23 9), (.incc false 23 9 46), (.stayc false 23 10), (.incc false 23 10 46), (.stayc false 24 4), (.stayc false 24 5), (.stayc false 24 6), (.stayc false 24 7), (.stayc false 24 8), (.stayc false 24 9), (.stayc false 24 10), (.hole 51), (.stayc false 25 4), (.stayc false 25 5), (.incc false 25 5 51), (.stayc false 25 6), (.incc false 25 6 51), (.stayc false 25 7), (.incc false 25 7 51), (.stayc false 25 8)]) else (if page < 91 then [(.incc false 25 8 51), (.stayc false 25 9), (.incc false 25 9 51), (.stayc false 25 10), (.incc false 25 10 51), (.hole 53), (.stayc false 26 5), (.incc false 26 5 53), (.stayc false 26 6), (.incc false 26 6 53), (.stayc false 26 7), (.incc false 26 7 53), (.stayc false 26 8), (.incc false 26 8 53), (.stayc false 26 9), (.incc false 26 9 53), (.stayc false 26 10), (.incc false 26 10 53), (.hole 54), (.stayc false 27 6), (.incc false 27 6 54), (.stayc false 27 7), (.incc false 27 7 54), (.stayc false 27 8), (.incc false 27 8 54), (.stayc false 27 9), (.incc false 27 9 54), (.stayc false 27 10), (.incc false 27 10 54), (.hole 57), (.stayc false 28 7), (.incc false 28 7 57), (.stayc false 28 8), (.incc false 28 8 57), (.stayc false 28 9), (.incc false 28 9 57), (.stayc false 28 10), (.incc false 28 10 57), (.hole 58), (.stayc false 29 8), (.incc false 29 8 58), (.stayc false 29 9), (.incc false 29 9 58), (.stayc false 29 10), (.incc false 29 10 58), (.hole 60), (.stayc false 30 9), (.incc false 30 9 60), (.stayc false 30 10), (.incc false 30 10 60), (.hole 63), (.stayc false 31 10), (.incc false 31 10 63), (.capc false), (.hole 1), (.firstc true 0 1), (.hole 2), (.stayc true 1 1), (.firstc true 1 2), (.incc true 1 2 2), (.hole 4), (.stayc true 2 1), (.firstc true 2 4), (.stayc true 2 2)] else [(.incc true 2 2 4), (.incc true 2 3 4), (.hole 7), (.stayc true 3 1), (.stayc true 3 2), (.incc true 3 2 7), (.stayc true 3 3), (.incc true 3 3 7), (.incc true 3 4 7), (.hole 8), (.stayc true 4 1), (.firstc true 4 8), (.stayc true 4 2), (.incc true 4 2 8), (.stayc true 4 3), (.incc true 4 3 8), (.stayc true 4 4), (.incc true 4 4 8), (.incc true 4 5 8), (.stayc true 5 1), (.stayc true 5 2), (.stayc true 5 3), (.stayc true 5 4), (.stayc true 5 5), (.hole 13), (.stayc true 6 1), (.stayc true 6 2), (.incc true 6 2 13), (.stayc true 6 3), (.incc true 6 3 13), (.stayc true 6 4), (.incc true 6 4 13), (.stayc true 6 5), (.incc true 6 5 13), (.hole 14), (.stayc true 7 1), (.stayc true 7 2), (.stayc true 7 3), (.incc true 7 3 14), (.stayc true 7 4), (.incc true 7 4 14), (.stayc true 7 5), (.incc true 7 5 14), (.hole 16), (.stayc true 8 2), (.incc true 8 2 16), (.stayc true 8 3), (.incc true 8 3 16), (.stayc true 8 4), (.incc true 8 4 16), (.stayc true 8 5), (.incc true 8 5 16), (.incc true 8 6 16), (.hole 19), (.stayc true 9 2), (.stayc true 9 3), (.stayc true 9 4), (.incc true 9 4 19), (.stayc true 9 5), (.incc true 9 5 19), (.stayc true 9 6), (.incc true 9 6 19), (.hole 21), (.stayc true 10 2)])))) else (if page < 99 then (if page < 95 then (if page < 93 then [(.stayc true 10 3), (.stayc true 10 4), (.incc true 10 4 21), (.stayc true 10 5), (.incc true 10 5 21), (.stayc true 10 6), (.incc true 10 6 21), (.hole 22), (.stayc true 11 2), (.stayc true 11 3), (.stayc true 11 4), (.incc true 11 4 22), (.stayc true 11 5), (.incc true 11 5 22), (.stayc true 11 6), (.incc true 11 6 22), (.hole 25), (.stayc true 12 2), (.stayc true 12 3), (.stayc true 12 4), (.incc true 12 4 25), (.stayc true 12 5), (.incc true 12 5 25), (.stayc true 12 6), (.incc true 12 6 25), (.hole 26), (.stayc true 13 2), (.stayc true 13 3), (.stayc true 13 4), (.incc true 13 4 26), (.stayc true 13 5), (.incc true 13 5 26), (.stayc true 13 6), (.incc true 13 6 26), (.hole 28), (.stayc true 14 2), (.stayc true 14 3), (.stayc true 14 4), (.incc true 14 4 28), (.stayc true 14 5), (.incc true 14 5 28), (.stayc true 14 6), (.incc true 14 6 28), (.hole 31), (.stayc true 15 2), (.stayc true 15 3), (.incc true 15 3 31), (.stayc true 15 4), (.incc true 15 4 31), (.stayc true 15 5), (.incc true 15 5 31), (.stayc true 15 6), (.incc true 15 6 31), (.hole 32), (.incc true 16 3 32), (.incc true 16 4 32), (.stayc true 16 5), (.incc true 16 5 32), (.incc true 16 6 32), (.incc true 16 7 32), (.hole 35), (.stayc true 17 3), (.stayc true 17 4), (.stayc true 17 5)] else (if page < 94 then [(.incc true 17 5 35), (.stayc true 17 6), (.incc true 17 6 35), (.stayc true 17 7), (.incc true 17 7 35), (.hole 37), (.stayc true 18 3), (.stayc true 18 4), (.stayc true 18 5), (.incc true 18 5 37), (.stayc true 18 6), (.incc true 18 6 37), (.stayc true 18 7), (.incc true 18 7 37), (.hole 38), (.stayc true 19 3), (.stayc true 19 4), (.stayc true 19 5), (.incc true 19 5 38), (.stayc true 19 6), (.incc true 19 6 38), (.stayc true 19 7), (.incc true 19 7 38), (.hole 41), (.stayc true 20 4), (.incc true 20 4 41), (.stayc true 20 5), (.incc true 20 5 41), (.stayc true 20 6), (.incc true 20 6 41), (.stayc true 20 7), (.incc true 20 7 41), (.incc true 20 8 41), (.hole 42), (.stayc true 21 4), (.stayc true 21 5), (.incc true 21 5 42), (.stayc true 21 6), (.incc true 21 6 42), (.stayc true 21 7), (.incc true 21 7 42), (.stayc true 21 8), (.incc true 21 8 42), (.hole 44), (.stayc true 22 5), (.incc true 22 5 44), (.stayc true 22 6), (.incc true 22 6 44), (.stayc true 22 7), (.incc true 22 7 44), (.stayc true 22 8), (.incc true 22 8 44), (.hole 47), (.stayc true 23 5), (.stayc true 23 6), (.incc true 23 6 47), (.stayc true 23 7), (.incc true 23 7 47), (.stayc true 23 8), (.incc true 23 8 47), (.hole 49), (.stayc true 24 5), (.stayc true 24 6), (.incc true 24 6 49)] else [(.stayc true 24 7), (.incc true 24 7 49), (.stayc true 24 8), (.incc true 24 8 49), (.incc true 24 9 49), (.hole 50), (.stayc true 25 5), (.stayc true 25 6), (.incc true 25 6 50), (.stayc true 25 7), (.incc true 25 7 50), (.stayc true 25 8), (.incc true 25 8 50), (.stayc true 25 9), (.incc true 25 9 50), (.incc true 25 10 50), (.hole 52), (.stayc true 26 6), (.incc true 26 6 52), (.stayc true 26 7), (.incc true 26 7 52), (.stayc true 26 8), (.incc true 26 8 52), (.stayc true 26 9), (.incc true 26 9 52), (.stayc true 26 10), (.incc true 26 10 52), (.hole 55), (.stayc true 27 7), (.incc true 27 7 55), (.stayc true 27 8), (.incc true 27 8 55), (.stayc true 27 9), (.incc true 27 9 55), (.stayc true 27 10), (.incc true 27 10 55), (.hole 56), (.stayc true 28 8), (.incc true 28 8 56), (.stayc true 28 9), (.incc true 28 9 56), (.stayc true 28 10), (.incc true 28 10 56), (.hole 59), (.stayc true 29 8), (.stayc true 29 9), (.incc true 29 9 59), (.stayc true 29 10), (.incc true 29 10 59), (.hole 61), (.stayc true 30 9), (.incc true 30 9 61), (.stayc true 30 10), (.incc true 30 10 61), (.hole 62), (.stayc true 31 10), (.incc true 31 10 62), (.capc true), (.choose3 1), (.adj3 1 5 0 0), (.adj3 1 5 1 1), (.adj3 1 5 2 2), (.adj3 1 65 0 0), (.adj3 1 65 1 1)])) else (if page < 97 then (if page < 96 then [(.adj3 1 65 2 2), (.diff3 5 1 65 0), (.diff3 5 1 65 1), (.diff3 5 1 65 2), (.choose3 4), (.adj3 4 8 0 0), (.adj3 4 8 1 1), (.adj3 4 8 2 2), (.adj3 4 12 0 0), (.adj3 4 12 1 1), (.adj3 4 12 2 2), (.diff3 8 4 12 0), (.diff3 8 4 12 1), (.diff3 8 4 12 2), (.choose3 5), (.adj3 5 21 0 0), (.adj3 5 21 1 1), (.adj3 5 21 2 2), (.diff3 1 5 21 0), (.diff3 1 5 21 1), (.diff3 1 5 21 2), (.choose3 8), (.adj3 8 40 0 0), (.adj3 8 40 1 1), (.adj3 8 40 2 2), (.diff3 4 8 40 0), (.diff3 4 8 40 1), (.diff3 4 8 40 2), (.choose3 12), (.adj3 12 76 0 0), (.adj3 12 76 1 1), (.adj3 12 76 2 2), (.diff3 4 12 76 0), (.diff3 4 12 76 1), (.diff3 4 12 76 2), (.choose3 14), (.adj3 14 30 0 0), (.adj3 14 30 1 1), (.adj3 14 30 2 2), (.adj3 14 46 0 0), (.adj3 14 46 1 1), (.adj3 14 46 2 2), (.diff3 30 14 46 0), (.diff3 30 14 46 1), (.diff3 30 14 46 2), (.choose3 15), (.adj3 15 31 0 0), (.adj3 15 31 1 1), (.adj3 15 31 2 2), (.adj3 15 47 0 0), (.adj3 15 47 1 1), (.adj3 15 47 2 2), (.diff3 31 15 47 0), (.diff3 31 15 47 1), (.diff3 31 15 47 2), (.choose3 18), (.adj3 18 22 0 0), (.adj3 18 22 1 1), (.adj3 18 22 2 2), (.adj3 18 26 0 0), (.adj3 18 26 1 1), (.adj3 18 26 2 2), (.diff3 22 18 26 0), (.diff3 22 18 26 1)] else [(.diff3 22 18 26 2), (.choose3 19), (.adj3 19 23 0 0), (.adj3 19 23 1 1), (.adj3 19 23 2 2), (.adj3 19 27 0 0), (.adj3 19 27 1 1), (.adj3 19 27 2 2), (.diff3 23 19 27 0), (.diff3 23 19 27 1), (.diff3 23 19 27 2), (.choose3 21), (.adj3 21 22 0 0), (.adj3 21 22 1 1), (.adj3 21 22 2 2), (.adj3 21 23 0 0), (.adj3 21 23 1 1), (.adj3 21 23 2 2), (.diff3 22 21 5 0), (.diff3 22 21 5 1), (.diff3 22 21 5 2), (.diff3 23 21 5 0), (.diff3 23 21 5 1), (.diff3 23 21 5 2), (.choose3 22), (.diff3 21 22 18 0), (.diff3 21 22 18 1), (.diff3 21 22 18 2), (.choose3 23), (.diff3 21 23 19 0), (.diff3 21 23 19 1), (.diff3 21 23 19 2), (.choose3 26), (.adj3 26 30 0 0), (.adj3 26 30 1 1), (.adj3 26 30 2 2), (.adj3 26 90 0 0), (.adj3 26 90 1 1), (.adj3 26 90 2 2), (.diff3 30 26 90 0), (.diff3 30 26 90 1), (.diff3 30 26 90 2), (.diff3 18 26 90 0), (.diff3 18 26 90 1), (.diff3 18 26 90 2), (.choose3 27), (.adj3 27 31 0 0), (.adj3 27 31 1 1), (.adj3 27 31 2 2), (.adj3 27 91 0 0), (.adj3 27 91 1 1), (.adj3 27 91 2 2), (.diff3 31 27 91 0), (.diff3 31 27 91 1), (.diff3 31 27 91 2), (.diff3 19 27 91 0), (.diff3 19 27 91 1), (.diff3 19 27 91 2), (.choose3 30), (.diff3 26 30 14 0), (.diff3 26 30 14 1), (.diff3 26 30 14 2), (.choose3 31), (.diff3 27 31 15 0)]) else (if page < 98 then [(.diff3 27 31 15 1), (.diff3 27 31 15 2), (.choose3 40), (.adj3 40 56 0 0), (.adj3 40 56 1 1), (.adj3 40 56 2 2), (.diff3 56 40 8 0), (.diff3 56 40 8 1), (.diff3 56 40 8 2), (.choose3 41), (.adj3 41 42 0 0), (.adj3 41 42 1 1), (.adj3 41 42 2 2), (.adj3 41 43 0 0), (.adj3 41 43 1 1), (.adj3 41 43 2 2), (.adj3 41 105 0 0), (.adj3 41 105 1 1), (.adj3 41 105 2 2), (.diff3 42 41 105 0), (.diff3 42 41 105 1), (.diff3 42 41 105 2), (.diff3 43 41 105 0), (.diff3 43 41 105 1), (.diff3 43 41 105 2), (.choose3 42), (.adj3 42 46 0 0), (.adj3 42 46 1 1), (.adj3 42 46 2 2), (.diff3 41 42 46 0), (.diff3 41 42 46 1), (.diff3 41 42 46 2), (.choose3 43), (.adj3 43 47 0 0), (.adj3 43 47 1 1), (.adj3 43 47 2 2), (.diff3 41 43 47 0), (.diff3 41 43 47 1), (.diff3 41 43 47 2), (.choose3 46), (.diff3 42 46 14 0), (.diff3 42 46 14 1), (.diff3 42 46 14 2), (.choose3 47), (.diff3 43 47 15 0), (.diff3 43 47 15 1), (.diff3 43 47 15 2), (.choose3 49), (.adj3 49 50 0 0), (.adj3 49 50 1 1), (.adj3 49 50 2 2), (.adj3 49 51 0 0), (.adj3 49 51 1 1), (.adj3 49 51 2 2), (.adj3 49 113 0 0), (.adj3 49 113 1 1), (.adj3 49 113 2 2), (.diff3 50 49 113 0), (.diff3 50 49 113 1), (.diff3 50 49 113 2), (.diff3 51 49 113 0), (.diff3 51 49 113 1), (.diff3 51 49 113 2), (.choose3 50)] else [(.adj3 50 54 0 0), (.adj3 50 54 1 1), (.adj3 50 54 2 2), (.diff3 49 50 54 0), (.diff3 49 50 54 1), (.diff3 49 50 54 2), (.choose3 51), (.adj3 51 55 0 0), (.adj3 51 55 1 1), (.adj3 51 55 2 2), (.diff3 49 51 55 0), (.diff3 49 51 55 1), (.diff3 49 51 55 2), (.choose3 54), (.adj3 54 56 0 0), (.adj3 54 56 1 1), (.adj3 54 56 2 2), (.diff3 56 54 50 0), (.diff3 56 54 50 1), (.diff3 56 54 50 2), (.choose3 55), (.adj3 55 56 0 0), (.adj3 55 56 1 1), (.adj3 55 56 2 2), (.diff3 56 55 51 0), (.diff3 56 55 51 1), (.diff3 56 55 51 2), (.choose3 56), (.diff3 55 56 40 0), (.diff3 55 56 40 1), (.diff3 55 56 40 2), (.diff3 54 56 40 0), (.diff3 54 56 40 1), (.diff3 54 56 40 2), (.choose3 65), (.adj3 65 66 0 0), (.adj3 65 66 1 1), (.adj3 65 66 2 2), (.adj3 65 67 0 0), (.adj3 65 67 1 1), (.adj3 65 67 2 2), (.diff3 66 65 1 0), (.diff3 66 65 1 1), (.diff3 66 65 1 2), (.diff3 67 65 1 0), (.diff3 67 65 1 1), (.diff3 67 65 1 2), (.choose3 66), (.adj3 66 70 0 0), (.adj3 66 70 1 1), (.adj3 66 70 2 2), (.diff3 65 66 70 0), (.diff3 65 66 70 1), (.diff3 65 66 70 2), (.choose3 67), (.adj3 67 71 0 0), (.adj3 67 71 1 1), (.adj3 67 71 2 2), (.diff3 65 67 71 0), (.diff3 65 67 71 1), (.diff3 65 67 71 2), (.choose3 70), (.adj3 70 102 0 0), (.adj3 70 102 1 1)]))) else (if page < 102 then (if page < 100 then [(.adj3 70 102 2 2), (.diff3 66 70 102 0), (.diff3 66 70 102 1), (.diff3 66 70 102 2), (.choose3 71), (.adj3 71 103 0 0), (.adj3 71 103 1 1), (.adj3 71 103 2 2), (.diff3 67 71 103 0), (.diff3 67 71 103 1), (.diff3 67 71 103 2), (.choose3 76), (.adj3 76 80 0 0), (.adj3 76 80 1 1), (.adj3 76 80 2 2), (.diff3 80 76 12 0), (.diff3 80 76 12 1), (.diff3 80 76 12 2), (.choose3 77), (.adj3 77 93 0 0), (.adj3 77 93 1 1), (.adj3 77 93 2 2), (.adj3 77 109 0 0), (.adj3 77 109 1 1), (.adj3 77 109 2 2), (.diff3 93 77 109 0), (.diff3 93 77 109 1), (.diff3 93 77 109 2), (.choose3 80), (.adj3 80 112 0 0), (.adj3 80 112 1 1), (.adj3 80 112 2 2), (.diff3 76 80 112 0), (.diff3 76 80 112 1), (.diff3 76 80 112 2), (.choose3 90), (.adj3 90 94 0 0), (.adj3 90 94 1 1), (.adj3 90 94 2 2), (.adj3 90 122 0 0), (.adj3 90 122 1 1), (.adj3 90 122 2 2), (.diff3 94 90 26 0), (.diff3 94 90 26 1), (.diff3 94 90 26 2), (.diff3 122 90 26 0), (.diff3 122 90 26 1), (.diff3 122 90 26 2), (.choose3 91), (.adj3 91 95 0 0), (.adj3 91 95 1 1), (.adj3 91 95 2 2), (.adj3 91 123 0 0), (.adj3 91 123 1 1), (.adj3 91 123 2 2), (.diff3 95 91 27 0), (.diff3 95 91 27 1), (.diff3 95 91 27 2), (.diff3 123 91 27 0), (.diff3 123 91 27 1), (.diff3 123 91 27 2), (.choose3 93), (.adj3 93 94 0 0), (.adj3 93 94 1 1)] else (if page < 101 then [(.adj3 93 94 2 2), (.adj3 93 95 0 0), (.adj3 93 95 1 1), (.adj3 93 95 2 2), (.diff3 94 93 77 0), (.diff3 94 93 77 1), (.diff3 94 93 77 2), (.diff3 95 93 77 0), (.diff3 95 93 77 1), (.diff3 95 93 77 2), (.choose3 94), (.diff3 93 94 90 0), (.diff3 93 94 90 1), (.diff3 93 94 90 2), (.choose3 95), (.diff3 93 95 91 0), (.diff3 93 95 91 1), (.diff3 93 95 91 2), (.choose3 102), (.adj3 102 118 0 0), (.adj3 102 118 1 1), (.adj3 102 118 2 2), (.diff3 118 102 70 0), (.diff3 118 102 70 1), (.diff3 118 102 70 2), (.choose3 103), (.adj3 103 119 0 0), (.adj3 103 119 1 1), (.adj3 103 119 2 2), (.diff3 119 103 71 0), (.diff3 119 103 71 1), (.diff3 119 103 71 2), (.choose3 105), (.adj3 105 109 0 0), (.adj3 105 109 1 1), (.adj3 105 109 2 2), (.diff3 109 105 41 0), (.diff3 109 105 41 1), (.diff3 109 105 41 2), (.choose3 109), (.diff3 105 109 77 0), (.diff3 105 109 77 1), (.diff3 105 109 77 2), (.choose3 112), (.adj3 112 128 0 0), (.adj3 112 128 1 1), (.adj3 112 128 2 2), (.diff3 128 112 80 0), (.diff3 128 112 80 1), (.diff3 128 112 80 2), (.choose3 113), (.adj3 113 117 0 0), (.adj3 113 117 1 1), (.adj3 113 117 2 2), (.diff3 117 113 49 0), (.diff3 117 113 49 1), (.diff3 117 113 49 2), (.choose3 117), (.adj3 117 118 0 0), (.adj3 117 118 1 1), (.adj3 117 118 2 2), (.adj3 117 119 0 0), (.adj3 117 119 1 1), (.adj3 117 119 2 2)] else [(.diff3 118 117 113 0), (.diff3 118 117 113 1), (.diff3 118 117 113 2), (.diff3 119 117 113 0), (.diff3 119 117 113 2), (.choose3 118), (.diff3 117 118 102 0), (.diff3 117 118 102 1), (.diff3 117 118 102 2), (.choose3 119), (.diff3 117 119 103 0), (.diff3 117 119 103 2), (.choose3 122), (.adj3 122 126 0 0), (.adj3 122 126 1 1), (.adj3 122 126 2 2), (.diff3 126 122 90 0), (.diff3 126 122 90 1), (.diff3 126 122 90 2), (.choose3 123), (.adj3 123 127 0 0), (.adj3 123 127 1 1), (.adj3 123 127 2 2), (.diff3 127 123 91 0), (.diff3 127 123 91 1), (.diff3 127 123 91 2), (.choose3 126), (.adj3 126 128 0 0), (.adj3 126 128 1 1), (.adj3 126 128 2 2), (.diff3 128 126 122 0), (.diff3 128 126 122 1), (.diff3 128 126 122 2), (.choose3 127), (.adj3 127 128 0 0), (.adj3 127 128 1 1), (.adj3 127 128 2 2), (.diff3 128 127 123 0), (.diff3 128 127 123 1), (.diff3 128 127 123 2), (.choose3 128), (.diff3 127 128 112 0), (.diff3 127 128 112 1), (.diff3 127 128 112 2), (.diff3 126 128 112 0), (.diff3 126 128 112 1), (.diff3 126 128 112 2), (.choose5 98), (.adj5 98 100 0 0), (.adj5 98 100 0 2), (.adj5 98 100 0 3), (.adj5 98 100 1 1), (.adj5 98 100 1 3), (.adj5 98 100 1 4), (.adj5 98 100 2 0), (.adj5 98 100 2 2), (.adj5 98 100 2 4), (.adj5 98 100 3 0), (.adj5 98 100 3 1), (.adj5 98 100 3 3), (.adj5 98 100 4 1), (.adj5 98 100 4 2), (.adj5 98 100 4 4), (.adj5 98 102 0 0)])) else (if page < 104 then (if page < 103 then [(.adj5 98 102 0 2), (.adj5 98 102 0 3), (.adj5 98 102 1 3), (.adj5 98 102 1 4), (.adj5 98 102 2 0), (.adj5 98 102 2 2), (.adj5 98 102 2 4), (.adj5 98 102 3 0), (.adj5 98 102 3 1), (.adj5 98 102 3 3), (.adj5 98 102 4 1), (.adj5 98 102 4 2), (.adj5 98 102 4 4), (.diff5 100 98 102 0), (.diff5 100 98 102 1), (.diff5 100 98 102 2), (.diff5 100 98 102 3), (.diff5 100 98 102 4), (.choose5 99), (.adj5 99 100 0 0), (.adj5 99 100 0 2), (.adj5 99 100 0 3), (.adj5 99 100 1 1), (.adj5 99 100 1 3), (.adj5 99 100 1 4), (.adj5 99 100 2 0), (.adj5 99 100 2 2), (.adj5 99 100 2 4), (.adj5 99 100 3 0), (.adj5 99 100 3 1), (.adj5 99 100 3 3), (.adj5 99 100 4 1), (.adj5 99 100 4 2), (.adj5 99 100 4 4), (.adj5 99 103 0 0), (.adj5 99 103 0 2), (.adj5 99 103 0 3), (.adj5 99 103 1 1), (.adj5 99 103 1 3), (.adj5 99 103 1 4), (.adj5 99 103 2 0), (.adj5 99 103 2 2), (.adj5 99 103 2 4), (.adj5 99 103 3 0), (.adj5 99 103 3 1), (.adj5 99 103 3 3), (.adj5 99 103 4 1), (.adj5 99 103 4 2), (.adj5 99 103 4 4), (.diff5 100 99 103 0), (.diff5 100 99 103 1), (.diff5 100 99 103 2), (.diff5 100 99 103 3), (.diff5 100 99 103 4), (.choose5 100), (.adj5 100 116 0 0), (.adj5 100 116 0 2), (.adj5 100 116 0 3), (.adj5 100 116 1 1), (.adj5 100 116 1 3), (.adj5 100 116 1 4), (.adj5 100 116 2 0), (.adj5 100 116 2 2), (.adj5 100 116 2 4)] else [(.adj5 100 116 3 0), (.adj5 100 116 3 1), (.adj5 100 116 3 3), (.adj5 100 116 4 1), (.adj5 100 116 4 2), (.adj5 100 116 4 4), (.diff5 99 100 116 0), (.diff5 99 100 116 1), (.diff5 99 100 116 2), (.diff5 99 100 116 3), (.diff5 99 100 116 4), (.diff5 98 100 116 0), (.diff5 98 100 116 1), (.diff5 98 100 116 2), (.diff5 98 100 116 3), (.diff5 98 100 116 4), (.choose5 102), (.adj5 102 110 0 0), (.adj5 102 110 0 2), (.adj5 102 110 0 3), (.adj5 102 110 1 1), (.adj5 102 110 1 3), (.adj5 102 110 1 4), (.adj5 102 110 2 0), (.adj5 102 110 2 2), (.adj5 102 110 2 4), (.adj5 102 110 3 0), (.adj5 102 110 3 1), (.adj5 102 110 3 3), (.adj5 102 110 4 1), (.adj5 102 110 4 2), (.diff5 98 102 110 1), (.diff5 98 102 110 2), (.diff5 98 102 110 3), (.diff5 98 102 110 4), (.choose5 103), (.adj5 103 111 0 0), (.adj5 103 111 0 2), (.adj5 103 111 0 3), (.adj5 103 111 1 1), (.adj5 103 111 1 3), (.adj5 103 111 1 4), (.adj5 103 111 2 0), (.adj5 103 111 2 2), (.adj5 103 111 2 4), (.adj5 103 111 3 0), (.adj5 103 111 3 1), (.adj5 103 111 3 3), (.adj5 103 111 4 1), (.adj5 103 111 4 2), (.adj5 103 111 4 4), (.diff5 99 103 111 0), (.diff5 99 103 111 1), (.diff5 99 103 111 2), (.diff5 99 103 111 3), (.diff5 99 103 111 4), (.choose5 110), (.adj5 110 126 0 0), (.adj5 110 126 0 2), (.adj5 110 126 0 3), (.adj5 110 126 1 1), (.adj5 110 126 1 3), (.adj5 110 126 1 4), (.adj5 110 126 2 0)]) else (if page < 105 then [(.adj5 110 126 2 4), (.adj5 110 126 3 0), (.adj5 110 126 3 1), (.adj5 110 126 3 3), (.adj5 110 126 4 1), (.adj5 110 126 4 2), (.adj5 110 126 4 4), (.diff5 102 110 126 0), (.diff5 102 110 126 1), (.diff5 102 110 126 2), (.diff5 102 110 126 4), (.choose5 111), (.adj5 111 127 0 0), (.adj5 111 127 0 2), (.adj5 111 127 0 3), (.adj5 111 127 1 1), (.adj5 111 127 1 3), (.adj5 111 127 1 4), (.adj5 111 127 2 0), (.adj5 111 127 2 2), (.adj5 111 127 2 4), (.adj5 111 127 3 0), (.adj5 111 127 3 1), (.adj5 111 127 3 3), (.adj5 111 127 4 1), (.adj5 111 127 4 2), (.adj5 111 127 4 4), (.diff5 103 111 127 0), (.diff5 103 111 127 1), (.diff5 103 111 127 2), (.diff5 103 111 127 3), (.diff5 103 111 127 4), (.choose5 116), (.adj5 116 124 0 0), (.adj5 116 124 0 2), (.adj5 116 124 0 3), (.adj5 116 124 1 1), (.adj5 116 124 1 3), (.adj5 116 124 1 4), (.adj5 116 124 2 0), (.adj5 116 124 2 2), (.adj5 116 124 2 4), (.adj5 116 124 3 0), (.adj5 116 124 3 1), (.adj5 116 124 3 3), (.adj5 116 124 4 1), (.adj5 116 124 4 2), (.adj5 116 124 4 4), (.diff5 124 116 100 0), (.diff5 124 116 100 1), (.diff5 124 116 100 2), (.diff5 124 116 100 3), (.diff5 124 116 100 4), (.choose5 124), (.adj5 124 128 0 0), (.adj5 124 128 0 2), (.adj5 124 128 0 3), (.adj5 124 128 1 1), (.adj5 124 128 1 3), (.adj5 124 128 1 4), (.adj5 124 128 2 0), (.adj5 124 128 2 2), (.adj5 124 128 2 4), (.adj5 124 128 3 0)] else [(.adj5 124 128 3 1), (.adj5 124 128 3 3), (.adj5 124 128 4 1), (.adj5 124 128 4 2), (.adj5 124 128 4 4), (.diff5 128 124 116 0), (.diff5 128 124 116 1), (.diff5 128 124 116 2), (.diff5 128 124 116 3), (.diff5 128 124 116 4), (.choose5 126), (.adj5 126 128 0 0), (.adj5 126 128 0 2), (.adj5 126 128 0 3), (.adj5 126 128 1 1), (.adj5 126 128 1 3), (.adj5 126 128 1 4), (.adj5 126 128 2 0), (.adj5 126 128 2 2), (.adj5 126 128 2 4), (.adj5 126 128 3 0), (.adj5 126 128 3 1), (.adj5 126 128 3 3), (.adj5 126 128 4 1), (.adj5 126 128 4 2), (.adj5 126 128 4 4), (.diff5 128 126 110 0), (.diff5 128 126 110 1), (.diff5 128 126 110 2), (.diff5 128 126 110 3), (.diff5 128 126 110 4), (.choose5 127), (.adj5 127 128 0 0), (.adj5 127 128 0 2), (.adj5 127 128 0 3), (.adj5 127 128 1 1), (.adj5 127 128 1 3), (.adj5 127 128 1 4), (.adj5 127 128 2 0), (.adj5 127 128 2 2), (.adj5 127 128 2 4), (.adj5 127 128 3 0), (.adj5 127 128 3 1), (.adj5 127 128 3 3), (.adj5 127 128 4 1), (.adj5 127 128 4 2), (.adj5 127 128 4 4), (.diff5 128 127 111 0), (.diff5 128 127 111 1), (.diff5 128 127 111 2), (.diff5 128 127 111 3), (.diff5 128 127 111 4), (.choose5 128), (.diff5 127 128 124 0), (.diff5 127 128 124 1), (.diff5 127 128 124 2), (.diff5 127 128 124 3), (.diff5 127 128 124 4), (.diff5 126 128 124 0), (.diff5 126 128 124 1), (.diff5 126 128 124 2), (.diff5 126 128 124 3), (.diff5 126 128 124 4)])))))))
def row (i : Nat) : Rule :=
  if i=0 then (.pin 0 0) else if i=1 then (.pin 0 1) else
    (rowsPage ((i-2)/64))[(i-2)%64]?.getD (.pin 0 0)
def validRow (i : Nat) : Prop :=
  (row i).good [0,40,48,11] [0,40,48,11] [0,40,48] [(13,14),(13,24),(13,31),(13,33),(19,24),(19,25),(19,33),(19,35),(19,59),(21,24),(21,31),(21,33),(25,26),(25,33),(28,31),(31,33),(33,34),(33,38)] 2 [] ∧
  (row i).val [0,40,48,11] &&& 3 = 0 ∧
  (row i).val [0,40,48,11] = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked0 : ∀ j : Fin 2, validRow (0+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked1 : ∀ j : Fin 64, validRow (2+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked2 : ∀ j : Fin 64, validRow (66+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked3 : ∀ j : Fin 64, validRow (130+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked4 : ∀ j : Fin 64, validRow (194+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked5 : ∀ j : Fin 64, validRow (258+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked6 : ∀ j : Fin 64, validRow (322+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked7 : ∀ j : Fin 64, validRow (386+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked8 : ∀ j : Fin 64, validRow (450+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked9 : ∀ j : Fin 64, validRow (514+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked10 : ∀ j : Fin 64, validRow (578+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked11 : ∀ j : Fin 64, validRow (642+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked12 : ∀ j : Fin 64, validRow (706+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked13 : ∀ j : Fin 64, validRow (770+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked14 : ∀ j : Fin 64, validRow (834+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked15 : ∀ j : Fin 64, validRow (898+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked16 : ∀ j : Fin 64, validRow (962+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked17 : ∀ j : Fin 64, validRow (1026+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked18 : ∀ j : Fin 64, validRow (1090+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked19 : ∀ j : Fin 64, validRow (1154+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked20 : ∀ j : Fin 64, validRow (1218+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked21 : ∀ j : Fin 64, validRow (1282+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked22 : ∀ j : Fin 64, validRow (1346+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked23 : ∀ j : Fin 64, validRow (1410+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked24 : ∀ j : Fin 64, validRow (1474+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked25 : ∀ j : Fin 64, validRow (1538+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked26 : ∀ j : Fin 64, validRow (1602+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked27 : ∀ j : Fin 64, validRow (1666+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked28 : ∀ j : Fin 64, validRow (1730+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked29 : ∀ j : Fin 64, validRow (1794+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked30 : ∀ j : Fin 64, validRow (1858+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked31 : ∀ j : Fin 64, validRow (1922+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked32 : ∀ j : Fin 64, validRow (1986+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked33 : ∀ j : Fin 64, validRow (2050+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked34 : ∀ j : Fin 64, validRow (2114+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked35 : ∀ j : Fin 64, validRow (2178+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked36 : ∀ j : Fin 64, validRow (2242+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked37 : ∀ j : Fin 64, validRow (2306+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked38 : ∀ j : Fin 64, validRow (2370+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked39 : ∀ j : Fin 64, validRow (2434+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked40 : ∀ j : Fin 64, validRow (2498+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked41 : ∀ j : Fin 64, validRow (2562+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked42 : ∀ j : Fin 64, validRow (2626+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked43 : ∀ j : Fin 64, validRow (2690+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked44 : ∀ j : Fin 64, validRow (2754+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked45 : ∀ j : Fin 64, validRow (2818+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked46 : ∀ j : Fin 64, validRow (2882+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked47 : ∀ j : Fin 64, validRow (2946+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked48 : ∀ j : Fin 64, validRow (3010+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked49 : ∀ j : Fin 64, validRow (3074+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked50 : ∀ j : Fin 64, validRow (3138+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked51 : ∀ j : Fin 64, validRow (3202+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked52 : ∀ j : Fin 64, validRow (3266+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked53 : ∀ j : Fin 64, validRow (3330+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked54 : ∀ j : Fin 64, validRow (3394+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked55 : ∀ j : Fin 64, validRow (3458+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked56 : ∀ j : Fin 64, validRow (3522+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked57 : ∀ j : Fin 64, validRow (3586+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked58 : ∀ j : Fin 64, validRow (3650+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked59 : ∀ j : Fin 64, validRow (3714+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked60 : ∀ j : Fin 64, validRow (3778+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked61 : ∀ j : Fin 64, validRow (3842+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked62 : ∀ j : Fin 64, validRow (3906+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked63 : ∀ j : Fin 64, validRow (3970+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked64 : ∀ j : Fin 64, validRow (4034+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked65 : ∀ j : Fin 64, validRow (4098+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked66 : ∀ j : Fin 64, validRow (4162+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked67 : ∀ j : Fin 64, validRow (4226+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked68 : ∀ j : Fin 64, validRow (4290+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked69 : ∀ j : Fin 64, validRow (4354+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked70 : ∀ j : Fin 64, validRow (4418+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked71 : ∀ j : Fin 64, validRow (4482+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked72 : ∀ j : Fin 64, validRow (4546+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked73 : ∀ j : Fin 64, validRow (4610+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked74 : ∀ j : Fin 64, validRow (4674+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked75 : ∀ j : Fin 64, validRow (4738+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked76 : ∀ j : Fin 64, validRow (4802+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked77 : ∀ j : Fin 64, validRow (4866+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked78 : ∀ j : Fin 64, validRow (4930+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked79 : ∀ j : Fin 64, validRow (4994+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked80 : ∀ j : Fin 64, validRow (5058+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked81 : ∀ j : Fin 64, validRow (5122+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked82 : ∀ j : Fin 64, validRow (5186+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked83 : ∀ j : Fin 64, validRow (5250+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked84 : ∀ j : Fin 64, validRow (5314+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked85 : ∀ j : Fin 64, validRow (5378+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked86 : ∀ j : Fin 64, validRow (5442+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked87 : ∀ j : Fin 64, validRow (5506+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked88 : ∀ j : Fin 64, validRow (5570+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked89 : ∀ j : Fin 64, validRow (5634+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked90 : ∀ j : Fin 64, validRow (5698+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked91 : ∀ j : Fin 64, validRow (5762+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked92 : ∀ j : Fin 64, validRow (5826+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked93 : ∀ j : Fin 64, validRow (5890+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked94 : ∀ j : Fin 64, validRow (5954+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked95 : ∀ j : Fin 64, validRow (6018+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked96 : ∀ j : Fin 64, validRow (6082+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked97 : ∀ j : Fin 64, validRow (6146+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked98 : ∀ j : Fin 64, validRow (6210+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked99 : ∀ j : Fin 64, validRow (6274+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked100 : ∀ j : Fin 64, validRow (6338+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked101 : ∀ j : Fin 64, validRow (6402+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked102 : ∀ j : Fin 64, validRow (6466+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked103 : ∀ j : Fin 64, validRow (6530+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked104 : ∀ j : Fin 64, validRow (6594+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked105 : ∀ j : Fin 64, validRow (6658+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked106 : ∀ j : Fin 63, validRow (6722+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

theorem checked (i : Nat) (hi : i<6785) : validRow i := by
  by_cases h0_107 : i<3330
  · by_cases h0_53 : i<1602
    · by_cases h0_26 : i<770
      · by_cases h0_13 : i<322
        · by_cases h0_6 : i<130
          · by_cases h0_3 : i<2
            · have h := checked0 ⟨i-0,by omega⟩
              have e : 0+(i-0)=i := by omega
              simpa only [e] using h
            · by_cases h1_3 : i<66
              · have h := checked1 ⟨i-2,by omega⟩
                have e : 2+(i-2)=i := by omega
                simpa only [e] using h
              · have h := checked2 ⟨i-66,by omega⟩
                have e : 66+(i-66)=i := by omega
                simpa only [e] using h
          · by_cases h3_6 : i<194
            · have h := checked3 ⟨i-130,by omega⟩
              have e : 130+(i-130)=i := by omega
              simpa only [e] using h
            · by_cases h4_6 : i<258
              · have h := checked4 ⟨i-194,by omega⟩
                have e : 194+(i-194)=i := by omega
                simpa only [e] using h
              · have h := checked5 ⟨i-258,by omega⟩
                have e : 258+(i-258)=i := by omega
                simpa only [e] using h
        · by_cases h6_13 : i<514
          · by_cases h6_9 : i<386
            · have h := checked6 ⟨i-322,by omega⟩
              have e : 322+(i-322)=i := by omega
              simpa only [e] using h
            · by_cases h7_9 : i<450
              · have h := checked7 ⟨i-386,by omega⟩
                have e : 386+(i-386)=i := by omega
                simpa only [e] using h
              · have h := checked8 ⟨i-450,by omega⟩
                have e : 450+(i-450)=i := by omega
                simpa only [e] using h
          · by_cases h9_13 : i<642
            · by_cases h9_11 : i<578
              · have h := checked9 ⟨i-514,by omega⟩
                have e : 514+(i-514)=i := by omega
                simpa only [e] using h
              · have h := checked10 ⟨i-578,by omega⟩
                have e : 578+(i-578)=i := by omega
                simpa only [e] using h
            · by_cases h11_13 : i<706
              · have h := checked11 ⟨i-642,by omega⟩
                have e : 642+(i-642)=i := by omega
                simpa only [e] using h
              · have h := checked12 ⟨i-706,by omega⟩
                have e : 706+(i-706)=i := by omega
                simpa only [e] using h
      · by_cases h13_26 : i<1154
        · by_cases h13_19 : i<962
          · by_cases h13_16 : i<834
            · have h := checked13 ⟨i-770,by omega⟩
              have e : 770+(i-770)=i := by omega
              simpa only [e] using h
            · by_cases h14_16 : i<898
              · have h := checked14 ⟨i-834,by omega⟩
                have e : 834+(i-834)=i := by omega
                simpa only [e] using h
              · have h := checked15 ⟨i-898,by omega⟩
                have e : 898+(i-898)=i := by omega
                simpa only [e] using h
          · by_cases h16_19 : i<1026
            · have h := checked16 ⟨i-962,by omega⟩
              have e : 962+(i-962)=i := by omega
              simpa only [e] using h
            · by_cases h17_19 : i<1090
              · have h := checked17 ⟨i-1026,by omega⟩
                have e : 1026+(i-1026)=i := by omega
                simpa only [e] using h
              · have h := checked18 ⟨i-1090,by omega⟩
                have e : 1090+(i-1090)=i := by omega
                simpa only [e] using h
        · by_cases h19_26 : i<1346
          · by_cases h19_22 : i<1218
            · have h := checked19 ⟨i-1154,by omega⟩
              have e : 1154+(i-1154)=i := by omega
              simpa only [e] using h
            · by_cases h20_22 : i<1282
              · have h := checked20 ⟨i-1218,by omega⟩
                have e : 1218+(i-1218)=i := by omega
                simpa only [e] using h
              · have h := checked21 ⟨i-1282,by omega⟩
                have e : 1282+(i-1282)=i := by omega
                simpa only [e] using h
          · by_cases h22_26 : i<1474
            · by_cases h22_24 : i<1410
              · have h := checked22 ⟨i-1346,by omega⟩
                have e : 1346+(i-1346)=i := by omega
                simpa only [e] using h
              · have h := checked23 ⟨i-1410,by omega⟩
                have e : 1410+(i-1410)=i := by omega
                simpa only [e] using h
            · by_cases h24_26 : i<1538
              · have h := checked24 ⟨i-1474,by omega⟩
                have e : 1474+(i-1474)=i := by omega
                simpa only [e] using h
              · have h := checked25 ⟨i-1538,by omega⟩
                have e : 1538+(i-1538)=i := by omega
                simpa only [e] using h
    · by_cases h26_53 : i<2434
      · by_cases h26_39 : i<1986
        · by_cases h26_32 : i<1794
          · by_cases h26_29 : i<1666
            · have h := checked26 ⟨i-1602,by omega⟩
              have e : 1602+(i-1602)=i := by omega
              simpa only [e] using h
            · by_cases h27_29 : i<1730
              · have h := checked27 ⟨i-1666,by omega⟩
                have e : 1666+(i-1666)=i := by omega
                simpa only [e] using h
              · have h := checked28 ⟨i-1730,by omega⟩
                have e : 1730+(i-1730)=i := by omega
                simpa only [e] using h
          · by_cases h29_32 : i<1858
            · have h := checked29 ⟨i-1794,by omega⟩
              have e : 1794+(i-1794)=i := by omega
              simpa only [e] using h
            · by_cases h30_32 : i<1922
              · have h := checked30 ⟨i-1858,by omega⟩
                have e : 1858+(i-1858)=i := by omega
                simpa only [e] using h
              · have h := checked31 ⟨i-1922,by omega⟩
                have e : 1922+(i-1922)=i := by omega
                simpa only [e] using h
        · by_cases h32_39 : i<2178
          · by_cases h32_35 : i<2050
            · have h := checked32 ⟨i-1986,by omega⟩
              have e : 1986+(i-1986)=i := by omega
              simpa only [e] using h
            · by_cases h33_35 : i<2114
              · have h := checked33 ⟨i-2050,by omega⟩
                have e : 2050+(i-2050)=i := by omega
                simpa only [e] using h
              · have h := checked34 ⟨i-2114,by omega⟩
                have e : 2114+(i-2114)=i := by omega
                simpa only [e] using h
          · by_cases h35_39 : i<2306
            · by_cases h35_37 : i<2242
              · have h := checked35 ⟨i-2178,by omega⟩
                have e : 2178+(i-2178)=i := by omega
                simpa only [e] using h
              · have h := checked36 ⟨i-2242,by omega⟩
                have e : 2242+(i-2242)=i := by omega
                simpa only [e] using h
            · by_cases h37_39 : i<2370
              · have h := checked37 ⟨i-2306,by omega⟩
                have e : 2306+(i-2306)=i := by omega
                simpa only [e] using h
              · have h := checked38 ⟨i-2370,by omega⟩
                have e : 2370+(i-2370)=i := by omega
                simpa only [e] using h
      · by_cases h39_53 : i<2882
        · by_cases h39_46 : i<2626
          · by_cases h39_42 : i<2498
            · have h := checked39 ⟨i-2434,by omega⟩
              have e : 2434+(i-2434)=i := by omega
              simpa only [e] using h
            · by_cases h40_42 : i<2562
              · have h := checked40 ⟨i-2498,by omega⟩
                have e : 2498+(i-2498)=i := by omega
                simpa only [e] using h
              · have h := checked41 ⟨i-2562,by omega⟩
                have e : 2562+(i-2562)=i := by omega
                simpa only [e] using h
          · by_cases h42_46 : i<2754
            · by_cases h42_44 : i<2690
              · have h := checked42 ⟨i-2626,by omega⟩
                have e : 2626+(i-2626)=i := by omega
                simpa only [e] using h
              · have h := checked43 ⟨i-2690,by omega⟩
                have e : 2690+(i-2690)=i := by omega
                simpa only [e] using h
            · by_cases h44_46 : i<2818
              · have h := checked44 ⟨i-2754,by omega⟩
                have e : 2754+(i-2754)=i := by omega
                simpa only [e] using h
              · have h := checked45 ⟨i-2818,by omega⟩
                have e : 2818+(i-2818)=i := by omega
                simpa only [e] using h
        · by_cases h46_53 : i<3074
          · by_cases h46_49 : i<2946
            · have h := checked46 ⟨i-2882,by omega⟩
              have e : 2882+(i-2882)=i := by omega
              simpa only [e] using h
            · by_cases h47_49 : i<3010
              · have h := checked47 ⟨i-2946,by omega⟩
                have e : 2946+(i-2946)=i := by omega
                simpa only [e] using h
              · have h := checked48 ⟨i-3010,by omega⟩
                have e : 3010+(i-3010)=i := by omega
                simpa only [e] using h
          · by_cases h49_53 : i<3202
            · by_cases h49_51 : i<3138
              · have h := checked49 ⟨i-3074,by omega⟩
                have e : 3074+(i-3074)=i := by omega
                simpa only [e] using h
              · have h := checked50 ⟨i-3138,by omega⟩
                have e : 3138+(i-3138)=i := by omega
                simpa only [e] using h
            · by_cases h51_53 : i<3266
              · have h := checked51 ⟨i-3202,by omega⟩
                have e : 3202+(i-3202)=i := by omega
                simpa only [e] using h
              · have h := checked52 ⟨i-3266,by omega⟩
                have e : 3266+(i-3266)=i := by omega
                simpa only [e] using h
  · by_cases h53_107 : i<5058
    · by_cases h53_80 : i<4162
      · by_cases h53_66 : i<3714
        · by_cases h53_59 : i<3522
          · by_cases h53_56 : i<3394
            · have h := checked53 ⟨i-3330,by omega⟩
              have e : 3330+(i-3330)=i := by omega
              simpa only [e] using h
            · by_cases h54_56 : i<3458
              · have h := checked54 ⟨i-3394,by omega⟩
                have e : 3394+(i-3394)=i := by omega
                simpa only [e] using h
              · have h := checked55 ⟨i-3458,by omega⟩
                have e : 3458+(i-3458)=i := by omega
                simpa only [e] using h
          · by_cases h56_59 : i<3586
            · have h := checked56 ⟨i-3522,by omega⟩
              have e : 3522+(i-3522)=i := by omega
              simpa only [e] using h
            · by_cases h57_59 : i<3650
              · have h := checked57 ⟨i-3586,by omega⟩
                have e : 3586+(i-3586)=i := by omega
                simpa only [e] using h
              · have h := checked58 ⟨i-3650,by omega⟩
                have e : 3650+(i-3650)=i := by omega
                simpa only [e] using h
        · by_cases h59_66 : i<3906
          · by_cases h59_62 : i<3778
            · have h := checked59 ⟨i-3714,by omega⟩
              have e : 3714+(i-3714)=i := by omega
              simpa only [e] using h
            · by_cases h60_62 : i<3842
              · have h := checked60 ⟨i-3778,by omega⟩
                have e : 3778+(i-3778)=i := by omega
                simpa only [e] using h
              · have h := checked61 ⟨i-3842,by omega⟩
                have e : 3842+(i-3842)=i := by omega
                simpa only [e] using h
          · by_cases h62_66 : i<4034
            · by_cases h62_64 : i<3970
              · have h := checked62 ⟨i-3906,by omega⟩
                have e : 3906+(i-3906)=i := by omega
                simpa only [e] using h
              · have h := checked63 ⟨i-3970,by omega⟩
                have e : 3970+(i-3970)=i := by omega
                simpa only [e] using h
            · by_cases h64_66 : i<4098
              · have h := checked64 ⟨i-4034,by omega⟩
                have e : 4034+(i-4034)=i := by omega
                simpa only [e] using h
              · have h := checked65 ⟨i-4098,by omega⟩
                have e : 4098+(i-4098)=i := by omega
                simpa only [e] using h
      · by_cases h66_80 : i<4610
        · by_cases h66_73 : i<4354
          · by_cases h66_69 : i<4226
            · have h := checked66 ⟨i-4162,by omega⟩
              have e : 4162+(i-4162)=i := by omega
              simpa only [e] using h
            · by_cases h67_69 : i<4290
              · have h := checked67 ⟨i-4226,by omega⟩
                have e : 4226+(i-4226)=i := by omega
                simpa only [e] using h
              · have h := checked68 ⟨i-4290,by omega⟩
                have e : 4290+(i-4290)=i := by omega
                simpa only [e] using h
          · by_cases h69_73 : i<4482
            · by_cases h69_71 : i<4418
              · have h := checked69 ⟨i-4354,by omega⟩
                have e : 4354+(i-4354)=i := by omega
                simpa only [e] using h
              · have h := checked70 ⟨i-4418,by omega⟩
                have e : 4418+(i-4418)=i := by omega
                simpa only [e] using h
            · by_cases h71_73 : i<4546
              · have h := checked71 ⟨i-4482,by omega⟩
                have e : 4482+(i-4482)=i := by omega
                simpa only [e] using h
              · have h := checked72 ⟨i-4546,by omega⟩
                have e : 4546+(i-4546)=i := by omega
                simpa only [e] using h
        · by_cases h73_80 : i<4802
          · by_cases h73_76 : i<4674
            · have h := checked73 ⟨i-4610,by omega⟩
              have e : 4610+(i-4610)=i := by omega
              simpa only [e] using h
            · by_cases h74_76 : i<4738
              · have h := checked74 ⟨i-4674,by omega⟩
                have e : 4674+(i-4674)=i := by omega
                simpa only [e] using h
              · have h := checked75 ⟨i-4738,by omega⟩
                have e : 4738+(i-4738)=i := by omega
                simpa only [e] using h
          · by_cases h76_80 : i<4930
            · by_cases h76_78 : i<4866
              · have h := checked76 ⟨i-4802,by omega⟩
                have e : 4802+(i-4802)=i := by omega
                simpa only [e] using h
              · have h := checked77 ⟨i-4866,by omega⟩
                have e : 4866+(i-4866)=i := by omega
                simpa only [e] using h
            · by_cases h78_80 : i<4994
              · have h := checked78 ⟨i-4930,by omega⟩
                have e : 4930+(i-4930)=i := by omega
                simpa only [e] using h
              · have h := checked79 ⟨i-4994,by omega⟩
                have e : 4994+(i-4994)=i := by omega
                simpa only [e] using h
    · by_cases h80_107 : i<5890
      · by_cases h80_93 : i<5442
        · by_cases h80_86 : i<5250
          · by_cases h80_83 : i<5122
            · have h := checked80 ⟨i-5058,by omega⟩
              have e : 5058+(i-5058)=i := by omega
              simpa only [e] using h
            · by_cases h81_83 : i<5186
              · have h := checked81 ⟨i-5122,by omega⟩
                have e : 5122+(i-5122)=i := by omega
                simpa only [e] using h
              · have h := checked82 ⟨i-5186,by omega⟩
                have e : 5186+(i-5186)=i := by omega
                simpa only [e] using h
          · by_cases h83_86 : i<5314
            · have h := checked83 ⟨i-5250,by omega⟩
              have e : 5250+(i-5250)=i := by omega
              simpa only [e] using h
            · by_cases h84_86 : i<5378
              · have h := checked84 ⟨i-5314,by omega⟩
                have e : 5314+(i-5314)=i := by omega
                simpa only [e] using h
              · have h := checked85 ⟨i-5378,by omega⟩
                have e : 5378+(i-5378)=i := by omega
                simpa only [e] using h
        · by_cases h86_93 : i<5634
          · by_cases h86_89 : i<5506
            · have h := checked86 ⟨i-5442,by omega⟩
              have e : 5442+(i-5442)=i := by omega
              simpa only [e] using h
            · by_cases h87_89 : i<5570
              · have h := checked87 ⟨i-5506,by omega⟩
                have e : 5506+(i-5506)=i := by omega
                simpa only [e] using h
              · have h := checked88 ⟨i-5570,by omega⟩
                have e : 5570+(i-5570)=i := by omega
                simpa only [e] using h
          · by_cases h89_93 : i<5762
            · by_cases h89_91 : i<5698
              · have h := checked89 ⟨i-5634,by omega⟩
                have e : 5634+(i-5634)=i := by omega
                simpa only [e] using h
              · have h := checked90 ⟨i-5698,by omega⟩
                have e : 5698+(i-5698)=i := by omega
                simpa only [e] using h
            · by_cases h91_93 : i<5826
              · have h := checked91 ⟨i-5762,by omega⟩
                have e : 5762+(i-5762)=i := by omega
                simpa only [e] using h
              · have h := checked92 ⟨i-5826,by omega⟩
                have e : 5826+(i-5826)=i := by omega
                simpa only [e] using h
      · by_cases h93_107 : i<6338
        · by_cases h93_100 : i<6082
          · by_cases h93_96 : i<5954
            · have h := checked93 ⟨i-5890,by omega⟩
              have e : 5890+(i-5890)=i := by omega
              simpa only [e] using h
            · by_cases h94_96 : i<6018
              · have h := checked94 ⟨i-5954,by omega⟩
                have e : 5954+(i-5954)=i := by omega
                simpa only [e] using h
              · have h := checked95 ⟨i-6018,by omega⟩
                have e : 6018+(i-6018)=i := by omega
                simpa only [e] using h
          · by_cases h96_100 : i<6210
            · by_cases h96_98 : i<6146
              · have h := checked96 ⟨i-6082,by omega⟩
                have e : 6082+(i-6082)=i := by omega
                simpa only [e] using h
              · have h := checked97 ⟨i-6146,by omega⟩
                have e : 6146+(i-6146)=i := by omega
                simpa only [e] using h
            · by_cases h98_100 : i<6274
              · have h := checked98 ⟨i-6210,by omega⟩
                have e : 6210+(i-6210)=i := by omega
                simpa only [e] using h
              · have h := checked99 ⟨i-6274,by omega⟩
                have e : 6274+(i-6274)=i := by omega
                simpa only [e] using h
        · by_cases h100_107 : i<6530
          · by_cases h100_103 : i<6402
            · have h := checked100 ⟨i-6338,by omega⟩
              have e : 6338+(i-6338)=i := by omega
              simpa only [e] using h
            · by_cases h101_103 : i<6466
              · have h := checked101 ⟨i-6402,by omega⟩
                have e : 6402+(i-6402)=i := by omega
                simpa only [e] using h
              · have h := checked102 ⟨i-6466,by omega⟩
                have e : 6466+(i-6466)=i := by omega
                simpa only [e] using h
          · by_cases h103_107 : i<6658
            · by_cases h103_105 : i<6594
              · have h := checked103 ⟨i-6530,by omega⟩
                have e : 6530+(i-6530)=i := by omega
                simpa only [e] using h
              · have h := checked104 ⟨i-6594,by omega⟩
                have e : 6594+(i-6594)=i := by omega
                simpa only [e] using h
            · by_cases h105_107 : i<6722
              · have h := checked105 ⟨i-6658,by omega⟩
                have e : 6658+(i-6658)=i := by omega
                simpa only [e] using h
              · have h := checked106 ⟨i-6722,by omega⟩
                have e : 6722+(i-6722)=i := by omega
                simpa only [e] using h

end G11PhysicalProvider

namespace G25SupportEq
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack TriangleSeed
set_option maxRecDepth 12000 in
theorem supportMultFin : ∀ x : Fin 64, x.val ∈ side true →
    mult [0,40,48] x.val = mult [0,40,48,11] x.val := by decide +kernel
theorem supportLitEq (x a : Nat) (hx : x∈side true) :
    lit [0,40,48] x a = lit [0,40,48,11] x a := by
  have hr : x ∈ cube := (List.mem_filter.mp hx).1
  have hb : x < 64 := List.mem_range.mp hr
  have eq := supportMultFin ⟨x,hb⟩ hx
  unfold lit
  rw [eq]
theorem valEq (r : TriangleSeed.Rule)
    (h : r.good [0,40,48,11] [0,40,48,11] [0,40,48] [(13,14),(13,24),(13,31),(13,33),(19,24),(19,25),(19,33),(19,35),(19,59),(21,24),(21,31),(21,33),(25,26),(25,33),(28,31),(31,33),(33,34),(33,38)] 2 []) :
    r.val [0,40,48] = r.val [0,40,48,11] := by
  cases r <;> try rfl
  case loss1 x a =>
    simp only [TriangleSeed.Rule.val]
    exact supportLitEq x a h.1
  case loss2 x a y b =>
    simp only [TriangleSeed.Rule.val]
    rw [supportLitEq x a h.1, supportLitEq y b h.2.2.1]
  case loss3 x a y b z c =>
    simp only [TriangleSeed.Rule.val]
    rw [supportLitEq x a h.1, supportLitEq y b h.2.2.1, supportLitEq z c h.2.2.2.2.1]
end G25SupportEq

open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack TriangleSeed
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  intro z w d h
  dsimp only
  intro f link i hi
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub0,fit0⟩
  obtain ⟨w',d',hs,hcross,sub⟩ := C6Projection.sheetZ z w d
    ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub0⟩
  have wm' : ∀ x,x∈w'↔x∈w := by
    intro x
    rw [hs.seen x,wm x]
    simp only [C6Projection.colOfZ]
  have dm' : ∀ x,x∈d'↔x∈d := by
    intro x
    rw [hs.ports x,dm x]
    unfold Wedge.Double
    simp only [C6Projection.colOfZ,C6Projection.ofZ]
  have dp : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr dm'
  have fit : Higher.Family.Fits [0,40,48,11] [(13,14),(13,24),(13,31),(13,33),(19,24),(19,25),(19,33),(19,35),(19,59),(21,24),(21,31),(21,33),(25,26),(25,33),(28,31),(31,33),(33,34),(33,38)] d' := by
    obtain ⟨q,hq,hp⟩ := fit0
    exact ⟨q,hq,dp.trans hp⟩
  have lim : ((Higher.Slack.side true).map (Higher.Slack.penalty [0,40,48] w')).sum ≤ 2 :=
    Higher.Forty.budget hs (fun x hx => sub ((by decide : ([0,40,48] : List Nat) ⊆ [0,40,48,11]) hx)) (by decide)
  have eq : ∀ n,0<n → f n=Higher.Six.model (C6Projection.ofZ z) d' w' n := by
    intro n hn
    apply C6Projection.boolAgree
    have lc : f n=true ↔ C6Projection.ACompact z w d n := by
      have e := link n hn
      simp only [C6Projection.ACompact,C6Projection.hitCompact,C6Projection.rankCompact]
      by_cases h128 : n≤128
      · simp only [if_pos h128] at e ⊢
        exact e
      simp only [if_neg h128] at e ⊢
      by_cases h192 : n≤192
      · simp only [if_pos h192] at e ⊢
        exact e
      simp only [if_neg h192] at e ⊢
      by_cases h256 : n≤256
      · simp only [if_pos h256] at e ⊢
        exact e
      simp only [if_neg h256] at e ⊢
      by_cases h320 : n≤320
      · simp only [if_pos h320] at e ⊢
        exact e
      simp only [if_neg h320] at e ⊢
      by_cases h980 : n≤980
      · simp only [if_pos h980] at e ⊢
        exact e
      simp only [if_neg h980] at e ⊢
    
      by_cases h1108 : n≤1108
      · simp only [if_pos h1108] at e ⊢
        refine e.trans ?_
        apply Iff.of_eq
        apply congrArg (fun r : Nat => r/2%2=1)
        apply C6Projection.chooseAgree
        rfl
      simp only [if_neg h1108] at e ⊢
      by_cases h1492 : n≤1492
      · simp only [if_pos h1492] at e ⊢
        refine e.trans ?_
        apply Iff.of_eq
        apply congrArg (fun r : Nat => (∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=(n-1109)%128+1) ∧ r%3=(n-1109)/128)
        apply C6Projection.chooseAgree
        rfl
      simp only [if_neg h1492] at e ⊢
      refine e.trans ?_
      apply Iff.of_eq
      apply congrArg (fun r : Nat => (∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=(n-1493)%128+1) ∧ r%5=(n-1493)/128)
      apply C6Projection.chooseAgree
      rfl
    exact lc.trans (C6Projection.modelCompact z w d w' d' wm' dm' n hn).symm
  let r := G11PhysicalProvider.row i
  have good := G11PhysicalProvider.checked i hi
  change r.good [0,40,48,11] [0,40,48,11] [0,40,48] [(13,14),(13,24),(13,31),(13,33),(19,24),(19,25),(19,33),(19,35),(19,59),(21,24),(21,31),(21,33),(25,26),(25,33),(28,31),(31,33),(33,34),(33,38)] 2 [] ∧
    r.val [0,40,48,11] &&& 3 = 0 ∧ r.val [0,40,48,11] = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i at good
  have sat := TriangleSeed.Rule.sound hs hcross sub sub (by decide) rfl fit lim (by simp) r good.1
  have hv := G25SupportEq.valEq r good.1
  rw [hv] at sat
  have v := C6Projection.transferMask f _ eq (r.val [0,40,48,11]) good.2.1 sat
  rw [←good.2.2]
  exact v
