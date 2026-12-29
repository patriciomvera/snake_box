import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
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
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Replay.Sat f m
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



namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x93864cc41ad0660b750630b7106293824cb92c101c066c19a3c9c1983c94f24374864627a85f02e306152670ca418989b726d8b65937e4af328e4c90b40a630b34a6129802cc92b425f216018e063418b212018a0960243091847d11b84670e003730db40e60a70252098825309300db else (if page < 2 then 0x5e7d79709bc1210481660047d65b046d653594653994c6527947250d93ca4e593424b5345cd1848c4d53346d53233191f24e30cbb478d48c32f8a4729cca6c9338816205c8653cd485d217128c1a4066d405866c448067b1974ff147506811990ffe44106763f7a519942a4e29336509 else 0x52a94b552d14b964ca54894b251293aa4d592ed39a4e8d3994e8a54794ae51193a52b95fed20948197c75f257cb5f19133450974540c10395b7503540d10375b6d0365b6a546934ccdb2eccba85cecbab61ad736287d6d32860a1a5b406b21ab46ac1a946a992e045b127049b5ee0499)) else (if page < 5 then (if page < 4 then 0x87d616286f9df3741dd04867e11f87220f9866e0f886861a2702219d866611a6e7e11d6c761198461fac7649fc17f01d9676a1f9f81c5cfa6e6de0f71d5ceb73f1cee73a9c717215a7e71d257f57b55f857bd5f957c15fa58099ac9662597965658b952a54094ba54994b651393ae4d6 else 0x878a3bf917e45a861618c8e46443862e44f83320cd834209982623ce814204f8ed63b47fc2389787e3c78e023a98ea1ce45e297d95f9d7e05f597d75f95c928d4a3508d3a3956eaa3438d0a35f576562a58da07a82161fe81ee08087e22b58ad9461518a1a74d1e12b7795df78561e01) else (if page < 6 then 0x618d8015d196df55615064b21228451507b40e8f3d3bb8dfc2ed4a78288886b1df46ba12783920bb0276069233490de4388cde43a91ba43990ee46f8ce647d90962d48b1e2d390762d6919229f9046415916e271915623a88ee23e88fe2108f5e20f8f6a3d68f621db876a1e48f063c0 else 0x2ca4b182c28ae02b48ac425b496a2574955250093824a090823d48e723008ac22385a716905ab168459a15d454314d05251448000138c4c916a84b016a05a2166c59115f85761510535144c4e413295df8cfd64567819d2672d9b866d599965e994e64f9933649991a64118d9625d882))) else (if page < 10 then (if page < 8 then 0x2b0cab125a496e258495b24fc8e61de077c661477465558bd62e58b162b17265c917215c416bb5ae56b75ad16b15aa96984cb932c4c893174bf11be46ed1b4469118045550f643c90ec437d0c2427908d3a64e973a20e5a3938e4031e0c7531b4c6830f4c0e2ffcbee2d14b412ce8b35 else (if page < 9 then 0x449147c4f8ca0a4088a03407d36d3bb47eb3ba13f11fbcee74b612d73b8c1113b7c1103b74e3338907e804007e00b4c2a40a8418f05940e405a25da97359bb6699981657d95a658d7605c8d7175ae11ba46b10f1439cfc43a4ce3131ccc7931b0c653114bfe2fb0b402d18b322c5cad1 else 0x7c5a4007c563f1697e049874603c8bae2b2810a1cc8ac5fdf85ee29e8972174896df358bc20ff8a8a29b83f1aa583ddaa483d5f427c01e9b7a09e816fc1b016a2583063fd99165fd97e41dd92c3cf0f3a598d66263eca7461b586a21a8868610965f597876a1da54f32e8112851f8b9e)) else (if page < 12 then (if page < 11 then 0x67599788efa38e67319c07b95b43583160f8844fcd7af8d347599ea23445f1472d1ec96e1933a7c71ecd72ccd5a7a3637e497cd98791599a3c08d9554912537d69d80912647991ce47286ba3a18e8246286b239f918212f84b636d914244e840235a8d66451911644179d5f1b7c5e41f else 0x43f18cc60fc97364458f563d18685ca84a01bb0008654592b00c4051669d9ab65f197b65f63105e1a2af51da2594d919d067225cc972e5ca97225c7971a5c597125c3970a5c096fd5166d3010a7355ade77c227a8e89c4389f1e747759f057c4d3416705b41378d60e7c3dc6c7aa1eca) else (if page < 13 then 0x36d196910ddc2e7bbd9de86183756e1dec5438d7408fa58e671b65d06994fd72d40975224db8f2e41ea170bc04d00c85b835481364dd98ef91d630346e122d53758e75f04e503311ea797397c2483622f762cd4c324e0256f3dbce004000e1b5c01e1f247ca1f087c11ef87bf4d7d1c1 else 0x8bee2fc72f1b5b835e1406785d397159c52838da0067f59ff756dd6d75d242148c89e96708c827ad5d187395f1e08ed9b4975d3a13b0cc2a0610df64e716216389f1a7ba129965b59a96381d597a9404b7aa49cc19205ad3ae93b556f521462985478eae2da89354c84f661de3774b8d)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x79c78507903120c698a506e1caa737a1ce8b4a2d58a1a2cb72fdc33817a05c879a3db74a1c327e2e3148c4e31590da2e4817db5e6da5b65844e19574c1c66902a29a8a4e28f8a4642a8b8e3018ba22e57e41b46087984f807dcbe6cadcd28f7222b81a9b486caa0bb88c22907499d2c else (if page < 16 then 0x7c5da475add616d021527ab62a18c99e917a21d5e75aa2566b61ada6f11adb905a2aa8aa4d2e49b50257b4c98d277d4d1043079b095417a33461920b0db780c75cbd8b7412d4f4d6a424bc4353658d9e36502163a90ebc0d1c218085434f4f3d51f54843ec100d265499844107382f6 else 0x203dd2a8a3228a641d80a5ea23ea456572c43f8fd060955dd4d851c35b01864080a2d060214e14f9d1a767351996320c326f194503184c817f59ed7067807f5af196b757533c70d4fd558eceb37c082d53c00ef652c922a3a8497f0bd21dd8a618df676dabf6c6e1148afe2183909b64)) else (if page < 19 then (if page < 18 then 0x282032508f550e543e0e184e9ccf3d0809b08f113e7c7569a5a6d4e77d586520850999712c6fc3d6c02a54409e73a0df2f97541e31b4d37785a94840c5d8e4190d8145f15e3b7ae1c6802440f98578e9d0af4f0303c998906025d8544934c17115153df466363718067fac41306dd854 else 0x34c123010fc4212830452401c04c0d455133ad01cf52282c10fe83d910287af04bc41b0f085bd35adefa1eb94a1408100303ea2f6156863a1564cc72d2c11733253e658f1111777c9d940a82050b180e326522852649d85639423f36a14d807747ec538a0de76111253cdcf3641d05b0) else (if page < 20 then 0x47a911351dc3c319c41033be81e817802b7206cd80064d2c4186134b26a0eae85d82b80ae526426947ad263d4a5529c3fc28bdb6680c1eb44fa4efb8f4498e08861cd4e49b6a66f1964139c56713f84cd22bc9572a4c89446f51c065858053f31e8c7b8196c8874ea075c80601b31e25 else 0x2a5d130200416105579c0cd0cd460d84090c14b9b64181888ee520a41f042810c0128894e3f871303e289f83a5025124935f0d410d5d24735e554b3bcdc034130f3f04515355efd7be893961163a8d5534783d00800ea534bc34d2760d4b2df00953ba827a0eac0f10cb461f042dc45))) else (if page < 24 then (if page < 22 then 0x75b133d0719458049c98b516627b30c1f035519aba5529541550d2ac4f412a866a097188852aa406529a16b12b8405d92865a92974a25b6c49d52a9659dc1c4a59ed553e1ee44a60d5102e5f075ee9ea6375d4f6631d44f67654555e886140ea95187bb1ed90301eba0c240a57bfd3bd else (if page < 23 then 0xecc18206509f91005ca54ad54d22d889b13ac005f1ac125c114d8e834546925e749958d163713755d7e514c076083cde632a12a24fa131d839949063b148d1b159d8112224f7c218385eec07211083d70be189a5e800845125efc64150115e84f30543544b1abdd1c0eed2269134cca else 0x79b9205362c1b4013dac454f9a4c8784b472fc1e0877f9dfd16c48742a348ab31e9562317c97623de0e8601c96f6301728321cb51687c6c3889cc7b51a9ac58449a208f51ac83888e2390fe3d58831b54679a43e85e479c657229411603b87f76052902101376203f70748cfb33e83ca)) else (if page < 26 then (if page < 25 then 0x4fcdd1733755f249e46be7acde9243640c2030cff947ccfdb674d04933154410fd43995ed43d50ed548e661c9ce27b144c186945114162dc8bd0de857f10ff438122b1a1644b7d883ac69395e944895e7673922c152d3e53599a5b1b042a645946c234ac7ff35b8d1c8c148116970cd3 else 0x8c68b5c3379f0402ccb5a32595b57b0deab13780b25ed08f95e6945e5e6545d836cde72e94ffb3550c8f7b38cab46a23d2323841732358d2523d8d34029eb0347cd2033203cd7abdd672710c8a4a95efb3485d1d4b9d5b60fe0cdc51218a004f5ee78e21d1b7c45db1758d11b7581d70) else (if page < 27 then 0x376042504142bb44f035872bdffa4e0539b0788d32864e0e44698797447033a0d04da617d20a30d3163004fc61105fe3337d81631782cd2865c10b2048807517a1e4f44d8eb87954f3e0f260f35849a0a4df9ca46f24ccf75e8a4a1e34d3302ddd585e0c99854e5375526d44e8b80b57 else 0x9774c1f3bf886c8394a091e959a5790de0c1e8ceef1ecc7e912c86565e24d1d873e32a34fa2e137788b3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x34d5e6b900221a4151f4a4945d587a15e8686406cf697444760e8dad11192b398a16398e3a62898a2628380cd8654f09dc7b714747bddd4c00059db7b24cdd497def80880d1100d12ac000005e01654b951e964f45010261778e0901f5fa22ea1f10594ca1b0f20bf4595165226f87a1 else (if page < 2 then 0x98a262898a012298a0cca98a262898a0d8298a262898a262898a262898a262898a262834ba628328e6282db125e98a26280ff6628155262898a12ba7a90098355a22254891965f257c563348c436041f198a1ec298a1b798d79e0732b06a975b26287f89940378048e195cd881370647 else 0x98a26287b9243898a15544f721d998a1eef460a62898a26288e3e62898a26288c30bc9530a62898a262898a262898a262898a262898a13c05215f48555421a4e58d1398a262851940ca98a1c6698a1f4798a0dbc98a1ee5719405b5594e0898a262843526288b30cf1352662898a2628)) else (if page < 5 then (if page < 4 then 0x98a262898a262898a262898a262898a26286a5e62898a262898a262898a262898a1f3858d662882fa62898a262855a262898a2628864662898a262898a1cf098a262898a147098a05d698a262898a0df598a262898a262834f9ef998a006198a262898a262898a262837153605285f09 else 0x98a262898a2628021262898a262898a262898a262898a262898a2628019e6288c983b598a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a0062557e62898a202998a262898a262898a262898a262898a262898a262898a2628) else (if page < 6 then 0x98a262898a262898a262898a262898a262898a262898a262898a2628346e62898a262898a26287c9e6286a6e62898a262888a662898a262898a262898a262898a2628344a628464662898a262898a262898a262898a262898a262898a262898a262898a262815e662898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628))) else (if page < 10 then (if page < 8 then 0x470e62898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else (if page < 9 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628)) else (if page < 12 then (if page < 11 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628) else (if page < 13 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else (if page < 16 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628)) else (if page < 19 then (if page < 18 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628) else (if page < 20 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628))) else (if page < 24 then (if page < 22 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else (if page < 23 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628)) else (if page < 26 then (if page < 25 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628) else (if page < 27 then 0x98a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628 else 0x262898a262819f262898a262898a262898a262898a262898a262898a262898a262898a262898a262898a2628)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x12d08ecb4233ac07602f015eb01d80b4057d80b405600bd602f01680aef01680ac017d80bc05a02b94847652119948447881a4062029ce02f013801f7017809c00f9c06e029013ee029013801f380bc052027dc05e029013c08184082021c20410108047081040420198202100c80470810404201d8202100e80460808403a019c2041010807e0808403e011c202100f80660808403e0198202100f80763e11d8f8446080fc04201f8e8466d807c03600bb603b00e806fb00e806c0176c03e01d00df601f00e806fe01d00d802e32111b201900b8026b80dc03e017ae01f00b801f700f805c00fb806402e007dc03e01900bfc032017003d101880440134402200d004d1008803c0133c05e01f007cf017804401f3c03e011007cd016807401b3405a011006da01d0088037a0110068017a011006802f1014804401324052019004c9014804401348064022009c8044012005,0xa910a7b0a650a370a0909dc09ae09810954093e0928091208e408b60889085b082e080007d307a407760748071a06ec06be069006620634060605d805aa0594057e0550053a050c04de04b104830456042a041403e603b8038a035d0330030302d702a9027b024d021f01f101c301950167013a010e00e200b500870059002c0000) else (if page < 2 then (0x6781bc0a204fcf02f814409f64092045004e2819408a005c502a811400b8a06502a81172815408a005c502a813408b8a0490228017140ca049022e28154092045a084ee82137a084be8212da084a68211fa0847682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c01c0082800c004001040780380180082040fe04101fff02080fc03ffc08203f017ff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec03f3a05d01e807c03c01d80c80357607b01d806fd80ec05601b9b84666c07601f00e006e032013005a6c0b601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02fdc06e02700bc081c4082031e20410188047880c4052011e204101880a6080c4052011e204101880b6080c405a011c405a029008c101880b4053c4082031017c101880bc023880bc0520118203101780a7880c405e02dc405e02d008e202f01680a65e12d9784a65e11d9784665a129,0xbd30ba40b750b470b180ae90aba0a8c0a5d0a2e09ff09d009ba09a4098e09780962094c09360920090a08a6084207de077a071606e706b9068b065d062f060105d305a50541051204e404ce046a040603d703a80379034b031c02ee02c0029202640236020801db01ad017f0151012400f600c8009b006e00580042002c00160000) else (0x3f81ec0b603bfe07b03580efe81ec0d603bfe07d03d80eff81f40f606bbc8506f212fbc84a6f211dbc8466f2111fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037b88506e212fb884a6e211de206902880c7881bc0d2051fe06f02780bf7819c09e02ffe06f033813ff81bc0d604ffe071037813f881bc0ce04fe206d02680b7e81c40da02dfa0710368137881a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f206903380a7c81a40ce049e206903380a7881a40ce049b08506c2119fe05f027807fe81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba05bc205d02d8137c81840b2019f206102c8127081640aa019c205902b8067081640ae049e206102880478814409e011c205102780468813c092011a204f02680469e111a701b80bc050027812808c00ecf037813c01f9e05f027803f3c0de05f027e7814409e00f,0xa820a540a2609f809ca099c09860970095a0944092e091808ea08bc088e0860084a0834081e080807da07ac077e0750072206f406c60698066a063c060e05e005b205840556052804fa04cc049e0470045a0444041603e803ba038c035e0330030202d402a60278024a021c01ee01c0019201640136012000bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0x7883041620aff105882bc153e20b105782b6c415e0ad048df82c415e08fb105782ac11f7e0b105782aec415e0ab053f883b41620aded05682ac14b7a0b105682aec415a0ab052df82ec15e0abeb05d82bc157d60ad055822fac1760ad055dd82bc15a0abb905882a414f520a705282279c16e0a9053db82a414e087e705782a414f6e0af054829f8414209d04cd08274132091e1050827c133820a104f82668413e099048d0827c13a091a104f8274133be0bf050827efc14209f047ec8284132089f106882c4123620a10488236c4142091047e782bc13e08fcf057824411f9e09f048823e8413a091046e682b413a08dcd056823410b9a09d048823702159810388184083020790388106040fa061020c081f40e20418103f81840830207f0388106040fe07d020c081fc0fa079bf85f6fe179bf85c6fe161bf8506fe13bbf84befa141be84befa129be8476fa119,0xa7b0a4c0a1d09ee09bf099009610932090308d408a508760847081807e907ba078b075c072d06fe06cf06a006710642061305e405b505860557052804f904ca049b046c043d040e03df03b003810352032302f402c5029602800251022201f301c4019501660137010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xf107683ac15be20ed0758337f41e20ed075c041f20f1074fc83a41920a9f907883a4153f20f10748327e41e20e9072fc83a41ce0a9f907883a41cfc20d90688287841ba0d1050f083741b20a1ff06f833c13fc20df067827ffc1c20df067fe837419a09de106e833413bfa0e106e8337f41ba0db066fc83841b2099f90708364193c20d10678247c41c20d1067f8834419e0c9f1068833c19bc20d10678337b81bc0d0067832818c08eee06f034019e0ca063013bbc19e08f027f7837c19e04fdf067831c09f9e0cb047813f4419e08f027ef834419e04fdd066831411bda0dd0668317b41a20cd062f683341960c5eb0678334197b20c90628227a41920c7062ec832418e0c5e7067832418f0006082f81780b805801030417e0a1020e082fc172041bf05b82bc13ffe0bf05d827ffc17e0bb057df82ec15e09fbf05d82dc13f7e0bb05b82bffc1820bf05dff83ec17e0bbbe05e02ec1640aa04d00ebe81780bb05902a813403abf05e82ec1577c0b805b82c814c09601b7b82fc16e0a7f105882a4123e20b10568247c41620ad054f882c415e091,0xcac0c7d0c4e0c1f0bef0bc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b60760070a06db06ac067d064e061f05f005c1059205630534050504d604a70478044903f203c3039403650336030702d802a9027a024b021c01c60170014100eb00bc008d005e002f0000)) else (if page < 6 then (0x3640b3a2051cd026e48126fc07f7a03db1018d780beb405b5602ba9014d3809e9404b420219d00ecd806e640332e01793009c880463c01f1a00d8b005c480261c00f0107c83c41830107c83c41c30107e83c41c30107e83e41830107e83e41c30107e83e41e30107f83c41c30107f83e41c30107f83e41e30107f83f41830107f83f41f3fa0fb0768377fc1f60eb05dfe83ec1b60bbfd07d83ac177fa0fb075836ffc1fa0fb05dff83f41f60ebf907b83a4173f20f70748366020f907b8367e41ee0f5074fc83dc1ce0b7ff07c83dc1cfe20e906882c7c41da0d1058f883b41d20b1f107783a4163fe0ef06782bffc1de0e7067f883bc19e0afff07883bc19fe20ef073833fc41de0eb067fe83b419a0adf1076833415bfa0f107682b7f41e20ed066fe83b41d60cd,0x942092d0918090308ee08d908c408af089a08850870085b08460831081c080707f207dd07c807b3079e07890774075f074a0735070506d506a506750645061505e505b505850555052504f604c704980469043a040b03dc03ad037e034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1c009c04981800399809c04981300399009c04981200396c09c04980d80395c09c04980b80395809c04980b0039fc09804981f8031f809804981f0031e009804981c0031c009804981800319809804981300319009804981200318009804981000316c09804980d80315c09804980b80315809804980b00313009301180627813009300f00627013009300e0063f81f809003f01f0021fc0f804801f80f0010fe07982400fc010fe04801f80e6010fe07802400fc0700087f032012007e0240043f815c09003f00b8021fc0ac04801f8058010fe05402400fc0280087f02400fc0230087f027812007e00f0043f813809003f0070021fc09804801f8030010fe04982400fc010fe04801f8026010fc04982400f80109304801cc021e009304801c0021c009304801800219809304801300219009304801200215c09304800b80215809304800b00212609001180427012609000e00426012609000c00433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfc40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05d,0xcad0c710c350bf90bbd0b810b450b090acd0a910a550a1909dd09a10965092908ed08be0882084607fd07b40778073c06f306aa0661061805cf0593054a050104b8047c0440040403d50399035d032102e502a9026d023e020201c6017d01670151013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 10 then (if page < 8 then (0x7f02b013807e0160073f815009c03f00a0039fc0fc04c01f80f8018fe07982600fc018fe04c01f80e6018fe07802600fc07000c7f033013007e0260063f815809803f00b0031fc0f803f01e0027fc0f303f004ff012607c039ff03c00fc070009f8024c0e6070fe070024c0fc060fc070024c0f8060e004981cc0c1e00e004981c00c1fc0cc04981f8099f80cc04981f0099f00cc04981e0099c00cc0498180099fc0c804981f8091f80c804981f0091f00c804981e0091900930398123c01900930380123801900930300123301900930260123f816c09303f00dbf016c09303e00dbc016c09303800db8016c09303000db2016c09302400dbf815c09303f00bbf015c09303e00bab81260730177002b81260600176402b81260480175b02b81260360177f02b012607e0167e02b012607c01656024c0e602ce0056024c0c002cc8056024c09002cb6056024c06c02cae056024c05c02cfe04981f8047f809303e008f80126060011db024c06c023ae04980b804758093016008ff813c09303f007bf013c09303e007a7812607300f78027812607000f64027812604800f5b027812603600f57027812602e00f56027812602c00f7f027012607e00e7e027012607c00e4e024c0e601cf004e024c0e001c,0xe8b0e420df90db00d740d380cef0ca60c5d0c210bf20bc30b870b580b1c0ae00ab10a750a3909fd09c109850949090d08d108a20866082a07ee07b20776073a06fe06c20686064a061b05df05a30567052b04ef04c004840448040c03d003a103720343031402e502b6027a023e020f01d30197015b011f00e300a7006b003c0000) else (if page < 9 then (0xf407602d8203d01df902080e6080e403304072029e406e019e406e0298203901bf5012ca015f404bd4073c80579012f2033ec06e033ca02d012da025002e5014809690128016d0148096b011ca023aa01d00af402a005e806402b2c03600bac01a00bd80340173805c00f3802400f14012005b003f40396ec2357ff03f01e607e03e7f03e01e607e03c7f03e00fc078039ff03f01e007e03e01c3f81f00f003f01e00e1fc0f307801f80e1fc0fc06701f80f804efe07e03300fc07c0267f03c019807e0380133f81f80c803f01f0091fc0fc05701f80f802efe07802b80fc0700177f03f015807e03e00b3f81e00ac03f01c0059fc0a803f01cc051fc0f803f01e0047fc0a803f00a0047fc0fc04f01f80f801efe07982780fc01efe04f01f80e601efe07802780fc07000f7f033013c07e026007bf815c09e03f00b803dfc0ac04f01f805801efe07e02700fc07c00e7f03cc13807e00e7f03c013807e0380073f819809c03f0130039fc0ae04e01f805c01c,0xb980b780b570b360b150af40ad40ab40a930a7f0a6c0a590a450a320a1f0a0c09ec09cb09ab098a096a094a09370924090308e408c508a40884086508450825080407f307db07c30787074b070f06c6067d064105f805af0566051d04d4048b044203f903bd0381034502fc02c00284023b01f201a90160011700db009200490000) else (0x35c127b60d7d5049ed8357901a80cc0640314109fa0bd04efe82f415b7a0ad04efe830417bfa0bd05dde82ec13b7a0bb056e082f4177f20b904cfc82e4153f20c105cfc82e416f720b7054e082e416fe80bc05c02c8148094f505ede8297d41737a0b9e50568296b414a085e50548296a414a085ad054829674132095b3049cd824e5c1272a09393045c9821e4c10be40ea055f2075032fd03c81d7b81cfa81cf681ac057bc0da06bee067013e9033809f6819408ba40ca045d6065b604b00dfb02e816ef81740b7dc0ae017b205700bf702c815ee815408b640aa045ae013aa013fa04101ec101e8076080f405bf407a03bf407601d,0x7ae07990784076f075a071106ef06cd06ab0689066706450623060105df05bd059b05790557053504ec04d704c204ad0498047604540432041003ee03cc03b703a2038d03780363034e0339031802f702d602c202ae028d026c024b022a020901e801d401b3019201710150012f010e00ed00cc00b800a400830062004100200000))) else (if page < 12 then (if page < 11 then (0x1ca0bb054024c103fc0fc060024c102071e2839419bc507283278a0fe066032012607ee283f01980c804981f3a815c0ac055824f841700990498223f81f80e00498204083fc0fc07c024c1020418003c41d80e806802bea0126028ff06782bc13e093a0030010004101f00c0041b80bc04e824c123fa0e104f827412740060020008203c01c00bc041e20ef072033c127bc0a004f824c11d8a0ac0540294127900a804982401137c0b805b82b815009301b554049f302b81500a7049ff833c14009f049823a800bf05882000820380106c02e0140099049f1419a0c9b801e40e206e03401840a0030b002000c205e02e0140041e40df06a033c13e0928083c418207e03e01e25c06e01f00c005e02a0135800f207103081780b00500105f810007f03d01d80bc03eb802000e206e036013c09a030de05f028013e09a04b54828013209604a0247e41ea0e5fd07c83d7ec1e7ee0f3fb07582afec1d60cbef075832fec1de0ebed07582afb41d60cbfb07683afdc1ce0a7e9073829fa41ce0c7f7074839fbc1d20e7e50628297b41ca0c5e90728317ac1cfd60e5e7072f903681ac0d404979824f6c127e60db,0xd590d1d0cd40cb10c8e0c440bfa0bbe0b820b390af00aa60a840a4809f109b50979091508d9089d0861082507cf07b7077b073206db069f067c061805c10578052e04d70473041c03b8036f0326030402e202cd02b80296027402520230020e01ec01ca01a8018601640142012000fe00dc00ba00a50090007b003f002a00150000) else (0x5fa2e882b0059c08dda0e00306d836183580ad6a0afe09800c72c38b83980cdcb0e060e403271637683900c9c08db20da02d6b03438330099600aaa09204800480215f8aaa092009580048022810c084008002800c004ed473f07903c00e4070eac72d07501aabf022810c08400500180095501140840050013b483f81f007e03c76b07c01e3b51d041e4072ed073f07901cbab83c80e5c506703038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba36a0b03698aff7e04001fc0f407602780fae013e09d04c82581111c02280f004001d00d0017b81760b0057829811dcc0d6064031c10de20cf05f02bc1540918003e41ca0d806282e2000fc07083781b40d806a0340199b80b904e82681190007c83d81ca0c505c7f83c81be0d4067824bb819e0be05782a414c091e506282f0170093fc0700374198093e705f02e016e09301b7141f80e504981f38416e0990498222781380980498104043fc0f8078024c1020418003e01c20de06e0340190093ac04e024c12008ddc05e028013a093e405602a014a093,0xd470d150ce30cb10c7f0c4d0c1b0be90bb70b850b390b070a940a480a1609bd097e093f091a08e808b60891086e084b0835081f080907f307ce07a9079107790761074907310719070106e906d106b906a10689063205e905920549050d04c4047a040903cd0383033a02e402a8026c022301e601aa0161011800b40078003c0000)) else (if page < 13 then (0xac04e026012604101600878a0f006603201260709700f806e03001780a805200efc06602f013a0930467c839c17c0b7057824ff81f80f0070024c1030007883b81d80d0054fe83801ba09303000b402200df90708364126090044fe83e41760b8052024f8a0ac0498194059c50328137811abc1b40d606a74037681a80cc064cc056024c12008de046b1f107203501a20cf06282125c06e01f00dc06002f01500a6d30270039698130018b5009c04c0070031c80d40660314152091044e0027812609001080778419a0bc04f8274127b80bc04e824c119c80b405401b80880320170050012aa002800c0048c018409203800c80500234006001c408203e01e00e004155010a00a0037f03e81e409e04d01d80df8183cc0fe0710378193811abc1e7c406082ffe01b40d606a02b80f002ea0030010004101f00ec070030be02000fa0740360170079d58e0606a0330193ab1c0c0e206f032013e5c06e01f00c005e023bf02000fe07d037017807601fcd05e028013a093dd86afeac70307201fc0de064027f4038b81bc09e02ff907883b81d80d00586782f813e09a04c82581234006002000fe04101e00dc04140060020008203c01b808003ff80e006e83681a809cea06d033819608aea06d033019608ae406a03301900440120050018009c80b405602a008802400a00300121e07202d01580a8012ac808802400a0030012f207401e00e006402400a5f40e803c01c00c80480149681d007803801900900292903a00f007003201200523207401e00e006402400a4740e803c01c00c8048014c6c5f905b00db1b17e415c02e,0x126c121611cc1168111f10d6108d10430fe00f970f4e0f110eee0eaf0e700e340e1c0dc60d620d3d0d180cd90c830c3a0bf10bb50b460b140abd0a590a2709d209860961093e08e80884082d07ee07a2075806f406b806a00647060805bf0569050504a10458041c03e00371030202b8026e021701c00169011200bb006400320000) else (0x10007f83d81dc0de05f4001fe0fa077037817dbc0a004f826812c08eb805802a414c0a40447402e01600a90530293e01d20e6072032015150098048022410c084f007003441980c80487602f01600ad0550233b01780b00568290119d80bc05802b41540a4cc056027011a08a04256027012008d0450213301580900468228109b00b804c824c123fa0e104e824c123c20cf04f824c1230007e83e81d80dccbc6350a0030010003e01e00e0061c40498080033d041f809303e5a704f024c03dc404e824eec1580a004e824c1215c09e049824011fac41275f81260190088028013c404981e7a01c0ef008003c81d00e206701bc001f40e806b01d80c005a024ff067830017c093047010003d2e01f00dc06002f015004400f3c09804982400c2021bc02000f2071033816006fc4049810757824c0d40660327c83c41d40e9049fc83941780b7056824f1a02b812609002080c7a083c0126070e820f804981e3f812607e03501980c9f20c905b8264126091cd05d828013a093e406a03200dc0520270090028009f80e005e028013a093bc04601f00b704001e40b003801b8094040019f905c027012604101080478a0e504982400212c02680f006002d01500938a0b701be082f81700b004f8274081d00dda071037819005fc508003f81fa0f907883841920b604801e00e0060b604800d8021fa0f907883b81d00cf066c001fa0fa07a033418a0bce202cf8a0bb01dde010007d03c81d80d00388003f41e80f106e02b670130093048010404330093048010404201d,0x11b11167111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db10d750d390cfd0cc00c4d0c1d0beb0bb90b960b4d0b110af90aad0a8a0a720a1b09b8095508f108a80851082e07ef07b3076a071e06ec06ba0671062805ec057d0534049c0446040903b2038f033902ed0248021901c3016c0156013300dc009200490000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x8c016007002000c80500111802c00e004001900b005230038010006402c01400447007802000e806802800c8e017007802000e80500198004081f80f8078038018220050018008002200c00476833418a0b0050024411ddc0c105d82bc15a08e8003f41e80eb05d82b6000fd07a03c41d60bb8003f41f40f407602ee000f907b03d01920b88003f41e80ec06e02ef8417c09f04d025811db80a004e826812808cfe06002fc16c0ae04f6002fc1740b6057027bf81800bf05d02d815d0007083781b80d806870030014209c04c0242f014009d04d0250119f00c005c82d81500988083f81f80f80700302020fe07e03c01c00c08083f81f80f80780302020fe07e03e01e00e08003f41e80ec06e02f3f81800bf05d02b813dd00b80548298148088e805c02c01520a60447402e01600a90520223d81dc0e8073831814df40ee07603ac1940aac005882b81580a80487603701a00cd0650232000f907b03d01d00d88003e41ec0f407402e2000f907b03d01b00b8f907b03d01d00d805c4001f20f607403601710007f83e81ec0ee06f7e83e81e80ec06e02f2000ff07d03d81dc0be8003f41f40f407602f2000fd07d03d01b80bce006c83581a80c804c5c028013209604a02225006801800a404c008bc02000f20760340163801ba0da06a0330139bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023a000f107703b01d00d0f107703b01d00d00587f03801be0da06b027b6017009904b0250111a00a004882381180888003841bc0d80680282000f107703b01a00b08003e41e80e806c02e38014209e04e0260121c00c00508278138090,0x12c81271121a11c3116c111510be106710110fc80f7e0f340eea0ea00e560e0d0dc40d7b0d320ce90c9f0c560c0d0bc40b7a0b300ae60a9c0a520a0909c00977092e08e5089c0853080a07c00776072c06e30699064f060605bc0572052804df0496044c040203b90370032702de0294024b020201b90170012600dc009200490000) else (if page < 16 then (0x4600b004100e8064011c20cd05e0274134091fd0668274126091ad0500274126091d805b8264126088ec05d82bc15a0a9e106682b413a0938003f41f40ec05cfe83e41d00d8060fc8384140099049fc838413a099049fc8384132093048f0833413a093048ff03dc1cc0d605b5b02b81500a70437302d81500a70435d02b81580ab0457302d815c0a70437f03f01f60ea06d7f03ec1d40da05d7e03ec1d40da05d6002000c205e02e014008203e0180082000f107703a01a00c005702a0120030c004001c40dc050024810407c03c014c001fa0f406e03341780b8054024ee80f404f01d80dc03e01d00cd8010006102f013c09202000cdf010007d03d015408a03c8e01f40c2045010007400b18030815c06e02000c8053841900b804980a40220098c00dc04001900a004400f6003e818409e04d020807ffc1d80eb06783281760aa8e017007802000e8050017f20e706c034019e0c90444700fa061010007402800cff06782f813e09a04b023a000fd07a03c41b80cd05e43809c02e00f003c014006bc02000f207603a01600715803c01800b205602a0122b007802c81580a804800c4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801480980480089401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f008003c81d00d005801c5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00b003a3c05e01f008003e01a0075c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e0044400a0030010004401c00c,0x144713fd13b41378133c130012c41288124b120f11d31197115b111f10e310a7106b102f0ff30fb70f7b0f3f0ec20e440dc70d560cf30c8f0c380be10b8a0b340add0a860a3009d90983092c08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x4780c205b01f00ec04001f00b4001c20de06c034018009e04c0243f41f20f60708360171fa0f907403841b00b8d5c1c5032eec02d01580a9abc12607f02f815009fbb01b40d606a63605b02b806c02ed5c0cc0265f805600b2fc02a0051b081a8054cb80c002063405b00db1a02b805da18190048db20e006d01800b5bb023006102d00dc0400190047f83f41f20dc05df0235781680ac054be02000fa07a03c81700796c0980498104073c506402b812606a03300bba083f812607ee282b81260550176af070024c0c1fc09e049810403dda0ae05602ac115760b705782b412603ae2827812606500f7141ca09e049807a000fe07c83d01c20d605b0267e41e80bc05682a41273605b01d807c03801b80c800f26090027807c01e004b4e0c80498122d383c0126070e10648264126091be05b82bc15209301b7082f013a09a04a02325804d01e00bc05a02a014f101820419401c40ce03701800a40490007c83d01ce0be05b824e8203b01800b404001d005cb809e03e01800bc0540269401c40ca03801800a404d7c04001f40f206c03580ee800c004001040760370184a009203801800a404c0248f013c08203700f80680331002480c00400110070032000f107703a01a00adfd07c83d81e20e805c7e024c0f806a0330193f01f00f0060024c103900c50540240112086e805c02c01520a4043fb03c41ce0cf064829bf41e80f10708334177c407e83c41820b80584b00d803c01800b4047ce0b805802a4148088,0x111b10b710460ffd0fb40f8f0f5d0f110edf0ea00e7b0e560e310e0c0de70dc20d9d0d780d390cd30c970c580c010bc50b6e0b3c0aff0acd0a910a550a0c09cf0992092e08e508810838080607d40798074f070606af068c063505de0587053004d90482042b03d4037d032602dc0293024a020101b8016f012600dd009300490000))) else (if page < 19 then (if page < 18 then (0x2f007f03e81e40c203700cf10232030016809004001d00c8032aa00a402200a004f030bf03f81c808003f81f40c805e02b813c07d7e04001fc0ce05702780fb341780b005682a81490007c83d01e00e406c03201700a8ee05d82c015e0ad04f823b1a033417602e01600a3901900b405602a01300900450090012aa006402200a004f4037681f40da066016f02357824f58197438a04c0246ae0e281300917c04001f40e606c01e7c838413a09904b4b00d804d01e00c005a024008ca0070030014808c0118007f03881b80a0049022810406002000e8067b01c20cf066832813a08c8c016007002000c804f2e03e417c09601d00d805c028e8007202d01580a801200500180097e04001fc0fa06e02d813c07d6004001fc0c20570280080033da80b405602a008f8419a0bb04f8274129cf8ddb1801c00800320130047803901800b405902b0150090012bf02000fe06e0358178076037f9078838419e0af054f5638185f81fc08003f81f40c805e02780f80771c030813407802000e8050019da8d5e06a0330192c008003e81840b004d01000475783681ac0d403f81840be054e806ed03f81bc0c804ff907903681b209904970833c15e0a004f824fc41d60dc06783341195f822008a043021009e04901800b404001100244009e04501800b4040011002fc83c41dc0d006682b4153da8d5e02388014009e030016808002200b97013c07c03b01800bc05a026880140060020008803800bc08d5e07388014009e0300148080022007ed4703e0617e07f039010007f03e81980c805e02780fbe41ce0b705902bc12c0368f017809e03e010007c02c011bf02000fe07302780fb1a03e41e20ee06802bc06c028aa812e09402b80ca03e01d80e006e03001780a4023da8d5e07203501980c9c081e605a02b0152000f907083781b80d004cc780b604f01f00ec04001f00744009e0300100044018008e046af03c81840b4059,0x15fe15a7153614f7145d140613bd134c12f612aa122e11ef11a3117e113f110d10c3108710230fd90f420eec0ea20e3c0dc90d650d010cc20c790c610c170ba80b440afb0a6109fd09be095a08f408a8085f081607cd073306cf0679065405f0058c0535051004ac049403fa03a4034002f6029001e9019d015e010700a3004c0000) else (0x3f81e00c003f81c40d605e028010407c0300106002000fe076037017808203e01e00e006180080037010407c03c01c00c005e02a0076002000dc04101f00c005e026010003b0010006102f01700a004101f00f00330007f038819c0bc05001f00c005e00ebc04a016e08003c819406e030014f2035019006e02f0138048014004d003c01c00c005a02a01480980197e04001fc0fa06b02f013c07d0007d03c819c06e03001480922007103080c00400110070022fc08003f81d80dc06b01f00ee5c03e01d80c005e026008802e3c05702780f804001f00c803a5c06e02080f805e02a008803a3c05e01f00ec04001f00e803a000fa07402d80ec04001d00a720350198052025009002800d2e03700dc06002f014807c01d100278124060029010004401d0006102c013407801d00a0047f81d80e206102c013c07c020fd07c83c41a00cf06282c01271c030816c07602000e8052f808003f81f40e804d01dde010007d03c819c06e029e204b80e206b01f00bc0532801c00c00520260088017fc1f20f6077038419e0befc05d024008203d0085000fa07102080f8070020008fe027012004101e8043f815a09302080fc03f5fc13809300e4b00d804501e00c005a005fe057024c08203f00fdf02bc13009302080e78a0f90798107c018008003881b80a004d02080f8070030016fc83c41920ad05482470010006102f013c09204101f00f0040019b803c01000710370184092041014c600c205501c00800320088e00ec05a02000e80640172c01e00c005a02a0048017811abcaa81c408e046013806101e00a404001d00cfe83e41d00e106482e376155038811c08c02700c205601e00a404001d00cee02f013a09a04a02475881a80cc064aa802900c8028013c407f03e41e407d0105f010007d03d01840aa03caa811002800c005e02000e8044011fc0ac04e02600fc02c00adf00fa07a03a01b00c203cf907382dc1600a90527e03801b40d405e028013a09a04a0246f807f03e818409a03b016e3405702a006e027c6c5d105702a006e027c680ae05600ec0575f8120010,0x17d6173f16b5162b15ae153114b4144313d413651301129e123a11d61172110e10aa10460fe30f810f1d0eb90e560df40d910d3a0ce30c8c0c350bde0b880b3f0adb0a920a490a1709c00977092e08fe0867081e0794072306cc0675061e0577052e0487043e040c03cd0383032c02b90263020c01c3014600ef00b0006400250000)) else (if page < 20 then (0x2fc08003f81f40c204f01d80bef812c04001f40d603b01800b6f808003f81f40ca04501e00ee2004f0248104052020008803ae008003c81c40d80610148046a00600290130080032016002fc02000f207603280c0052026c002080f806001d00c805801110027812406001f00c80463803c00f8074028011005cd816c04101d80dc04c016b001fc0fa06102781340412801b80c005202400c801ff81e00ae05402400fc0319601b006002d0120074023f20bb05b82bc15209601b58010006102a814003a0199401a006e03001780a4049f20ee073833c1920b7054c7007602000e805002200b8e00ec04001d00c80440177003e81c40dc06802800c23809c030816c07601d00cc700fa04d016808003a0148e017008203b00f80740337c04001f40d806102d80eef808003e81d00c205b01dc780bc04101b807c03200e8f01fc09e02f010007c035f20f105802a4148088ff078838419a09f04efe83d01e20e104e824ed303e419209302080e65007903280c0052026ff07883b01d00e1067c600b003700f80740332801b80bc05a0290047f83ac19e0cd05d82b6f007f03e81e4092037f907282a414c088e7e0fe07e01f80f9cfc1fc0f003f01c2e9027012001c00865e0600240080010ba409e048007802174813009000c0042e9027813001e00c55507002600c0018ba409e04e007803974813809800e0062aa83f015c07c01755507f02b80fc02ee7e0fc07801f00e1abc12605a02b0152aa83f815007e0146482e0140099049fc83941780a9049eaf078024c0e1c40708304161c0c047bc0be04f824c1232e05701c80dc06401f00dc06002f016804801c004bf03f810007f03e81b80c805e02a00f806e0220097903901ac0d406403141780a004f8274128092,0x141a13b6135212ee128a122611c3116010fd10a6104f0ff80fa10f4a0ef40e9d0e470df00d990d430cec0c950c3e0be70b900b390ae20a8b0a3409dd0994094b090208b6086c082307d9078f074606fc06c006810642060305c405850546050704c80489044a040b03cc038d034e030f02d3029702650235021d01e1013c00970000) else (0xd5e57e049815008e01f00d805c0098a0b8054028013209304857e049813c03e00f0026af0bf824c10007f03081780a805001f008003e00ed5e09304001fc0ee06e03081780b005402800f804001f0076b032e87140c2051027c700b802000e8068019abc12605f02a013c03fac0cba1c502aeaf2bf071423c09302f00f806e02000f807401d10028010406002900c804401940040018408203e01c00c003b97c38a0658c016007002000c805000f0007e83e81d80e1066f1707f024c0de04f017e5c05d02b815802bd003e01b80c005e02a014809001d2e01f00ec06002f016809801dab838a0058003f81f20f407403981c00d6064031416dac0cba1c506add82c015a0aa0520232f016008203e00f80740320160074001f20f4073831c1718009002c013c09204101f00c0040019008803abf04b811408604201b807c0300178098022004d5e170079024c10007d03881900a004f02480c357858012608003e81840bc0540280124041fc0fc07c83c018204101800825806c01e00c005a0290065c0100071037019408a030b002000c205e02a81140418d016c0ae02080fe5006502280e00600290136682f01760b005682901173a05d01fc0fa03e01e00ec06402ac680b605702a004f2802280e006002901300171b02d815c07f02080ff5783f80e206f032013ff8126071037819009f0007f03e41ca0e106282e016dcfc1fc0fc07903c0102041eac70307303900cc064c003e81840bc050026810407c0380106001f40c205e028013408203801800828208003881b8092045018008002200ebc046016e08003c816006e02000c80230010006802080f807803001480980498007f038819c0bc05002080f80600208003881b80d805001e00c005a0240065e02300b704001e40d005801b8080033fc0fa06e03081780b805001d80dc041c40be047010007d030809404001daa812e01f00dc05e02a01480440097c05e02b415408c03e81e80b8025aa812801c00c0052026012004401550068030812406002900c804401dc00c0052026010007402200e002ce01d406002d015008003a01a00644009e04901800a404001f008f1025811c01800b404001d002f903581a80cd05d828013a08c,0x194018cd1877182b178416c31677162d15e115af151514b1144d142813d11387133b12fc128d122912041179114710fe108f10450fae0f140e7a0ded0d8a0d330cdc0c850c460bef0b990b280ae90a920a4609fa09b1094d08f408a8082b07ae073006b2063505b8053b04bd044103d0035d02ec02790209019b012b00c700630000)))) else (if page < 24 then (if page < 22 then (0x1fa0dc04e824c1237e417c0af054824c06d1002800c003a0110070023e817c0bc04980eb58197438a005d6065d0e2817807c03b01b807c03a019fe07e02f817809301d7c83d81ca0e106282e3f01c009e049820408201ee283e41ec0be05b824f7c16c0ae02080ff58197438a085c6c5f905b02b808203fde05d02d815c04101fe5e05d02d815c04101ff8833417e09302080c6f008003e81e40d005801c5f82bc126041018f141f00cc064024c0f1c5066032013009300c7883b81ca0d006282c2fc17009302080c7c012609002080c4053e00e50498240082031bc03f81f80f806402d812609000863405702b0082031ac0498240082031014f141fc0c805b024c0f20770357141e00e504981c3c01580930480104063e00e0056024c0c0041018f402e01600ad0548223c016c093048010406c031bf05b824c082031e2834419e09304881c3301800bc04f02741300930480232b81580930480104063c507583981760b005682a41275809c049810407bf20e90660314152093f0057024c120041018e002000fe076037017808203e01e00e0041abcba011e04f027012605e02a013c07c0200024001fa0f907383901c20dd06282e0127c5070024c0fe05f027fe03801760a004e824ee803f01c00bb0498184082021ba00fc070027c12609102080f78a0e5070024c0c10007e83e81e80ac04980ebe41ca0bc05d824c1037409301d6af04981840be054027e5d0e2858012608003081780a002000e8046fc16982200e1049814006002000c804401dabc2fc0e404982000fe07903901b80c805e02a00fbf41f20f1072033c1920c5056824ff41f20ad054824ebf04b812606e02780f806002f01300133c17c0a004f824ebf044012605002280c004001f00880335795f812605400f80740360170024001fa0f107703901a00c5058024efc17804001fc0f2074033817807c038,0x1575153914ed1496145a142813a8135f131612c01276123a120811bc1173112710de1087104b10010fb70f6e0f320ee90ea00e2f0df00da70d430d060cbd0c670c1e0bc80b8c0b420ad20a890a2509e909a0095708cd083307b5076b072206bc0656061905c205790557050b047e03f1034a02da029e021e01e2016200ef007e0000) else (if page < 23 then (0x88014008202d010007402200e9401a006002f014804400f2e03700f806002f014807c00fe008003e81c40dc04901680a40331e030813c07c02000f806801da00cd058027c13a09104763405702a0082031be02000fa06502e0114079ab838a16004001f40c204f010007c03bab838a16006002000fa06102080f804001f00ceae0e284a016c04c01800bc052024c005702000e406e032010407c03701800bc05a01200700135707140a204f008eae0e285c010007103701b009e0308003d81c40dc06b02800f806002f00773e03501980c940060010407c03c01b80c00417e01d80aa0460104062011d5c1c5030814409f18030812405202000e8066000f907b03d01d00e006b032018bac0cba1c50660322e902601200610208087c41dc0eb072033c1980c906282f815e093048ff83ac17c0af04980eabf024c09e0110078012780ec06e03001780b405201f004700278138093020808780138093020808403fe00ac054024c082031f805b024c082039fe05b02b812606f01b7e83ac1780b005782b4149fc0b6049810407e03bfe07c02d81260770350192d813c09302080fc077c5040818009a04101f00f0076037010007c03a0190097e83c419e0c5058024c103d58e0612e038819007c03b01b80c005e00e8003f81fa0f907083581920b805b4001fc0fd07283141780ba049eae0e281572e871412607f02f813e4c12004f017804001e004d5e09304001fc0e206402f014007c03001780ac01d7402200b804e0260126050018008802200eba011005c024c0a00300088038019c80e004981a80cc0640307141c0093038814409f5f812604f017803c009f80ed05e02a812603a8003e41e20cf06282c0127ac0cba1c5032e5d0e285c012608003881b809e030014eb032e87140e2051027f5638198d01f20e4054024c0c802f013eaf0bf039012608003f81f40dc06402a013c07dfa0fa055024c075ac0cba1c5028813c023fa0f9078837013a09304865d2bf071422009302800c004001d008803a4c0fe06f017eae0e28397f41f20cc049810407e01f,0x17a4174016e91685161515b1155b151c14c5144513ab1338127a123b11c8114b111910b5105c101d0fc60f550f160eca0e330dea0d9e0d2f0ce60c9d0c540c180bcf0b790b300ada0a9109df098908fc088b0827080207b6076006b9062c05b90563051904cd0484042d03fb037b032f02af021501d9018d013700aa007b00560000) else (0x2000ff07e83c81dc0e406f035017c092eac703037819009e02fd6065d0e2858010006102f016009e0208801c40c203000e8044018008ba009804900dc0440170050013c419a0bb05802b412408c04363405b027808203ff2072033c17c0bb05802bc124084fd07903b41cc0adaaa0fe04e01f803955415809e016007be41e40f1070833415e0918003e41e40f106782b4123f20f2078838419e0ad048dd00480042e9030414201e00e0062e8030414209200f0072e8030414209200f0062aa83f813c07e00f5550640300090040aaa0e004f018003d740130018aaa0ae04c00b8031e40e607203341760b00568293b5169c0b405602a55507f02600fc018aaa0fe07001f80c15541fc0cc03f0132e8027803d74013801caf04f824811e084fe07e03e41800118003e41e40f107703901a00cd0587903781b60cd04f8274132092047021003de20ee06282ec16e0af056827c075d80bb05802b412408c04375639683d81e40ee07503a01c80c605367827c12408f0427903c41de0e4067e682b412408d0435d02d3808ae916a4045fe0f207883bc1c9fe0f2077839019fe40ef072033c15fe40ea05f02dc1640b0054829812c088920450218109e40ea0730392000f907a03c41b00b8054c001f40f205701b8080032014e7e0f807903c00f00708003f41f20f606c02e32e04b81740ae05601b807c03000744009e04d018008003a0110074001f20f407883241700998003f41e80f10668277f41f20f607a03c41d00d8b802000f20710370140060029fd066828013a094048ee02f00f806e03001780a404001f00c803af00f807002000f806402c0140070022000c205e026811408203e01800b4052020b004b010006102f013408a03c01800b405202088018409a030016808002200e,0x145213d41388130812a4123e11db119c112c10f010b11072101c0fc50f6f0f4a0efe0eb20e660e270de80da90d840d450ce20ca30c640c250be60bc10b9c0b600b240ab30a2909b9096308e308a7086b082f080a07e507a9076d073106b40685065605ff059c055005060493042f03d8038e033802d4028b0202018600fc00640000))) else (if page < 26 then (if page < 25 then (0xba009d04980e7f41f20a90500274126090e2838012605f027807fa083e41c80cf06682a412608103081071a024c12004101c80c7e41e20ee076039019e0c506002a4126011ff07e83e419a09d049fc83241700a904c824eb013a09904981e00c002cfe060024c10007e037019009e04101f00dc06002f0027402bf04b812606e032013c07c03701800bc009c20c005b024c10007f024810407c03701800bc053fc0b6049810407e02fc0040012408203e01c00dc06002f01680a7f01f00e006683001700b605702b015009804982038a12e06402b813c093035019009e04c02400f806002ac6817e08f02e015c0a604c024c10007f02f013c08203e00ff8833c17c0b605802bc12609101d6342e807142200e106002b812609002800c004001d00c803b5718d038a11006002b81260900100074032011007702361824c0c205f027e5d0e284401380980498140060020008803a200cc056024c0a004f02080c004001d008803b1a174015209302080fc077abc126073a804001e409203801800a4040019fd04f024c1220410108066f81780ae056024c0752c02080b405402900e8046f81780af056824c075c009c04982400820210084001fa0f4075832c179fe0fd07d83e41e40e4070833c17df80e005e0278126041010f03075830017e0b605702040fe072020eb032e974438a0b605401b807c03b01800bc05bc00bf05882b00c002cba0140060028413e09102080f806e030ed60fe07e03000dc05e02080f806e030008eb032e87141cbc407b02f815e0a904b4400c2049018006402200efb07c03901ba0d405e02e01640ac0540250109800bf03081540838d8ba20f9078834019e0b702080c405b800bf03f01840aa041ed610007f83f41f40f907903b81bc0ad03f50018006102080f807603801876b31b03fc1e20cf05b0104072010bf00d0058027c12208e02080e6fc05001e20c0058824408203e01e0082000fd07c83c81e20d4068033c18a0b00424041f20f10600046740ba01f00f0076032006802f2e02fc13e03a0177f03e41ea0c0008e002000c2055028011408203e01800823005802a80e004001900b7102800c004001fc082020a082000e206503081540a003c01c00c00410007f83f41f20f107603a01b00bfc680c005b0278120061027810407c03c018008002de20ee07603a01c80d40678314160084bf02000fe07a037013c08201f,0x1b441b121abc1a7219f219a6191c18d3188a1834178316e9164515fc157214ce141c135b12eb122a1183113710aa10120fb90f940f240ece0e850e2e0de50d8f0d450cd50c7f0bff0b650b1c0a9c0a0f09dd0993093c08a5086907e907a0071306af063c05d6055604cb048e042a03eb03af033202db028401f9018800e100640000) else (0x1fa0f9075837019a0c1d5c5d00e285042380b7049813c07602000f8077811b0c12605f027807ffc16e093d5e5d008f027012605402780f804001f0024700aa04501d808003e01dafc1c508f038012606002780f807602000fe002741260408003fc1c80e106e033c18a0a0049fe838414009d049f0207e824c0c001c00870236195f823c09302f013c07c03b010007c009c504f024c0c205f027f8036016e09302080d8062018e283c0126061028813ffc1fa0be04980eb8a09304801840a204ffd07d02f812603ae806082dc15e0a90525d00548270126041010f141f8093030817409001de006002e8126080030010407803001780a7000fa06102a813c08a04101f00e004174019a0c004982000e006102080f806002000ff883b81d00e4067831416e0ad054829c12780080037018409e04101f00c005e02600ff1415c093035019805dfe0fa07c83d81dc0e1067e0024c100061028810407c030010007f57847812605e02e81640a803e010007c01d74018009304001e00c2050024810407c030010007ee8037418009d04982340e2061fe057024c08203f01ddd0060027412609103881878a17006002b012608003881b80a004101f00f0060029ba00fc07c83c018009d049f142820fc07803201800ac04982000e206102801040700300107141f80f0070032018009303001040700300107c82b812604101f807f0010006102f014009204502080f0070030010004401d7401f20e10600274127f20f1070832418009d04982478a0fc07c83c01c20cc06002b012604101c007c033c507f03f01e00e4060024c0e205e0240104070030016808003fc507c838419e0cc056024c082031f9078838419e0c5058024e800c003e81c40820380180083f41f20f10708274126090e283e417c0bc05b824c074036ba009d04981023c05e01b80bc04001f00c803b8a0fe066024c0be04f00fdf02f015409301d7141c80e0066024c0d40660305d00e2847812605602a013c07c03b010007c03600e0034001e20ee072034018a0af056824e000ff07c83d01ce0d8064fe83e41c20cf066032413a0930487f83f01f20e10678330192093e406a033c1980c906282bc15209d048fe033c15e0ad04e824c123d58e066b032e87142e00e404001c40dc04f01800b7fc19e09f04e824c123fe0cf050027c126091,0x1a8d1a4419aa195e193c18af185817cb179c172b16ef16a3160915bf155c151214d6148c1450140713bb136412da125d11c3113910af1065100f0f920f050e5e0df80daf0d560ca40c4b0b7f0ae70a9e09ed09a1093e089907cd075c070606a2064c05e805b6055204fb04bf045b03a7033602df026f020c018f0139009200490000)) else (if page < 27 then (0x2e9027013006102080865c03e01800bc04600e8c00e006e029010007c032005e046af0e205e023808003c81840a8038010007402200bed46af03901c40da066016f40376871022207101e00c005a0290067101fc0f006702c015e0ad04f824811dc407d02bc15a09abf02000fe07a03c813c07c037bc01f40f2076030816006f2801b80bc05202400880230010007f03b01b80bc04101f00c0041fa0ee07603ac1940bb0557603041600ad0550293880fe06082b80fc07d03080bafa0b704001e40e805801e00dc06402000c8053b51abc38817809602000f207603901c40b0030016c001840b605802800ec04001d0064001840b005502800f004001d0067102020fe07903c01c007d01071010007903401840600290120064023c406082c01410007103601a00a003c01800b404800ce283e41e20e4068033c19a0b00568106aa071025c12801800bc05201100355408e81b00c204d018008003a01188018409a0300100074022007fd07c83d81d00c1e283d81700b7059029812dc507c83c41d80e4068033c160041e283c41dc0e506002c01238d038a14008003fc1f20f2077830008203c01800838183c00e1c407f03e01e20b805802b00f004001671409a005ba40ff06782bc12604f008803c009550388178096046010007903080c005a02000c8047880f207603901600ad054824ba01c08d5e1c40be05e010007d03c818405bda8d5e1c40be82000fa07903500c0052024e203c81e20af056824b1b17443880f207882b415002788014009a030016808002200ee406282b01500a5ed60fe07e0204083c80d4067833018a0b0054828012208e0426ae0e2850410007f03e81e80f203c01be7833416009f04e824411dda0b105702ac115c401f807f8a0e106682bc152093048f142740ee07603ac1940ba01f00f007603700d460092037010007c032014cba1c507f03c018009302f010407c0300106af2e807141dc0c005802a413809302a010407c03800f8013841900a904c824c123c5049813a3806102680f005a02000e80671a03fc19e0b6049810407fabc2f009303f81f40f206102080ec06fabc2f20cc05b024c0fe07d03c818408203b8003f41e80eb056024c0750007e83d01d60dc05e6ae2e807142380b7049813c08203b018808003e01d,0x1a0a19be19741910185c18031783170516c81664160d15b6153914e3149a1436139e12f71287121711b3113511051088100a0f970f240ec00e840e2d0dbc0d650cbe0c990c1b0bf80b850ade0a7a09ed0960091608b0084c081007d1074706c706710635061205bb052304cc043f037e0335031202ae025501d5014800f100a70000) else (0x73f2aa07101fc0f206082c015e0ad04f024812007e03c81d80e4061014807b880c105801f80c203f00f5c410007903b01a00600290137101fc0c105802bc15a09f03f01840700290130074034018ec05e02ec1600af0568292f008003c81d80e806101c00663807d03080f004001d00d00535787101fc0c105801f80f1c407403241820b005782a413e092e203041600918e01840aa03c0100074034014bf45d105602a004bc08d5e1c408e82000fa07903901b40d406102e01680ac025011008002974813c09c04c007802b7481820be05c02c014209f02000540212e03700f805e02a0130047fc1f20c10277d03081780b005002080f80700300104001fe0fd07a03ac1780ad8003f41f20eb06e0307fc1f20e706c03040820300104001fa0f9075837017974813c098048010404374813c09c04c0104042018,0x9d308de088708230764070e06aa064605ed057c054c04e804a903c1037502f5029e026f01f3019c015200ef00a500590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1752 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9693 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000040040000000000020001a0004005000042440002000000000000020040000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9694 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9694 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9694 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9694 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9694 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9694 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9694 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9694 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9694 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9694 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9694 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9694 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9694 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9694 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9694 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9694 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9694 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9694 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9694 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9694 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9694 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9694 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9694 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9694 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9694 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9694 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9694 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 24, refAt (1728+i.val)<9694 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1752) : refAt i<9694 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9694, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1752) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9694, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1752
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9827380026044e0009818f8002605ca000982e78002608c200098004801a605e200698049801a613ca006985f1801a60686006981a3801a606a6006986c9801a6068200698402801a6059a006982d9801a60902006981ac801a606ae006982db801a60962006985ce801a602560069808f801a60b76006984ae801a61ac20069842a801a60c6e006982df801a602f60069805d801a60b86006986d1801a61b2e06048004c3554001302e50004c072c001301870004c20ac0013063d0004c1734001304db0004c1a5c001305c90004c2264001306610004c1714001305c10004c16f4001305b90004c16d400130d9d0004c1744001304e70004c089c0013031f0004c262c001305cf0004c172c001300090034c2f8c00d309010034c0d0c00d3034d0034c0cf400d303550034c0d2c00d303470034c364c00d303410034c16cc00d305af0034c120400d30d2f0034c356400d30bad0034c16dc00d303510034c0d6400d305b10034c16ec00d300690205c0b1c081705ed0205c16fc081703570205c170c0817011f0205c0294081709190205c00dc081704070205c248c0817016f050b4101e0b9e040782408101e0b960407801e8101e02da040784a78101e1b360407838e8101e02ca0bce8052c172c014b04730052c1734014b077f0052c01b4014b016d0052c1e4c014b071d0052c11bc014b00af03d0400261aaa00098172800260396000980c38002610560009831e800260b9a0009826d800260d2e000982e58002608e6000982e88002609ce0009811380026063e000984c5800260b9e00098052800260012040781708101e08460407820f8101e07ea040782178101e080a040780ef8101e1ab2040782408101e089a040782198101e058e040782188101e023e040784aa8101e08520407847a8101e099a040782678101e1786040785f8835ca05c30d550170c0b9405c301870170c173405c304db0170c18f405c3082b0170c174405c304e70170c089c05c305cf0170c201405c302cd0170c0e5c05c303ff0170c34bc05c3052f0170c10e405c304070170c0fe405c304370170c35c405c304830170c113405c3011f0170c0b840817077f0205c00f41b4503ff86b181092072f05cd01cbc136c072f063d01cbc20ac072f05d101cbc139c072f022701cbc0b34072f080501cbc0c7c072f0d5501cbc0b94072f05cb01cbc173c072f046101cbc34f4072f03f101cbc2444072f03ff01cbc1084072f011f01cbc1204072f04b101cbc1dfc072f0d6101cbc00f4072f0a1303034061e0db2037280c2c3674030b034500c2c1054030b039700c2c102c030b018500c3c0294030f009300c3c1044030f0d2f0206406160b96018582e680616121e0185805880616015e018585e3806160b66018582db806160b76018582df806160b86018586d08061602c6018580b2806160c560185846380616072e018585ed8061608260185820a806161b3a018581a28061608e6018582e480616113201858330806160b8a018582e0806160b7a018582dc806160b6a0185826d806160c7a01858415806160ba20185827380616044e0185818f806161aaa01858172806160b9e018580c28061e081a018786978061e03be018782f38061e0282018780c38103e0e3e040f83cf8103e0006040f847d8103e05ce040f82368103e17c2040f847a8103e1aca040f84ec8103e081e06bf818783532030f014100c3c0454030f01df00c3c139c030f006b00c3c0574030f09f700c3c151c030f030f00c3c0c44030f06ef00c3c1dbc030f02d500c3c0b5c0f010185831580616118e018586d0806160b92018582ed806160b960185823980616113201858330806160b8a018582e0806160b7a018582dc806160b6a018586d6806160b9a0185826d806160c7a01858415806160ba20185827380616044e0185818f806161aaa01858172806160b9e0185817880616030a018784d78061e100a018782f38061e022a018780a08061e030e06bf84a481afe12ca06bf844581afe11f606bf844681afe08b606bf803581afe1aae06bf848982f82030f014100c3c057c030f008700c3c151c030f0821034a406161132018582e68061609b60185831e806161056018582e88061609ce0185811380616063e018582e78061609060185825880616030a018780438061e030e06bf84de81afe139606bf845c81afe10ae06bf80bd82452030b04b100c2c173c030b048300c2c0bc4030b05cb00c2c11cc030b089900c2c1984030b05c500c2c1704030b05bd00c2c16e4030b05b500c2c1734030b04db00c2c18f4030b082b00c2c1744030b04e700c2c089c030b031f00c2c3554030b06bf00c2c01ec030b088b00c2c2234030b013d00c2c05c4030b018504f9c1e4c13e709cb044041afe0b9606bf823981afe05d606bf817281afe0b9e06bf823081afe0d7e09f38508827ce1a9e09f3822c827ce13ea09f38304827ce089e0be08487c2f1c121f05b30487c16dc121f05bb0487c16fc121f05c30487c3684121f03170487c18ac121f08c70487c1054121f05c90487c104c121f05db0487c2f6c121f0d9d0487c0d14121f02eb0487c2264121f06610487c1714121f05c10487c16f4121f0dad0487c1734121f04db0487c18f4121f082b0487c1744121f04e70487c089c121f031f0487c173c121f05cb0487c36bc121f040d0487c2414121f00930487c27cc121f0b8d0487c1044121f08050487c26bc121f04830487c12c4121f0dab0487c04e4121f08b90487c05ec121f007b0487c36c4121f06bf0487c3644121f0d4f0487c12a4121f01850487436c609620db182e7836c60b960db180b9836c6030e0db186b6836c61396088086d5c024c1b5705cb06d5c11cc1b57068706d5c05c41b57017306d5c2df41a9d0b8d818b82e3601260b8d84f982e36022a0b8d80a082e360d2a0b8d86d582e321b5f0bc706d7c16cc1b5f05b706d7c16ec1b5f05bf06d7c170c1b5f062b06d7c231c1b5f0da106d7c0e5c1b5f0bdb06d7c104c1b5f041506d7c36741b5d) (ReplayFast.packedGroup 3 0x805005dc0d4401770141005dc029401770407005dc00dc1231009380c08024e0b9e009382408024e0b96009382308024e0962009385098181a00d30d9d0034c2f8c00d305b30034c16dc00d305bb0034c16fc00d305c30034c368400d3011f0034c172c00d304730034c173400d304db0034c18f400d3082b0034c174400d304e70034c089c00d3031f0034c355400d302e50034c00f400d3016f0034c1df400d30a170034c02c400d301410034c35b400d303510034c201406b1000986aa80026039600098415800260c7a000982e68002609b60009834b800260b96000982398002605d6000982e480026113200098330800260b8a000982e0800260b7a000982dc800260b6a000986ce800260ba2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c10034c16f400d305b90034c16d400d30d9d0034c174400d304e70034c089c00d3031f0034c173c00d30be30034c240400d303430034c0cf400d303470034c364c00d305b30034c16bc00d304810034c2eb400d305b70034c16c400d305bb0034c17b400d305bf0034c170c00d30da10034c047c00d30069005dc248c01770093005dc0d640177) (ReplayFast.packedGroup 1 0x34c355400d302e50034c072c00d301870034c20ac00d3063d0034c173400d304db0034c1a5c00d305cb0034c11cc00d305c90034c226400d306610034c171400d3))))
def a0 : List (Nat × Nat) := [(4,0x3880fe06082c013e07e03080c4058029), (52,0x3880fe06082c013e07e03080a4032010), (73,0x71023811904001f40f206101c008003a014), (82,0x38808003c81a00b00290100064028008), (194,0x3880fe06082c013c07e03080b005201e), (195,0x3880fe04c024c0fc020), (368,0x1c407f03c41820b004e02600fc06101c00b8058008), (459,0x1c407f03c41820b0056027013007e03080e0058008), (511,0xe203f81f80c105701f80c202e), (1749,0xaa81c404001f40f207603400bc052011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd84c5800360b96000d80358003613b2000d84a78003611f6000d8030800361102000d8006801b60f6e006d83bb801b607f6006d8092801b6100a006d842b801b607ea006d80b2801b60282006d85fc801b602d6071c8035c355400d701cb0035c2f5400d705b30035c16dc00d705bb0035c16fc00d705c30035c368400d703170035c2f3400d70d9d0035c172400d708990035c198400d705c50035c170400d705bd0035c16e400d705b50035c269400d702e50035c061c00d705cb0035c11cc00d705cd0035c136c00d7063d0035c20ac00d705d10035c139c00d702270035c0c7c00d7098b0035c173c00d7044f0035c114400d700610035c10fc00d7000b0035c00dc00d70d790035c29cc00d701710035c05cc00d7012b0035c04a400d70d4f0035c0fec00d703f30035c180400d702890035c077c00d70da90035c369c00d702e90035c133400d70bc3038a40186179a006180c3801860b9600618239801860ba20061847d801860c96006181678018600c2006b83cb801ae00d6006d86a5801b607e6006d85d8801b61772006d85fa801b60512074a8017c0614005f00090017c3554005f02e50017c072c005f01870017c20ac005f063d0017c1734005f04db0017c1a5c005f05cb0017c11cc005f02eb0017c1724005f0dad0017c1744005f04e70017c173c005f04610017c01a4005f00030017c01ec005f0da10017c170c005f05bf0017c16ec005f05b70017c16cc005f086b0017c2f7c005f04810017c1134005f01810017c0b84005f003d0017c00bc00db006d005ac020c016b00b7005ac2764016b094f005ac236c016b0baf005ac16bc016b00bb005ac2184016b0907005ac35ac016b0947005ac0b9c016b045b005ac2fdc016b00b501a0c12bc0683034101a5c0bb40697065d01a5c2844069705eb01a5c122c0697048d01a5c0fb4069703e901a5c21d4069705db034a40d0611ea0341852980d0610da0341816a822ea0177044d005dc3554017702e5005dc173c01770069005dc276401770481005dc170c017705bf005dc16ec017701cb005dc061c017705d1005dc139c0177063d005dc077c017700bb01a0c0b9c068308f501a0c294c0683086d01a0c0b54117500bb82e8802ee03be00bb82db802ee0b6600bb8001802ee0b9600bb8239802ee11b600bb85d7802ee0b5e00bb83cb802ee01760341817480d060bd60341838a80d0607d20341816b825a205c3044d0170c173c05c304810170c170c05c305bf0170c16ec05c305b70170c16cc05c300030170c172c05c304730170c118405c305cd0170c231405c307c50170c1f0405c309290170c1dec05c300ad0170c06b405c308610170c0b840683079701a0c01bc0683006b01a0c1824068309d901a0c253c068304ad01a0c232c0683061501a0c184c06830a0901a0c00340683088303d840b860ba202e180ef80b860b8602e182df80b860b7602e182db80b860b6602e182e780b860b9602e1817380b8608a602e1822c80b861b4e02e1847a80b86175e02e185fb80b86061e02e1843680b860b5e02e184eb80b860bd60d4c80d6c172c035b05cd00d6c1134035b000300d6c11cc035b077b00d6c02b4035b05cf00d6c06b405c304530170c116405c30bf70170c259405c3008504eb406b6000601ad82e5806b608e601ad8494806b6089a01ad83e0806b60f8a01ad8462806b60b9e01ad8240806b6113201ad8230806b61ad601ad8037806b600d601ad8304806b613b201ad84a7806b6095a01ad8465806b60c2a01ad842d806b6111201ad8006806b6118e01ad85fc8179a0303044d00c0c173c0303048100c0c3684030305c300c0c16fc030305bb00c0c16dc030305b300c0c3554030302e500c0c061c030305cb00c0c11cc030305cd00c0c136c0303063d00c0c20ac030305d100c0c139c0303022700c0c0c7c030302cd00c0c0b840303054100c0c10dc030305df00c0c106c0303043500c0c0fbc0303005d00c0c176403030baf00c0c231c030305af00c0c17ac0303013900c0c1f140303085b00c0c247c0303095d00c0c01bc0303046f03cb404e60b9601398239804e6007a01398036804e603020139850981e5a00f70069003dc000c00f70009003dc355400f701cb003dc20ac00f7063d003dc173400f704db003dc1a5c00f705cb003dc11cc00f705d1003dc139c00f70227003dc0c7c00f702e5003dc047c00f7007b009cc11b40273044d009cc355c02730141009cc1014027302e1009cc35ac0273006d009cc05c4143d007b82e6801ee09b6007b831e801ee1056007b82e8801ee09ce007b8113801ee063e007b86aa801ee05ca007b8004801ee0b96007b8239801ee05d6007b8626801ee023e007b818b801ee00d2007b8001801ee0396007b834b801ee1316007b83bf801ee014a007b801e801ee00da007b8041801ee025e007b80c0801ee0616007b809e801ee0282007b809c801ee035a007b83a5801ee05c2007b802e801ee1ad6007b84a3801ee05ce007b803d80d06072e0341850980d06116e034185f680d0608060341850880d0605da08f4803dc172c00f7005d003dc173c00f709af003dc109c00f70421003dc102400f70b61003dc120400f7007b01a0c19740683082301a0c25540683031101a0c10b40683042b01a0c093c068302870388406b600d201ad8001806b60b9601ad8239806b6001201ad86aa806b605ca01ad83bf806b600da01ad846d806b6007a01ad80e5806b6030e01ad8415806b60c7a01ad82e6806b609b601ad834b806b60ba201ad8273806b6044e01ad818f806b60b9e01ad8402806b6083e01ad8202806b607d201ad84d6806b6090201ad84ec806b6118e01ad84aa806b60c5601ad8214806b60b8601ad8144806b60b7e01ad82dd806b60b6e01ad82d9806b6175e01ad82d7806b60bd601ad805d806b605ce01ad822c806b60dda01ad851c806b6035a05e0805dc172c01770473005dc0bac017705d1005dc1e5c017709e7005dc0ba401770907005dc1914017701df005dc2f0c0e29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd80c3800360b96000d82398003605d6000d82e68003609b6000d831e800361056000d82e88003609ce000d811380036063e000d82e780036001a0061803780186010a006180ad8018602de006184b98018600c2006b84d6801ae1a5a006b8697801ae141a006b84b28180200c301150030c050400c308290030c27dc00c305470030c12a41115000d86aa800360396000d85ea800360b66000d82db800360b76000d82df800360b86000d86d080036062e000d82e7800360902000d85e6800361b3a000d82e4800361132000d8330800360b8a000d82e0800360b7a000d82dc800360b6a000d84d2800360b9a000d826d800360c7a000d8415800360ba2000d827380036044e000d818f8003605ca) (ReplayFast.packedGroup 2 0x361aaa000d80e58003617aa000d82d9800360b6e000d82dd800360b7e000d82e1800360c56000d8463800361b42000d85e68003607ee000d81fc800361b3a000d82e4800361132000d8330800360b8a000d82e0800360b7a000d82dc800360b6a000d84d28003605ca))))
def a1 : List (Nat × Nat) := [(6,0x3880fe06082c015a09f03f018407c030014809003a018), (23,0x3880fe06082c00fc06101600a403c019), (156,0x71023208003e8184060029013008003a008), (214,0x3b51740388118078026012406101f00c005e0290100074032011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33d0006c0d1c001b0d930006c0d24001b05b30006c1a5c001b0bad0006c16dc001b03430006c16c4001b05bb0006c17b4001b05bf0006c170c001b0da10006c0c5c001b011f0006c0034005f02e70017c11bc005f045d0017c117c005f002f001ec2994007b06a1001ec192c007b016f0493400be1b3a002f85f1800be0b66002f82db800be0b76002f82df800be0b86002f86d0800be023e002f81a1800be0b96002f823a800be0b92002f844c800be0cc2002f82e2800be0b82002f82de800be0b9a002f826d800be0c7a002f8415800be0ba2002f8273800be044e002f818f800be1aaa002f8172800be0b9e002f801e800be0106002f8097800be02da002f84e9800be0126002f83d7800be0f26002f81ac800be02ca002f80b1800be015e002f8185800be100a002f842b800be1172002f866d800be06a2002f84ef800be00f2002f8300800be02b2002f80ab814fa001b0d9d0006c2f8c001b05b30006c16dc001b05bb0006c16fc001b05c30006c3684001b011f0006c3554001b02e50006c1b64001b033d0006c1724001b08990006c1984001b05c50006c1704001b05bd0006c16e4001b05b50006c0d1c001b0bad0006c16c4001b05ed0006c20ac001b063d0006c1734001b04db0006c1a5c001b03430006c0d4c001b03550006c176c001b0d930006c173c001b047f0006c172c001b04750006c1744001b04e70006c089c001b031f0006c1184001b000d0017c0d64005f08050017c0d44005f002f0031c023c00c7034d0031c018400c7003d0031c05b400c706070031c274c00c704b50031c215c00c701650031c1c7400c7030b0031c04fc00c70d9f01a7401860b9a006180e9801860b960061823a801861aaa00618172801860db20061826d801860c7a00618345801860ba2006183bf801860efa006181688018605ba0061837c80186174a006182648018603ca006185e181c52005f011f0017c172c005f04750017c2264005f05cf0017c1734005f002f0030c12d400c300610031c215c00c709d30031c00f400c7007f0031c05bc00c7077d0031c02c41abd0061808f801860b96006180b2801860f8a0061803e8018602da0d5e8017c173c005f047f0017c172c005f04750017c1184005f06050017c182c005f06070017c249c005f0a030017c29940c95000d82e78003608fe000d82e58003608c2000d8258800360c1a000d8307834ca001305c90004c3674001300090006c00bc001b00030006c16cc001b05b70006c16ec001b05bf0006c170c001b000d0030c01a40689000d831580036118e000d86d08003608ae000d82e4800360b9a000d826d800360c7a000d8415800360ba2000d827380036044e000d818f800360136000d86ab80036027a000d80a080036001a006184d680186100a09ae8001c3554000702e50001c1b64000704570001c173c0007047f0001c172c000704730001c3674000704610001c173400070be30001c2f7c000700030030c003c00c3009b0030c0b8c00c3044d0030c23f400c309290030c1dec00c307c50030c02b400c307970030c01bc00c300810030c182400c309270030c274c00c30a030030c12b400c308cb0326400be1aaa002f8017801861b42006182e1801860b7e006182dd801860b6e006182d980186178e006180e582f52005f05c90017c2264005f06610017c1714005f05c10017c16f4005f05b90017c16d4005f0d550017c2f84005f00090017c115c005f05cf0017c11fc005f0d9d0017c1734005f04db0017c18f4005f082b0017c1744005f04e70017c089c005f031f0017c0b94005f05cb0017c1b24005f0bdd0017c16cc005f05b70017c16ec005f05bf0017c170c005f062b0017c18fc005f089d0017c176c005f00610017c072c005f03450017c2f6c005f000f0017c026c005f002f0031c104400c708050031c105c00c704b10031c04ac00c7096b0031c1b0c00c708e90031c34c40c6d006182e48018611320061844e801860c7e006182ed801860c56006184638018608ae006182e78018608fe00618330801860b8a006182e0801860b7a006182dc801860b6a006186ce801860b9a0061826d801860c7a00618415801860ba20061827380186044e0061818f801861aaa00618172801860b96006184d280186179a006180078018601360061801780186135a0061840280186135e00618258801860256006184b5801860d8600618474801861a6206368017c026c005f08990017c2274005f063f0017c176c005f062b0017c115c005f05cf0017c11fc005f05cb0017c11cc005f01150017c0504005f0d750017c354c005f07730017c35dc005f08fb0017c018c005f007704b7400361132000d844e8003608ae000d82e7800360b96000d82588003612d6000d83618222a001305c90004c2264001306610004c1714001305c10004c16f4001305b90004c16d400130dad0004c3674001305cd0004c136c0013063d0004c20ac001305d10004c139c001302270004c0c7c00130d550004c0b940013098b0004c173c001301850004c072c001301870004c0024001b002f0006c2f84001b0bd50006c2694001b0bcd0006c0fc4001b04810006c16cc001b05b70006c16ec001b05bf0006c170c001b0da10006c0c5c001b000d0030c11b400c3046f0030c116c00c304590030c018400d709d90035c253c00d7064b0035c220400d702cf0035c255400d703f30035c2ec400d70bb90035c2fd400d7028903a54018617aa006182d9801860b6e006182dd801860b7e006182e1801861b42006181fb801861b3a006182e480186113200618330801860b8a006182e0801860b7a006182dc801860b6a006184d2801860b9a0061826d801860c7a00618415801860ba20061827380186044e0061818f801860b96006180ad8018602de00618030801ae07f6006b8402801ae07ea006b808a801ae0282006b84fb801ae0d8a006b82a3801ae0952088a8030c060c00c3016f0030c173c00c304810030c172c00c3012b0030c252c00c308550030c05ec1115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d831f800f6113a003d8463800f60bb6003d8030800f6087a003d801e8018e0f5e006386b68018e142e006382598018e135e006381858018e100a006383a08018e0e86006382f38018e0996006380ec8018e0d76006382fb817ca007b0001001ec05bc007b0173001ec00bc007b0bed001ec1004007b08eb001ec023412c9002f823f800be001e002f8493800be13a6002f83bb800be024a06148006c172c001b04750006c3554001b02e50006c1b64001b00090006c1724001b08990006c1984001b05c50006c1704001b05bd0006c16e4001b05b50006c36b4001b0d9d0006c1734001b04db0006c18f4001b082b0006c1744001b04e70006c089c001b031f0006c173c001b0be30006c0d14001b) (ReplayFast.packedGroup 2 0xf60b96003d82e6800f61aaa003d8172800f608ea003d808f800f60efa003d8056800f60162003d83bf800f605a2003d8532800f60f8a003d846a800f61056003d831e800f609b6003d834b800f60b92003d844c800f60ba2003d8273800f6044e003d818f800f60b9e003d8315800f6114a))))
def a2 : List (Nat × Nat) := [(1,0xed45d00e2030416006101680a403c019), (4,0xe203f81820b003f018405201e), (6,0x3880fe06082c00fc0610168078032010), (23,0x8e02700e406102b00ec05a0220100074032014009004400c004), (30,0x35787102300fe06082c015209f03f01e40c203e0168064028011), (48,0x7102300f206082c015e0a904f8160032014)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf582d9803d611ce00f5844c803d60b9200f582bd803d601e600f58431803d6027e00f58609803d602aa00f58467803d601ea0147824f8051e02ee014783e482c3a01eb0d0f007ac055401eb0323007ac0c8401eb0325007ac034c01eb00e5007ac037401eb0c4f007ac0b6c01eb0141007ac25f401eb0873007ac041401eb0451007ac124401eb00f500a3c03dc028f07a900a3c1eec12e101418191805060642014180b38050602d20141835b8050601ea0994809fc0c8c027f0d0f009fc0c84027f0325009fc1224027f0ae1009fc0bdc027f00d3009fc063c027f00df009fc239c027f0989009fc2ebc027f05af009fc2264027f05c9009fc1524027f0313009fc1414027f075f009fc2124027f0cd1009fc04b4027f084b009fc25b4027f0a6d009fc0054027f0107009fc29ec027f0be3009fc25f4027f00ef009fc2fa4027f0ac901e8403ce031e00f38072803ce01be00f38473803ce131200f382db803ce0b6600f385d7803ce0b5e00f3844c803ce0b9200f382e7803ce1a1e00f38190803ce153200f3817b803ce097600f3825c803ce096e00f3810c803ce042e00f38424803ce10c200f38096803ce138e00f380aa803ce003200f384b6803ce1ad200f3801a803ce006200f383d4803ce0f1a00f38253803ce088a00f3824b803ce0d6e00f382f1803ce01e60994809ec16dc027b05b3009ec0bdc027b0471009ec11e4027b0477009ec15a4027b0863009ec0864027b0bd5009ec2f1c027b0d11009ec212c027b0c7f009ec336419a1013b8282804ee189e013b82eb804ee11ce013b8687804ee0d9a013b858b804ee14de013b831482c3a026b02f7009ac1b34026b05c5009ac1704026b05bd009ac034c026b0565009ac11c4026b0477009ac0b94026b0569009ac1a9c026b0cd9009ac16cc026b0603009ac0864026b0b49009ac1fb40b15012f810083172025305030094c12ec025307390094c186c025305270094c1434025307130094c19cc0de900d7858b8035e0c6600d785898035e027e00d780d28035e0f1200d780b08035a024b02bb0092c13bc024b05050092c14c4024b04e10092c33fc024b07cf0092c2e84024b029f0092c09bc1a91011f86878047e0d9a011f85858047e014e011f83238047e01b20b06808dc13d40c9d0115823e804560b6e011582d980456178e0115843180456180a011585bb80456004e011580158324a01770ba9005dc166417fd00b7842c802de0ba200b78499802de057200b786c4802de1b0e0ba0805ac0ae4016b0531005ac13cc0e9100b182e2802c60b8200b182de802c60c0200b18430802c60b6600b182dd802c6178a00b1809482392015f0d8f02e9402b60a2a00ad828c8091a013704e1004dc1fbc0137026f04794024e046a06f08047c1314011f04fd0047c1404011f05030047c13e4011f01c504c0402360b82008d853380236123605c48042c20ac1815008382808020e0a06008384d38020e1356008382a18020e176a0bbc8040c29141781007f8333801fe0a0e007f845a801fe18120640803ec14bc00fb02b30458401ee04b2007b815781b7200ef0135003bc04ec0cc9006f8279801be09c6006f8263801be00da006f85f7801be1742006f869a801be0dda006f8375801be03c6006f8295801be0646006f852a801be15d2006f8395801be1746006f811c801be1016006f813b813da00db04c70036c138c00db04f30036c09bc00db090d0036c200400db080b0036c1bdc00db05cd0036c147400db03230036c1cc400db022f0036c2d5400db02890036c2ec40dd9006b8263801ae09c6006b8279801ae167e006b85d0801ae04de006b80ea81bda00d3065f0034c305c183100498024801a60b96006982e7801a61a3a00698011821fa00c307a30030c12640a79001f818f8007e086e001f81668007e058e001f82178007e0872001f80a38273200370d9d000dc355400370305000dc0b7c003702e3000dc1c0c0037000f000dc1134003705cf000dc11fc003705cd000dc136c0037063d000dc20ac003705d1000dc139c00370227000dc0c7c003702e5000dc172c00370475000dc046c00370125000dc24a400370c0d000dc356c00370777000dc0b74003700ad000dc007c0037001b0030c021400c30a5b0030c218400c300610034c14b4185d006386aa8018e05ca006382e68018e09b60063831e8018e1056006382e88018e09ce006381138018e0b920063844c8018e10ea006384448018e118e0063801e8018e058e0063848b826ba007b05df001ec10d40bb1000d823a8003602ca0da48000c047c0003082b0000c18f4000305cd0000c136c000306970000c0034000305cb0000c11d4000300090000c1724000308990000c1744000304e70000c089c0003031f0000c3554000302e50000c173c000308d50000c1dfc0003077d0000c1f1400030a650000c0004007b00b1001ec00f400c704190031c21a400c703fd0031c264c00c7041d0031c16dc00c7000f0031c00bc00c705bb0031c01fc00c7016f0031c16fc00c70d370031c1ebc00c705c30031c007c00c704b50031c357410ad003d8006800f6023e003d86aa800f605ca003d82e5800f608ea003d83bf800f60002003d8168800f60f8a003d83be800f60c92003d8415800f60c7a003d82e6800f609b6003d834b800f60b9e003d823f800f60db2003d816f800f60b92003d86d6800f6007a006382e18018e0b7e0063842f8018e0b76006382db8018e0b66006385ef8018e001e00638031801a602de006984e9801a6124e006983bb801a617ee006980928232a00c7000f0031c16dc00c705b30031c172c00c705cd0031c02c400c7082b0031c18f400c704db0031c1a5c00c702ef0031c11d400c70d550031c0b9400c706d90031c0b7c00c705d10031c139c00c702270031c0c7c00c705cf0031c1ebc00c70a170031c12d400c7030b0031c1d0400c707430031c367c00c704c90031c075c00c708610031c240c00c70ba30031c023400c70a070031c0b4c00c700390031c232c17ed) (ReplayFast.packedGroup 3 0x13f0016c2124005b0cd10016c04b4005b084b0016c25b4005b01d10016c32bc005b082f0016c1f9c005b0bd50016c1774005b02d50016c2f8c005b04b10016c220c005b08930016c2a04005b002d00a3c1adc028f04a1056f404fe1532013f8275804fe0c5a013f82dd804fe0b6e013f82d9804fe0b92013f82e7804fe1a1e013f817b804fe097a013f810c804fe1192013f8609804fe038e013f8431804fe154e013f80aa804fe18660be2807ac16ec01eb05b7007ac16cc01eb00f5009fc0144027f0053009fc0114027f0be3009fc212c027f06df0424403d60b9e00f58191803d61a1e00f58190803d6064a00f58244803d615c200f5817b803d601a600f580c7803d6031200f582dd803d60b6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8990016c349c005b05c90016c1b1c005b06d70016c1224005b0ae10016c173c005b057b0016c0c8c005b0d0f0016c0c84005b03250016c2a64005b02f70016c0c4c005b04bd0016c1304005b00d30016c0364005b00df0016c05d4005b018f0016c04ec005b05bb0016c03d4005b05b70016c16cc005b0bc50016c13ac005b062d0016c0b94005b) (ReplayFast.packedGroup 0 0x16c239c005b))))
def a3 : List (Nat × Nat) := [(0,0x1c408c03f81820b004f81f80f20610168078032014), (6,0xbc02000f2074030815c06e019), (13,0x6340e204601820b005481840aa03e0168074032011), (15,0x5f02020fe07983040fc078030816c07602d), (22,0x1abc1fc0fc078833c19a0bf0498104074038), (30,0xe7e0fe07c03c80fc078), (36,0x38811e030816c03e019), (48,0x16004001e40e206102d81600a0020), (49,0x1c407f030416007e03c01680ac054), (52,0x7e83e41e40f1072035019e0c506002c0108011), (53,0x7e83e41e40e405802bc15a0a9), (54,0xd6065d07e83e41e80e705802b4152092), (55,0x1ac0cba0fd07c83d01e40e405802b4152092), (59,0xe806ed03881a80d2029), (61,0x2000fd07603ac1b60cd), (62,0x3f41f60f906c82ec132092), (63,0x6af0a083681ac0d404902000fe07103781840be05001e00e0060020), (64,0x7f03f01f20f002080c0040011), (65,0x17481b60d406783341320900420078038010), (66,0x38814004001fc082020), (70,0x32f87140d4066), (71,0x72036c1900c505e027c13a099), (73,0x3c01da0e0068832018a090), (77,0x2000fd07c83d01e00e707203601900c1), (86,0x3a41ce0de068033c19404e), (87,0xe283fc1f204e), (88,0x358071415c09c030817409002e), (90,0x1fe0fd07c83b01b80ad), (91,0x1fe0fd07c83901b80d80608104060020), (93,0x10007f83f41e40e406a033c17c092), (107,0x1d58e066b032e87140f2071027812408203e01e00e0060020), (121,0x1abcc6814107f030017e0b704982000fa04101d00c004001d), (138,0x6340e284781800b604f024c12006102a013c08203e01d80c004000e), (141,0xfd06e027412608c), (143,0xcba57e0e2830012607102080f8078038010007402200e), (146,0x7f83f41f20e406e0334182093), (148,0x8003e01e20ec07203701a00ce066832012608c), (151,0x78833c17c0b6057824c12203a), (154,0x5001f20cd06002fc1760930400104078030), (157,0xd5e65d0e285f81c809304001fc0fa03e), (158,0xd5e63406683201800bf05d824c1220800380104072030), (160,0x357871412607f03b81a80b4037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d300b9c1a2402e704eb00b9c2bcc02e705d500b9c12ec02e704bd00b9c12dc02e704c100b9c1d7c02e7017300d2c1944034b06df00d2c1b94105d01738369805ce0d1201738275805ce036201738579805ce0ebe0173817b805ce030a01738678805ce0ada017382ea805ce06460173825b805ce09f6017383a8805ce154a01738172805ce038e017380e2805ce0382017380e1805ce156e017382b2805ce034a017380dc805ce02f6017382b9805ce0a1601738145805ce09ee0173832f805ce0ce6017280dcc140c037304ff00dcc12e4037304b700dcc13ec037307db00dcc142c0373050d00dcc14940373052900dcc197c037305a50124406c6097601b1842382c6a034b017500d2c33c4034b0b4300d2c15b4034b06d300d2c343c034b04ff00d2c13ec034b050300d2c21c4034b08c700d2c1414034b0cb500d2c338c034b0cb700d2c26b4034b03c300d2c265c034b0b9b00d2c23fc06dd011d80c2804760da6011d83448047609d6011d85798047605ee011d8678804761686011d8687804760646011d84078047609fe011d827d804760a06011d843880476118e011d828280476096e011d810d8047603ce011d856e804761092011d80bd804760fb6011d82858047609ee011d83538047605ca011d82b2804760262011d80d28047618f6011d865a8047619c6011d865b804760f4e011d81e680476023a0b9a80d2c1b4c034b068900d2c13ac034b0af300d2c0bdc034b0cf100d2c2b74034b080f00d2c0614034b04fb00d2c0c8c034b04b700d2c140c034b01e700d2c05ec034b07db00d2c142c034b04f700d2c1a9c034b02e500d2c1594034b017500d2c0364034b052900d2c2c6c034b021b00d2c2124034b0b4300d2c1754034b0d0f00d2c1d34034b04c100d2c092c034b07fd00d2c235c034b025d00d2c2b3c034b02d500d2c161c034b001500d2c205c034b030300d2c0ea4034b0ca901e6406160da6018583448061609d601858579806160baa01858191806160a060185826180616097a0185825b8061609f601858260806160a92018582bc806160cf2018583318061603620185848e80616121601858419806160dbe018583af8061603ce018586448061602f6018583a9830aa030704ff00c1c13ec0307050300c1c21c4030708c700c1c1414030709ad00c1c2634030703c300c1c265c03070b9b00c1c05e41a450181826180606097e0181826e8351a02f706d300bdc130c02f704c100bdc1a2402f704eb0107405de0a0a017785d9805de177e0177835a805de05320177811881cf202e707530631405c60462073c80b7c1b3402df08e500b7c238c02df05bb007a405b60e8e016d867c81d7202d7050300b5c13fc02d704fb00b5c18ec02d703bb00b5c207c199501358570804d6049a01358189804d619f2013582e6804d6064601358687804d6064201358192804d60a0a013582bd804d617520135817d804d60d9a013582e2804d60b82013582de804d60b72013582a9804d6061a01358118804d6136a0135813e804d60ce601358389804d60f7a013582b4804d6061601358176804d6041a0135861e804d602d6013582ff804d6075e013585f5804d60756013580d1804d202d70d0f00b5c0c8402d7048500b5c115c02d700d500b5c038402d700e300b5c039402d7079900b5c1e7402d7000700b5c128c18c101658429805960aa6016581b88059606ca016581b48059606c2016585e98059603460c6480b1c2d5c02c704d303974056e128a015b81098332202b308e700acc212c02b306c700acc04ac0dad0119812680466057a011982828046619f2011982e6804660af6011985d5804660e26011981518046605520119825e8046609860119819180466177e0119835a8046604620119839e80466028e011986948046609b20119817a80466054e0119817680466061601198179804660ad2011982a48046611ce01198363804661a1e0119819080466097e0119825d8046609720119854c804660fbe011980ff804660ace011981008046603e6011980fa8046619ce011984068046619be01198386804660d7a011980ad8046608ee0119859c8046602b201198610804660602011982488046602620119836e804660dae011980d1804661b1a0119809180466148e011984ca804660232036880adc15a402b70cf900adc173402b70d0f00adc1b3402b705c500adc170402b7055300adc26a402b7036700adc2f6402b706c100adc005414150159867c805660b9a015986878056619ce0159854c80566061a015982b48056611ce0159844c80566189e01598190805660d9a015982e2805660b82015982de805660b720159816d8056608ee0159859c805661842015983ea8056601ba015980708056601c601598074805660346015982e38056618e6015980ab805660b66015982ff805661b3201598301805660f32015983ce805660f36015983cf805661a32015984928056609460159822381a9202af0bc700abc2f5402af09cf05e24051e09860147825e8051e03d6014780f481362027f05cf009fc2a64027f0215009fc1754027f024d009fc1414027f057b009fc2ea4027f0549009fc0874027f0213009fc0c8c027f04ff009fc12e4027f0261009fc0b04027f072d009fc04f4027f09bb009fc19cc027f0707009fc145c027f06f5009fc2e84027f05a5009fc0a9c027f0231009fc26d4027f0249009fc1c24027f01b9039d404f60582013d8282804f604fa013d811b804f61742013d814f8161a026b004d0668403d61a1e00f58430803d6003200f58431803d60a0a00f58627803d60bae00f58473803d6064200f582b4803d6146a00f584ac803d614760bfc8016c239c005b06c70016c1b5c005b04890016c2264005b0ae10016c173c005b057b0016c1524005b03230016c343c005b03210016c0c94005b0a990016c0bdc005b03130016c1724005b0d270016c00b401eb047b007ac1ab401eb0bc1007ac04d401eb018f007ac04ec01eb05bb007ac16dc01eb013d007ac16cc17c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x863008ec16cc023b0c9d008ec031c023b011d00b9c05e402e7064300b9c35bc02e703c900b9c06541365011d8369804760646011d854c8047609d6011d808e805ce15e60173811181652026f0d0706844047619e2011d85a1804760ada011d8369804760baa011d8687804760646011d827f8047609f6011d82818047610e2011d8463804760a0a011d825b804760d12011d827580476030a011d85798047605ee011d80b98047603ce011d856e80476023a013780bd804de0632013783ed804de0a1601378186804de09ee0137817d804de0d4e01378016804de05ca0137843b804de11c6013782b2804de1676013780ba804de031e013782d6804de007a01378355804de135e0137809b81a1a02e7) (ReplayFast.packedGroup 2 0xc2c130c030b04bf00c2c225410c50179821d805e6165a086680bac16fc02eb013b02e1405ce05ca0173811280342023b06d3008ec343c023b0323008ec1b34023b04b7008ec13ec023b0b55008ec15dc023b04f7008ec2b6c023b0575008ec16ec023b0199008ec16dc023b))))
def a4 : List (Nat × Nat) := [(22,0xd5e0fe07e03c419e0cd05f824c08203a), (122,0x35798d038a12e09402d815c0a804980e006001f), (140,0x6af07f83e81f20f707883b019e0cd05d02a0126061), (142,0xfe07e03e01980c805b02b013a093), (154,0x2000ff07e03c41d60e006783341900bf05d82b813c09302080f8070019), (155,0x1abc1980b604981fc0fa0790308104076037), (158,0x7f83dc1e20ed07203841bc0d0066832018a093), (159,0x3fc1e20e106682fc12603a), (163,0x1e80b805882b4156093), (171,0x2e8047013c09c04c017008203b), (172,0xd5e0fc070024c0ba01d), (173,0x3fc1f20f6077038419e0bb), (177,0x10007c83d81d00e006c03581900c5), (178,0x1f80c806002d815c0ac04c024c0c204101f00c0052018), (181,0x7142f80fc07c02b8126080036019807602e), (182,0x1800bf05d02b813c093), (183,0xe284b82500b605702a012604c02400e006001f), (184,0x3e81dc0ec075833c19a0aa), (185,0xa002fc14208002080f8078038), (186,0x65d0e285f81c809304001fc0fa03e), (187,0x4001f40f907883a41c80d00678334154093), (188,0x1b0838a0d4), (189,0xfa05d82a813a093), (192,0x38a0f605b82a414c093), (193,0xe285041fc0fc07c03c016c09304001c007803b), (194,0xc680f907382bc126036), (216,0x3f01da0bc05702b012603a), (220,0x1fc0fc07d83c41bc0cf064031412608e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbaf0123c0894048f05af0123c083c048f0c6b0123c0bb4048f0d1f0123c0394048f07130123c19cc048f0b5f0123c0c2c048f05690123c11ac14b9024181f18090609120234811bc0b94046f0aa505a3408d60d7202358687808d610960235852c808d6073e023582e1808d60b7e023582dd808d60b6e023582d9808d6175e023582d7808d614f60235863d808d609f6023580bc808d60a060235827f808d609760235825c808d6096e023585af808d601be023583c5808d60f1a02358013808d60056023582f1808d60bf60235801d8217203e30ce100f8c2a6403e3028f00f8c033403e306b900f8c0c8c03e3031f00f8c2c6403e302f300f8c343c03e3032100f8c0c9403e3050500f8c0b6c03e304b700f8c13ec03e3004d00f8c068c03e305c700f8c163c03e303a100f8c0fac03e3089900f8c197c03e308e700f8c170c03e30b2d00f8c296403e305bf00f8c16ec03e305b700f8c16cc03e30baf00f8c16bc03e30a7b00f8c089403e30af900f8c325c03e302b500f8c2e8403e306b500f8c0a7c03e3081500f8c1bfc03e30c4900f8c090403e301f1039f4089605ea022582758089616be022585e28089601be022583c5808960f1a0225801a8089600620225801380896005606148106c0f04041b01a301e240336063e00cd817b80336019a020d810680896044a02358113808d619f202358685808d61672023582dd808d619c2023582df808d615de023582e1808d6018a02358425808d6034603c48113c0334044f02f70113c1ae4044f08490113c15bc044f00bf0113c0314044f0a990113c0f1c044f04ed064f40896063e0225806680896041a0225817b808960d72022581918089616320225868780896064202258192808960a0a022582618089609720225825e80896096e0225827d8089615120225810a80896109e022582b7808960d8e022582988089611ce022582e1808961606022582df808960aba0225832f808960b76022582db808960b66022581128089e15320227865f8089e167a022786288089e1922022781008089e104e022785768089e09be022782ac8089e17420227826c8089e04f60227827a8089e0ad6022783ab8089e04e6022781538089e101a07f68112c14c4044b02f70112c1ae4044b03230112c1414044b06890112c1dac044b0cdd0112c2e84044b06b50112c209c044b08150112c1c4c044b0a3d0112c0adc044b01fd0112c0804044b0b090112c1564044b07570112c13940cd90215817b808560d7202158366808560a0a0215867c80856051e02158685808560ace02158132808560dfe0215837e8085615ca021582dd80856053e0215815a8085618620ba08106c0bdc041b06b90106c0c8c041b0b190106c343c041b03210106c0c94041b06cd0106c1414041b04bf0106c1304041b020d010ac0854044b07630112c098c044b02450112c06dc044b02230112c33e4044b0d0b0112c1bfc044b06fd0112c2b94044b05bb0112c0a7c044b02b50112c30c417410223817b8088e0d72022382a98088e13320223865f8088e067e022380618088e18ce0223854c8088e1782022382768327a042b06b9010ac0c8c042b0b19010ac0834042b0d0f010ac0c84042b0325010ac0854044708490111c0cfc044700bf0111c2f0404470c110111c2a640447080705804085605ee0215835c808560d9a021582828085619f202158147808561a1602158130808560dfe0215837e808561672021582dd80856053e0215854c8085618620215815a82e82041b05530106c1b7c041b02010106c32cc041b038b0106c2f6c041b00c30106c33e4071901ff835c807fe064601ff8687807fe064201ff8192807fe08ee01ff8243807fe05c601ff8179807fe01a601ff806a807fe03ea01ff8329807fe0b1601ff83f482d2203eb004f00fac014403eb005b00fac0b9403eb031f00fac1ae403eb0d0f00fac0c8c03eb050300fac13ec03eb04ff00fac21c403eb055300fac141403eb04bf00fac12f403eb04b700fac0bac03eb02e300fac0bcc03eb0a8900fac07a403eb084b00fac17f403eb09a100fac310c03eb03e100fac170c03eb087700fac226403eb04e500fac1c8403eb020100fac06cc03eb0c8100fac175c03eb05bf00fac349c03eb099100fac0b4403eb03b700fac156c03eb05bb00fac2a7c03eb020500fac2c4403eb04f700fac30dc03eb01f500ffc090c0d1d01f58298807d6061601f5835a807d60e3e01f58682807d6010e08a080f5c1c4c03d7051100f5c1a3c09ed01e98172807a60fda01e9836f81a0203cf04bf00f3c130403cf06df00f3c1d8c03cf01b703e94079605e601e582438079601c601e580ef8079601be01e5806c8079605c601e58366807960b8a01e582e0807960b7a01e582dc807961a1e01e5819180796064201e5869d8079601e201e58009807960bfe01e585d7807960b5e01e580f180796065a01e585a68079600a20b9480f1c21ac03c705b700f1c16ec03c705bf00f1c170c03c706cd00f1c171403c705c100f1c16f403c705b900f1c17fc03c706df00f1c080403c707e900f1c2f1c03c70cb300f1c19fc19ed001380098290a03bf080301cc4076605920a8280ebc162403af0b3502b6403e60a0a00f98191803e6064200f9852c803e61a7600f98077803e601ee00f9807c8075e11ce01d786278075e07ba01d781ec8075e079201d782eb8075e0af201d7831482a4203a701b700e9c098c049101d18473807460b8601d182df807460b7601d182db807460b6601d184328074614b201d1827d8074602f201d186878074605e201d1862280746182601d1856e80746178e01d1806a8074619f601d1853d8074601be09c880e5c2cf403970bf300e5c2a64039701b704784070e098e01c382718070e03aa06f680d2c0b94034b005900d2c014c034b0be300d2c1fe41789019982b3806661782019983a7806660dbe0be280cac121c032b004500cac0314032b061f00cac037c032b078d00cac1e2c032b002700cac00ac032b003500cac00c411a1) (ReplayFast.packedGroup 3 0x24782428091e008e0234811bc0f94046f03b1011bc0dcc046f004d011bc1214046f09c9011bc037c16bd021d827282e4a03e30a9900f8c033403e306b900f8c0c8c03e3031f00f8c2c6403e302f300f8c343c03e3032100f8c0c9403e3050300f8c13ec03e304ff00f8c21c403e3055300f8c130c03e304bb00f8c0b6c03e304b700f8c130403e3056f00f8c2bbc03e3020d00f8c0c7403e3028f00f8c31ec03e3023700f8c090403e301a300f8c07c4043b05c7010ec1b5c043b058f010ec0e84043b03eb010ec084c043b021d0123c3094048f08990123c197c048f099b0123c239c048f00190123c170c048f0a590123c21dc048f05bf0123c17cc048f05bb0123c189c048f05b70123c16cc048f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b700f8c13ec03e30a9900f8c07c4048f05310123c13b4048f076b0123c2a6c048f0ba10123c1ad4048f055d0123c197c048f08150123c07ac048f068f0123c2a74048f02290123c1864048f02ad0123c2124048f070f0123c3264048f02490123c0b5c048f021d0123c091c04b303c1012cc067c078d0247811b8091e033e024781d58091e06da) (ReplayFast.packedGroup 1 0xf8c033403e306b900f8c0c8c03e3031f00f8c2c6403e302f300f8c343c03e3032100f8c0c9403e3050500f8c140c03e304ff00f8c12ec03e3))))
def a5 : List (Nat × Nat) := [(9,0x9601b009a03c01800b405201d), (102,0x3e41e20cf049820408203f), (124,0x7142fc0fe07c033012608002f013c07c005), (202,0x74006002000e405e02a010406e01f00e804801c004), (204,0xba010107e03e41e00cf06002bc13e093), (210,0xba00ad0498184082021), (225,0x3e41d00e705802bc15a0a9), (229,0x18d01fc0ee06782d81600af056824c08203f), (232,0x1c08afc1c506002f015e0ad04980f807803a01c00dc040019), (233,0x7703841a00cf065031815e09f), (235,0x7f03e019e0c5058024c102041), (236,0xfd07883b81c80e10680314160093), (239,0x4b015809303600f0060023), (241,0x4781f20f1070833c1620ac04e024c1220540278104058004), (242,0x38a14107c83c41c20cf05882b012606c026810405201d), (243,0x10007883b81d00e1068033c1800be054027c126030), (244,0x7c838419e09f049810404201d), (245,0x8003f41f20f107703a01a80d0067832018a084), (248,0x1f20f1070033c16c09e049820408203a), (250,0x7c83c419e0b104f824c10204101f00a404201d), (255,0x2800f9078833c16209302080f805201d), (262,0x3f01c00b60498204082036), (266,0x10007f83e41e20cf04f824c08203f), (270,0x2000f907a03c4192099), (273,0xfe07c830015c09304801f808203f), (274,0x5d006002f417607202f015008203e01b80c004402000f804801c004), (275,0x7f03e41c009e049820408203f), (282,0x380180093030010407c03c01b80c004001f), (283,0x1fc0e006002b013009303f017808203e01b80c003e00e), (288,0x3f01c00c0049818008203e01b80c004001f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f38687807ce064201f38192807ce0d9a01f382a9807ce0a0a01f384e4807ce112601f3800c807ce03e201f382d9807ce195e01f385f1807ce178a01f385f2807ce040201f38226807ce10d601f384cd807ce10c201f3868b807ce13a201f38472816ea03e30d0f00f8c006403e306cd00f8c171403e305c100f8c16f403e305b700f8c180403e305bb00f8c080403e30af7041c407760d9a01dd82e2807760b8201dd82de807760b7201dd82da807760d7201dd868780776097601dd825c80776096e01dd81af8077606e201dd85ea80776175a01dd8244807760b6601dd82fc8077616be01dd82db8077601be01dd82dd807760b7e01dd857b8077614de01dd82e18077614f601dd8538807760f1601dd83c680776004e01dd8015807760bc601dd801d82652037b06cd00dec1714037b05c100dec16f4037b05b900dec16d4037b06b900dec0b94037b004700dec012c037b07ed00dec0c9c037b0d8100dec1f9c037b0cad056c40466019a0119835c8046606460119818f80466163201198179804661a1e0119819080466064a011982a980466097e0119825e8046603e20119808c806f615de01bd8106806f6037a01dd81728077600b601dd85a380776008e01dd861e80776009601dd84d08077609a201dd827880776066a01dd829a807760e4201dd81d580776040201dd82b48077605a201dd85a580eda037b06b900dec343c037b0c7b00dec11f4037b04fb00dec05e4037b024100dec2d7c037b01a300dec037c037b05c700dec0e84037b089900dec239c037b05c300dec2964037b05bf00dec33a4037b05bb00dec16bc037b05b700dec16cc175d011980f880466019a0119835c8046606460119818f80466163201198179804661a1e0119819080466064a01198366804660b8a011982e0804660b7a0119829880466046e0119808c806f6071a01bd81e0806f610c601bd8301806f6073a01bd863d806f6009a01bd82dd806f60b6601bd82df806f615ee01bd8537806f6175e01bd82e1806f60b5e01bd853d806f6037a01dd85aa80776043a01dd84df807760cb201dd86108077601be01dd84428077612c6099480dec218c037b05bb00dec16fc037b05c300dec239c037b06c700dec1b34037b06b900dec29bc037b0c3100dec2bdc037b05c500dec1704037b05bd00dec180c037b05b300dec0e34037b004d00dec0334037b032300dec0c7c037b0b1900dec343c037b0c7300dec31e4037b037900dec2aac037b056900dec037c03fd0119811b804660a62011980f88046608fa01198066804660d720119819180466063e0119858c8046605e60119868780466064201198192804660aa60119808c806f617ae01bd811a806f604b201bd863982d1a02330471008cc08dc0233028f008cc14c4023301f1008cc11f4023306b9008cc1a24023300cd008cc0c8c0233031f008cc2c64023302f3008cc343c02330321008cc0c94023304bb008cc12dc023304fb008cc339c02330c21008cc016c023300d9008cc037c023300e1008cc038c023300e7008cc03a4023300b3008cc210402330bc7008cc197c023305b3008cc16dc023305bb008cc16fc023305c3008cc239c023306c7008cc01e4023304f7008cc07ac02330283008cc31e4023306b5008cc0aac02330727008cc05c40233011900dec1ca4037b04f300dec07cc0fbd00798421801e61082007985e3801e60b66007982db801e60b76007982df801e60b8600798473801e60bea00798282801e60726007982eb801e606460079825b801e609f60079832f801e6051e0079858c801e605e600798366801e60b8a007982e0801e60b7a007982dc801e605f200798139801e6151e00798472801e60e26007981c4801e604f6007985d0801e60bca00798114801e6053e0079803c806f6176e01bd8409806f60d3601bd80ee83662016704610059c0a3c016705310059c0c8c01670b190059c0bcc016706cd0059c1714016705c10059c16f4016705b90059c16d401670d0f0059c0c84016705050059c12ec016704b90059c12dc016701bd0059c1524016705790059c093c016702730059c2a3c0167021d0059c1c4c0167030f0059c09ec016701df0059c2e8401670bad0059c0a7c016708130059c2024016704d10059c138c016702e90059c1f8c016705690059c28cc016700b30137c080404df08390137c008c04df06e50137c2ae404df095f032b406f608c201bd8147806f60a6201bd8344806f6064601bd858c806f605e601bd8687806f6064201bd8366806f609fe01bd825d806f6097201bd825b806f609f601bd8137806f616aa01bd827b806f60b7601bd8581806f60a1e01bd82db806f611ce01bd80f5806f616ae01bd82d9806f6131201bd817e806f6037a0277818a809de175e027785f1809de1076027782d7809de002a02778543809de113e0277860a8178a04df028f0137c14c404df06890137c0c8c04df0b190137c0bcc04df0d0f0137c0c8404df04bb0137c12e404df04b70137c0a0c04df0c730137c1a3c04df06b50137c0aac04df02310137c1c9c04df01710137c346404df04f30137c1f7c04df00330137c080404df03750137c24ec04df037b0137c240404df08a90455408de0a62023780f8808de08fa02378066808de0d7202378191808de063e0237858c808de05e602378687808de064202378192808de0aa602378424808de18f602378123808de046e026f82a4809be1722026f85a4809be046a026f85af809be033e026f806f809be07aa026f85f6809be12be026f8077809be1072026f800c809be040203bc811bc1ae4046f0d0f011bc31ec046f0531011bc0334046f0323011bc0c7c046f0b19011bc0bcc046f0321011bc0c94046f0553011bc0964046f019f011bc2f24046f0577011bc34ec046f0579011bc2a3c046f021d011bc08dc04df08390137c006404df020101de409660d7202598191809660aa60259825b8096609f60259854f80966046a0259827b80966008e0259810e82682048f03c10123c067c078d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b5012cc343c04b30237012cc26ac04b305b3012cc005404b305b7012cc1e0c04b30b0b02dd408a604a20229835c808a6090a02298244808a6090e022982c7808a6075e022981c2808a60aba0229840a808a60fe602298139815d203e7025100f9c0c7c03e706b900f9c0c8c03e70d0f00f9c0c8403e7032500f9c1b3403e700db00f9c07cc04530229012cc08dc04b305b3012cc16dc04b305bb012cc16fc04b30a6f012cc29c40b850237865782f12045303030114c343c045303210114c140c045304fb0114c26e40453044d0114c0bfc0453048f0114c345c0453059f0114c29c4045302fb0471407ce01be01f3806d807ce01ba01f38011807ce019a01f3835c807ce064601f3818f807ce1632) (ReplayFast.packedGroup 2 0x318687800c60d9a0031816d800c60b6e003180f8800c60b76003182df800c615ee00318537800c60b8600318473800c6189e00318538800c61312003183c6800c60f1600318013800c600560031801a800c600620614812cc1b3404b305c5012cc170404b305bd012cc16e404b3))))
def a6 : List (Nat × Nat) := [(24,0x17e438a11e07882c412603e01b808003e01d), (60,0x38a12c08003fc1fa0f9078833c19209e04980f007601e), (89,0x38a13a09b04b025011e08804001fe0fd07c83c41c00cf06002d813c09302f00f807803b01c00dc04001f), (140,0xf9078838019e0b604f024c102041), (222,0xf9078838418009e049810404201f), (238,0x3f0180098049810407c037018008003e018), (248,0x17e438a0f1058824c03e00f), (249,0x14107e03e41e20e1067824c10204101b808003e019), (276,0x10007e03e41e20e1067824c08203d), (283,0xba00f9070830012601c), (291,0x3f81c00b60498204082036), (300,0x1c508803e41c20c004e024c120030010007c038008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b0145c06a403d5012d8087804b619f2012d8424804b60d72012d8687804b61072012d8191804b60642012d8192804b6037a012d8128804b609f6012d80bc804b60212012d826f804b6019a012d818f804b61632012d8179804b61782012d8608804b60082012d8085804b60352012d809680a2e06f6028b841b80a2e06d2028b82d7800820353025100d4c2c64035304bb00d4c12dc035304fb00d4c09c40353029900d4c1ad4035304f700d4c08c40353025b00d4c1a14035306e7039c404b6019a012d835c804b60646012d818f804b61632012d8179804b61a1e012d8190804b6064a012d8282804b6096e012d827d804b603d6012d8382804b61766012d817f804b60af6012d852682b6202170273049040426025a0109867d804260b9208988020c137c008302570020c1fdc0083021d0020c2e7c0aad00218243800860d72002186878008609760021825c80086096e0021823c80086089a0021806a8008601ba0021806f8008613da0021844980086004205e28005c2c8c00170afb0005c002c008302d10020c1b2c0083058d05ea400a614e20029825d800a609720029825b800a6008200298085800a61126002983c5800a614fe00298084800a6093a00298225800a6132a002980148178a023306cd008cc29bc02330d0f008cc16fc023305c3008cc29c402330b0b008cc2c1c02330041008cc224c02330a8503c54043e019a010f835c8043e0646010f818f8043e1632010f81798043e1a1e010f81908043e064a010f83668043e0b8a010f82e08043e0b7a010f808c8043e021e01a981c6806a610c601a98301806a6073a01a980de806a60b7601a982d9806a6175e01a982df806a615ee01a98537806a6195e01a985e2806a60b5e01a982e1806a614f601a98243806a619ee01a9806f806a6008201a9860d806a60d2201a9858582c1a021f01190087c0944021f00cd0087c1ae4021f03230087c0c7c021f0b190087c343c021f03210087c0c94021f06cd0087c1714021f05c10087c16f4021f05b90087c16d4021f010f00d4c21040353084900d4c0984035301a90145c0b94051707ed0145c360c0517026f02c5406a60d7201a98687806a60d9a01a985e3806a60b6601a982db806a60b7601a9857b806a604ee01a9836a806a60b5e01a98421806a605e601a982e2806a60b8201a982de806a60b7201a982da806a60352028b84cf80a2e090e028b85af80a2e01b2028b807280a2e0512028b84d380a2e16160b068144c2f1c051305b30144c16dc051305bb0144c16fc051305c30144c239c051305050144c0e4c051305d70144c1b54051305af0144c0bcc051306cd0144c1714051305c10144c16f4051302070144c08040513038b0144c241405130bfd0545409de0daa027782d7809de0d9a027782e2809de0b82027782de809de0b72027782da809de169a0277858e809de134e0277810080e2a035306cd00d4c1ae403530bc700d4c16cc035305b700d4c16ec03530af700d4c1b54035305af00d4c2104035305c500d4c1704035305bd00d4c16e4035305b500d4c343c0353032300d4c1fac0353026f00d4c269c03530b4d00d4409be096e026f827d809be0fce026f8656813da035306cd00d4c1714035305c100d4c16f4035305b900d4c16d4035309a300d4c1ae403530d0f00d4c269c0353087d00d4c0bfc0353025500d4c2934071d010f808c8043e019a010f835c8043e0646010f818f8043e1632010f81798043e1a1e010f81908043e064a010f83668043e0b8a010f82e08043e0b7a010f82dc8043e0b6a010f825c8043e037a010f8087806a60a6201a984e0806a60352026f811b809be0b66026f82db809be03e2026f82dd809be0b7e026f858b809be14de026f82e1809be14e2026f80f9809be1356026f812c809be09ca026f812b809be043a026f82b8809be173e080c812cc1ae404b30d0f012cc1b3404b30b0b012cc29bc04b305bf012cc170c04b30a71012cc171404b305c1012cc16f404b305b9012cc16d404b3099d012cc315404b3004104e4407ce0b6e01f382dd807ce0b7e01f382e1807ce11ce01f38282807ce070601f382eb807ce05e601f38366807ce0b8a01f382e0807ce0b7a01f382dc807ce0b6a01f38103807ce040201f383f4807ce0ad201f38300807ce133a01f385fe82e220353011900d4c1ae40353032300d4c343c0353032100d4c0c94035301bd00d4c043c0353053100d4c27040353047100d4c03340353031f00d4c2c64035302f300d4c154c0353048700d4c2d7c035300db00d4c037c0353003100d4c16cc035301a900f9c041403e7001500f9c006403e70be300f9c081c03e7020100f9c1fa403e7056900f9c2f4c03e7086100f9c213403e70d7b00f9c16ec03e70aab00f9c170c0b7d01a9835c806a6064601a9818f806a6163201a98066806a61a1e01a98190806a6064a01a98179806a6090e01a985af806a601be01a98018806a60b6601a9806d806a6021e01a9818d806a6060a01a98189806a6062e01a980f9806a617c601a983f4806a617aa01a98011806a6137201a984e4806a612c601a984f8806a6091e01a9807d806a6025a01a983d6806a60352077480f9c1ae403e7032300f9c343c03e7032100f9c0c9403e702f300f9c121c03e70b5f00f9c037c03e7003100f9c16cc03e700e500f9c038403e700d900f9c11c403e70b9500f9c03f403e70b7f00f9c21ac03e7020300f9c07ec03e7056900f9c281402dd00fd8687803f616ce00fd807e807ce11ce01f38536807ce131201f385d7816ba021f02510087c0334021f06b90087c0c8c021f031f0087c2c64021f02f30087c343c021f03210087c0c94021f05030087c12fc021f04fb0087c08a4021f0b5f0087c0364021f00df0087c07cc021f01dd0087c237c021f04e50087c1fa4021f02570087c15c4021f02d10087c0964021f00310087c16cc021f0be30087c2f04021f00150087c2bec021f02610087c2d9c021f00fd0087c043c04df059f0137c29b404df05490137c20dc0b5d) (ReplayFast.packedGroup 3 0x2af819180abe097602af825b80abe172202af827a80abe0aee02af854780abe043a02af837282ae20517033f0145c067c0669012d835c804b60646012d8687804b60642012d8192804b6021e012d867c804b60336012d8650804b203370bc100cdc0cec0337019b019f404b604a2012d8087804b609be012d867c804b6063e012d835c804b60646012d8687804b60642012d8192804b60a0a012d825b804b609f6012d8145804b61782012d8608804b6025a02af808580abe1a7602af807780abe035202af81e480abe03d602af82bd82eca051702510145c137c05170cf90145c0c7c051706b90145c0c8c051704b70145c13ec0517069d0145c0cfc0517055d0145c066c0517033b0145c14c40517))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb190157c0bcc055f05530157c12dc055f084f0157c0e8c055f06c70157c239c055f05c30157c2964055f0b030157c16fc055f055d0157c197c055f05bb0157c16dc055f05b30157c2ebc055f05af0157c0abc056707010159c2fb4056700210159c2f54056709910159c29f40567027500f540abe109e02af836380abe11ce02af858180abe0a62) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8490157c04b4055f028b0157c012c055f06b90157c0c8c055f0d0f0157c0c84055f03250157c066c055f04fb0157c05e4055f01090157c137c055f00cd0157c0c7c055f) (ReplayFast.packedGroup 0 0x55f010f0157c33e4055f))))))
def a7 : List (Nat × Nat) := [(5,0x2e815f82200e105c02dc126050018007402200e), (16,0x57e060024c0bc04101f00c004001f00e8064022004), (20,0xd5e57e088824c0dc054028013c07c02000f804401c004), (32,0x10007c83d01e20e105b8264126090), (126,0x5d00e2847819e09302880f806e02000f807402200e), (132,0xd860fe049817c09e01f), (133,0x1fa0f907883841920b8), (135,0x7c83c419e0b604f024c102041), (140,0x32e95f838a09301f00c004001f00e804401c004), (150,0xf9078838419e09e0498240102041), (205,0x7f03f01f20c00498240102041), (212,0x10007e83e41e80f1074838419e0c80628270126090), (249,0x5f907c83c41c20b104e024c12206402f013c07c037010007c03800e), (300,0x32e827013009302080dc06002000f807002200e), (311,0xf907883901c20c50600274126091), (315,0x7882c413c093027807801e004), (324,0x9703c416209e04982440c804f01f00dc03c004), (325,0x3f81c00930480204082010), (343,0xf9078833c13c09304802040fc041)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x898159802260b76008982df802260b8600898473802260d8e008984278022604ca00888159c0384056700d90159c0bac056705b70159c218405670a350159c16cc056708230159c28cc05670be30159c1154056700170159c226c05670baf0159c1e04056705af0159c11240bc5008981478022606460089858c802260e7600898179802260d9a0089828280226096e0089827d802260b7e00898618802260b860089832f8022611ce008983e9802260d8e0089844c802260d6a0089836b8022605560c228043c0084010f00cd0043c1ae4010f03230043c0c7c010f0b190043c0bcc010f0d0f0043c0c84010f03250043c1b34010f05c50043c1704010f05bd0043c16e4010f05050043c081c010f06df0043c0804010f02050043c15a4010f00870044c0eac011305ff0044c21ac011303a50044c0eb4011303990044c19ac0113019f0044c2ebc011305b70044c175c011303b10044c16bc011305bb0044c33e401130c810044c16fc01130af70044c180c01130c350044c170c01130b1d0044c0174011300e50044c239c01130bfd03d44021e0d72008781918021e063e0087858c8021e05e6008780668021e0042008781008021e040a008781038021e0ad2008781598021e0ab20087836f8021e0d9a008782e28021e0b82008782de8021e090a0087804380226011202b9806e80ae601b602b9807280ae6057202c1802d80b06033e02c1815d80b06048e02c1843180b060c0602c1864080b06190602c182dd80b060b6602c180e480b0606f202c185ea80b061a1a02c185ac8239205770d0f015dc140c057704fb015dc13fc05770871015dc130c057704bf015dc33e4057704df015dc0ef40577084f015dc19b40577043d015dc1b1c05770a99015dc239c057708a1015dc21dc05770b03015dc0ba40577005f015dc17cc05770d47015dc0a840bed02b9868780ae60a0602b9827d80ae609fe02b9843880ae60a0a02b9854f80ae607c202b981e080ae6109602b982fe80ae6076e02b982eb80ae609be02b982e180ae610ee02b9833680ae60b7e02b9854c80ae60b7602b9858882282011300870044c1214011306b90044c0c8c0113031f0044c2c64011302f30044c0334011300210044c0804011302050044c081c011305690044c0acc011305310044c11dc011305590044c1b7c01130d0f0044c0c84011303250044c130c011304bd0044c07fc011300d50044c016c011303c10044c0dfc011304df0044c13d409b10087835c8021e06460087818f8021e1632008781038021e0ad20087822b8021e090a008781798021e019a008780108021e0402008781028021e05660087823b8021e0366008781898021e15760087836f8021e05b2008786878021e0642008781928021e0aa6008782828021e0d320087815d8021e00ba0087815c8021e01ca0087804380226011202c185af80b0603fe02c184db80b06147602c1817280b0600b602c1867580b0605a202c1854480b060a9e02c1838580b06153e02c181f080b06179602c182fa80b06187602c1816a80b060bae02c182f280b060f2a02c1825581e6a05770207015dc15a405770457015dc1214057701b3015dc0804057706df015dc0bcc057706b9015dc0c8c05770d0f015dc0c8405770325015dc1b34057705c5015dc1704057705bd015dc154c057704bf015dc12ec057704b9015dc12dc057704c1015dc0edc05770601015dc21840577039b015dc016c0577019f015dc16cc05770c1b015dc16ec05770999015dc2ebc057700e1015dc2bdc057707b5015dc320405770c83015dc16bc0577065b015dc087c057701c9015dc2a6405770363015dc2094057709e702f140ae60d7202b9819180ae6063e02b9858c80ae605e602b9806680ae6004202b9810080ae6040a02b9810380ae60ad202b9815980ae60a6202b9836f80ae61a1e02b982a980ae60a0a02b9802e80ae6114202b9841180ae6153202b9854e80ae61a0a02b9803a80ae60afe02b9815680ae6174202b9835a80ae60aba02b9818480ae60d1e02b9864a80ae6033e02b9835580ae60cd20bc88159c06cc056706df0159c1ae4056703230159c343c056703210159c0c94056704bf0159c13040567056f0159c33e4056707b50159c320405670c830159c08340567021f0159c0b9405670ab30159c2a6405670b5f0159c03940567010f0159c0abc0567005d045040abe0aa602af81db80abe0346099a8096c2c74025b0071033d4043e0756010f80d180eba004300cd0010c1ae4004303230010c0c7c00430b190010c0bcc00430d0f0010c0c84004303250010c140c004304fb0010c13fc004308710010c12ec004304b90010c12dc0043010f0010c1a6400430cf90010c137c004308490010c0084025b02070096c0804025b02050096c15a4025b05550096c1564025b04770096c05b4025b057f0096c19b4025b056f0096c08a4025b0d270096c06f4025b026f0096c0354025b08990096c037c025b00e50096c239c025b05c30096c2cb4025b0a590096c21dc025b05bf0096c078c025b05f30096c16ec025b05b70096c2184025b05b30096c0064025b0d7d0096c2984025b07850096c2ebc025b0b7b0096c01cc025b05af02f140086021e0021867c80086063e0021835c80086064600218687800860642002181928008609760021825b8008609f6002180cd800860a620021809680086055e002180cf80086153e0021801080ace172202b3827a80ace09ee02b3854780ace043a02b3837282ae20043012d0010c0abc0043019f0010c0e7c0043084b0010c170c004305bf0010c16ec004305b70010c16cc00430baf0010c16bc004306b90010c2964004303230010c12dc004304fb0010c2a7c0043065f0010c15740043010f0010c33e4004308490010c0a2c0043004b0010c343c004303210010c0c940043019b0010c05e4004301090010c137c004300cd0010c0c7c00430b190010c0bcc004305530010c0dfc004307010010c0084056709a10159c264405670a7d0159c09d403d5) (ReplayFast.packedGroup 3 0x3210044c0c94011304b70044c13ec011303050044c016c0113019f0044c068c01130cdf0044c0ae40113073b0044c07bc011300890160c035405830c210160c0bd405830a990160c2a6c0583055d0160c197c058307d30160c09cc058306b50160c13dc058302310160c0784058309b50160c359c0add00898043802260d720089819180226063e0089858c8022605d60089868780226064200898192802260e760089823b802260042008980668022601b20089804480b0619f202c182b780b06077a02c1814580b0609e602c1800b80b0613f202c1835980b06151e03d4815cc07ec0573056701d84022605d60089819180226163200898179802261a1e008981908022609760089825c80226096e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c1804380b061a1e02c1819080b06064a02c1839d80b0603de02c1817980b06096e02c1827d80b060afe02c182ae80b060cbe02c183e980b0604e602c1835a80b0609ee02c1811880b0603c202c184da80b061ace019a8044c11dc011302eb0044c021c011300210044c0334011306b90044c0c8c0113031f0044c2c64011302f30044c343c0113) (ReplayFast.packedGroup 0 0x2c1835c80b06064602c1818f80b061632))))
def a8 : List (Nat × Nat) := [(16,0x3e41e20cf04f024c102041), (67,0x3e41e20cf0498244102041), (68,0x25c0f9078833c1260810308104058029), (135,0x3f01c00ac049820408202c), (150,0x2bf04b812604f01f00ec06e03001780b4052004), (343,0x3f01c00ae049820408202e), (345,0x6340a084b816c0ae048022810c084028013c08a03e01c00c0052020), (348,0x78833c1620af04f824c0fc02c), (349,0x1c509703f41f20b7057029012607e01f00c005a029), (352,0xf9078833c1760ae054024c102041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8982b3802260112025f80cd8097e0a62025f80db8097e0522025f81898097e062e025f825f8097e096e025f827d8097e0982025f834e8097e0516025f832f8097e0ec6025f82b08097e0442025f83498097e035201ea80ffc038c03ff01f500ffc1ae403ff032300ffc343c03ff032100ffc0c9403ff031f00ffc2c6403ff02f300ffc033403ff008700ffc001c03ff002100ffc0bac03ff02ef00ffc1cec03ff056700ffc022403ff019b00ffc14c403ff01b700ffc0a4403ff045700ffc121403ff031300ffc0c5c03ff04bf00ffc12dc03ff04fb00ffc130403ff01ff012fc001404bf02fd012fc2d9c04bf084b012fc1d8c04bf0221012fc1a4c04bf01a900f54001601b20005835c800161a1e0005819080016115200058071800160d9a000582e2800160b82000582de800160b72000582da8001609760005825c80016096e0005805c800160b5e0005849d80016001e00058623800161106000585358001608aa000580028097e175a025f841b8097e043a05f880ffc14c403ff032300ffc2c6403ff02f300ffc12dc03ff04fb00ffc328403ff0b9100ffc2a7c03ff02cf00ffc0f5c03ff065f00ffc15ac03ff030f046e407d60d7201f58191807d61a1e01f58190807d6064a01f5818f807d6163201f58179807d6019a01f58043807d6000e01f58010807d605d601f58177807d60e7601f582b3807d6011201f580cd807d60a6201f5825d807d6097a01f5825b807d6098201f58172807d603ea01ff8164807fe172201ff827a807fe0dca0754805cc228c0173089b02f140226090a0089823b802260d72008986878022606420089825d8022609720089825b80226060a0089802d80226033e0089866f8022605160089806a802260746008984278022601b2008983638022611520089844d80226114600898473802260bc6008982e1802260b5e008982df80226175e008982dd802260b6e05b28003c11dc000f02eb0003c0334000f06b90003c0c8c000f031f0003c2c64000f02f30003c343c000f03210003c0c94000f00070044c0394011301ff0044c0224017302c1005cc0b3401730c21054c4022600420089835c8022606460089818f8022616320089868780226064200898192802260d9a008982e2802260b82008982de802260b72008980fd802260572008982ff80226033e0089811b80eaa000f00870003c0084000f06b90003c0c8c000f031f0003c2c64000f03130003c0c5c000f0d0f0003c0c84000f03250003c1b34000f05c50003c1704000f05bd0003c16e4000f04bf0003c12dc000f04fb0003c1304000f00890003c001c01730291005cc07ec01730567005cc06dc0173032d005cc17fc017303ab005cc066c01730763005cc304401730caf005cc094401730221005cc1a4c017301a900f54001e05d6000780438001e00420007835c8001e06460007818f8001e1632000786878001e0642000781928001e096e0007827d8001e0e76000780f78001e0172000782688001e09e6000780cd8001e19f2000781478001e04ca000780038097e059e025f81698097e13760a9e8003c097c000f02cd0003c0384000f00d90003c021c000f06b90003c0c8c000f031f0003c2c64000f02eb0003c343c000f03210003c0c94000f073b0003c0bcc000f06cd0003c1714000f05c10003c16f4000f05b90003c16d4000f04ff0003c12e4000f057b0003c1524000f024d0003c0b4c000f080d0003c0b7c000f030b0003c1ad4000f026d0003c15c4000f02310003c1694000f02490003c0b5c000f02dd0003c1a44000f032f0003c0cc4000f09a50003c0174000f0007038f40b760d7202dd868780b7613f202dd83e180b76077e02dd81da80b7600ba071e805cc097c017302cd005cc0624017300e9005cc0384017300d9005cc0bac017302c1005cc1ae401730323005cc0c7c01730b19005cc021c01730d0f005cc0c8401730325005cc1cec017301ef005cc0084017300cd005cc0bcc017304ff005cc12e4017304b7005cc13ec017302dd005cc0c2c01730273005cc0a5c01730271005cc1ad40173026d005cc0a74017302cf005cc08c4017305a5005cc0b7c01730263005cc0924017302d7005cc096c0173019b005cc33e4017300b90170c33bc05c307590170c070405c302a7037f402e6153200b9823e802e60d7200b98687802e6064600b98180802e6047200b98170802e613f200b98348802e6067600b98197802e60cf600b984ee802e61a3200b98176802e601720a0e8170c2a6405c303bf0170c0ed405c303d30170c19ec05c309dd0170c346405c302ed0170c02e4141d025b82988096e04b60d02816fc1ae405bf0d0f016fc0cd405bf03b7016fc0f2c05bf001704fc40b76064602dd858c80b7603de02dd816980b76153e02dd834e80b76137602dd859782f0205a704b70169c13ec05a7055d0169c197c102902cf813980b3e04e204f6812fc021c04bf06b9012fc0c8c04bf031f012fc2c6404bf02eb012fc343c04bf0321012fc0c9404bf073b012fc008404bf00cd012fc0bcc04bf04b7012fc13ec04bf02e5012fc07d404bf025f0167c0b24059f028f0167c153c059f04f10167c08f4059f062d0167c1f4c059f02730167c09c409ed02cd817580b36058202cd854c80b3608fa02cd804380b360d7202cd819180b36063e02cd858c80b361a1e02cd819080b36064a02cd839d80b3608ee02cd801080b36019a02cd817980b36096e02cd827d80b3603fe02cd806a80b3605ca02cd812f80b36051e02cd82a780b36047a02cd83e980b3604e602cd813880b360d6a02cd827b80b36058e02cd816480b36138602cd827881a8a059302e50164c0dfc059307ed034140b1e0a6202c782798362a04bf0021012fc0b9404bf0a89012fc0b0404bf0087012fc1ae404bf0323012fc0c7c04bf0b19012fc343c04bf0321012fc0c9404bf073b012fc12dc04bf04fb012fc066c04bf075b012fc14c404bf04f3012fc2cbc04bf0a8f012fc137c04bf0685012fc13dc04bf0a7d012fc097c0d05) (ReplayFast.packedGroup 3 0x1ff81eb807fe076e01ff81bf807fe002e0b9480fac2c6403eb01fd00fac0bcc03eb008900fac0edc03eb037f00fac0f2c03eb001700fac003c102d00898271802260a62008985cf8022604ea00898409802260a0a0089825f80226096e0089827d80226098200898128802260cde008980f580226048a008985d980226051e008983b180226145600898104826c2000f00cd0003c1ae4000f03230003c0c7c000f0b190003c0bcc000f0d0f0003c0c84000f03250003c11dc000f00070044c1214011301f50044c022403ff01ff006a402260d7200898191802261a1e0089819080226064a0089818f8022616320089817980226019a0089804380226000e008980108022605d600898177802260e76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ff8425807fe0bfa01ff81db807fe041a01ff82eb807fe10ee01ff85fe807fe002e098480fac0c8c03eb0b1900fac07f403eb02f300fac343c03eb053100fac07d403ff0ca100ffc2e4403ff084b00ffc0edc03ff03d700ffc2d9c03ff00170695407d6064601f5858c807d603fa01f58271807d605e601f58687807d603ea01ff82a4807fe0216) (ReplayFast.packedGroup 1 0x7fe0d7201ff8687807fe0a0601ff827d807fe09fe01ff8438807fe0a0a01ff816d807fe07c2))))
def a9 : List (Nat × Nat) := [(2,0x28210007c83d01e209c049814008203001680a4040011), (3,0x3e41e20cf0498204082029), (68,0x10007e83e41e20e1067832018a0a904f824c12004f), (92,0x57e088022810c084028013c06002d0148080022004), (250,0x71422010007e83e41e20cf054827c12609003000b4040011), (255,0x25c0fc07002d815c093040818008203e01800b4022004), (301,0x4001fa0f9075838419a0bc), (355,0x2000ff07e83e41d60ad), (356,0x7c8270126090030010404201c), (359,0x3e41e20e906a033018a084), (361,0x8003c41d00e4067831415a093), (367,0x2200e006402b81260900300104052020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6580cd8019600ca006780858022200cb031f0032c001c00cb05690032c138c00cb06b90032c0c8c00cb0d0f0032c0c8400cb03250032c06fc00cb0c110032c2e7c00cb02750032c021c00cb019b0032c204c00cb00670032c121400cb00650104c2c64041302030104c0334041302f30104c1414041304bb0104c12f4041304b70104c1304041302090106c1524041b05790106c08bc041b06e50106c1574041b0c750106c09ec041b0ba10106c276c041b051d0106c091c041b07450106c2d7c041b04d50106c0b94041b005b0106c0144041b07550164408260412020d835c808360646020d8687808360642020d819280836010e020d80cd80836000e020d82b48083604ea020d818f808360a0a020d825b8083609f6020d80f5808361766020d82bd80836153e020d80cf815da041306b90104c0c8c041304b70104c13ec0413024d0104c197c0413024f0104c2a7c0413019f02bb406fe0d7201bf8191806fe063e01bf858c806fe000e01bf82b4806fe03fa01bf8271806fe004201bf8687806fe064201bf8192806fe09fe01bf827d806fe051e01bf8104806fe0a6201bf8160806fe034601bf85cf806fe045e01bf8128806fe047a01bf8391806fe037e054e8104c0084041302650104c0a3c04130cf90104c019c041304850104c0194041300070104c15a4041300870104c0334041306b90104c0c8c0413031f0104c2c64041302f30104c343c041303210104c0c94041304b70104c13ec041302090106c0944041b065f0106c083405730a9f015cc016c16bd0209867c8082604ea0209827180826063e0209835c808260646020982a9808260a0a0209825b8082609f602098339808260a220209810480ae6041a02b985af80ae605ca02b9802d80ae600a202b9816480ae600aa02b9835180ae6134202b9826b80ae6132202b9839a80ae609ee02b9814f80ae604fa0ba08104c33e4041301ff0104c0354041308530104c07340fd901ff8182807fe0d7201ff8172807fe00a201ff8164807fe00aa01ff83f6807fe0e1201ff84e1807fe04aa0ad88033c019400cf06b90033c0c8c00cf031f0033c2c6400cf00070033c15a400cf02030033c033400cf02f30033c343c00cf03210033c0c9400cf06cd0033c171400cf05c10033c16f400cf05b90033c12dc00cf04fb0033c17fc00cf086b0033c16dc00cf05bb0033c30c400cf055d0033c197c00cf006700ffc33e403ff03a700ffc11c403ff01a300ffc043c03ff022900ffc08dc03ff0051006a4068e04ea01a3858c8068e03fa01a382718068e096e01a3827d8068e0a6201a381608068e03d601a3811782e7a00cf06b90033c0c8c00cf04b70033c13ec00cf06cd0033c0c7c00cf0b190033c001c00cf05690033c080c00cf086b0033c16dc00cf05bb0033c30c400cf065f0033c157400cf02750033c138c00cf00870033c343c00cf03210033c0c9400cf03b10033c066c00cf019f0033c07ac00cf010b01d5401960d720065819180196063e0065858c80196000e006582b48019603fa006581018019609c6006580668019605e600658366801960b8a006582e0801960b7a006582dc801961a1e006582828019609860065825f8019609760065825c80196096e0065806c8019601ca006580d1801960bfe0065843580196075a006581cc801960cd6006581d280196175e006582db801960bae0065800b801960b5e006582dd801960b7e0065857b80196186200658585801960b86006585918019611ce006585fe8019612c2006583d480196089200658174801960bc6006580328019e00ce01ff81d3807fe144e01ff81508351a034700e500d1c038c034706b900d1c0c8c0347031f00d1c2c640347000700d1c15a4034701fd00d1c021c0347002100d1c0334034702f300d1c343c0347032100d1c0c940347048500d1c068c03ff02e500ffc016c03ff005100ffc0b2403ff005500ffc31f403ff019b00ffc33e403ff028f00ffc099403ff054f00ffc08f403ff067300ffc0c3c03ff093900ffc07fc041307ed0104c1c24041309c30104c095415b101a3806c8068e0d7201a381918068e063e01a3858c8068e000e01a382b48068e03fa01a382718068e010e01a380108068e05e601a386878068e064201a381928068e0aa601a381048068e033e01a380d180ae619be02b9815c80b36002e02cd85c080b3616fe02cd83c180b3605a202cd816680b760a6202dd816080b7607ba02dd85c882fb2059b04bf0166c0f6c059b03850166c1524059b05ab0166c0f4c059b0c2d01b840b06051e02c1867c80b0604ea02c1827180b060a0a02c1825c80b06102602c1814f80b060fba02c184d880b0618ea02c1813d82e8205730275015cc138c05730323015cc1b3405730553015cc14140573099b015cc218405730999015cc204c057305bb015cc0a3c0573029f015cc30c405730ba1015cc09ec18e90209835c8082606460209818f80826163202098179808261a1e0209806c8082606420209845480826090a020980728082601c602098003808260ad20209813a8082603fa0209810180826010e0209801080826019a02098192808260d9a020982e2808260b82020982de8082603ea020980cd8082619f2020980ff808261376020981878082603be0209810480ae60c0202b9843080ae60b6602b982dd80ae6046e02b985d780ae6161602b982d780ae6169a0b7e8104c1ae404130d0f0104c0364041303210104c22a4041300e50104c038c041304e30104c0c8c041303250104c1b34041305050104c12ec041304b90104c0b6c041304b70104c005c04130209015cc239c05730c4f015cc175c0573025f015cc16cc05730237015cc2ebc0573000f015cc278c05730b7f015cc16bc05730883015cc0b9c057300ff015cc292c057302d1015cc0ba40e89025f82e28097e0b82025f82de8097e0b6e025f83018097e0b76025f858b8097e17fa09848104c1ae404130d0f0104c170c04130b670104c16fc04130b7f0104c16ec041302370104c16dc0b65) (ReplayFast.packedGroup 3 0x21844c800860d72002186878008606460021818f80086163200218003800860ad2002180fe80086065e002183668008615ee002185948008604060021819680086090a0021825b8008609f60021834e800860cbe002182ae800860a0a0021819c800860bae0021813a8008609c60021801080226019a0089817980226064200898192802260b8a008982e0802260b7a0089816d80226060a008981318022600ce008980cd8022619f20089860f8022604be008980728022601aa008981728022603d200898164802260e12008984e18022604aa04f68033c042c03d500658003801960ad20065827180196010e0065801080196063e0065835c801960646006586878019606420065819280196037e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbe30010c0ce40043032d0010c0cbc004305b30010c175c004304850010c16dc004305bb0010c16fc00430af70010c170c00430b290010c239c004308990010c0084011303350044c0a2c0113005b0044c33e401130c1f0044c0354011300e5012f40086010e002180328008617c6002182d9800860b6e002182dd800860b7e002182e18008611ce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6cd0003c1714000f05c10003c16f4000f05050003c0b6c000f031f0003c2c64000f02f30003c0334000f00870003c001c004305690010c080c004301fd0010c01940043) (ReplayFast.packedGroup 0 0x3c1ae4000f03230003c343c000f03210003c0c94000f))))))
def a10 : List (Nat × Nat) := [(3,0x1f20f1067824c102041), (51,0x10007e83e41e20ee07403841a80d00678314170084), (209,0x10007f83f41f20f1077034019e0c506002a4126011), (255,0x10007f83e41e20e106f034013e0930480104042011), (303,0x7563819ac0bf21c509702d815c07202780f806002f016804801c004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6890008c140c002301470008c00440383051f03eb400460d720011819180046057a0011858c8004605e6001180a3800460536001182b380046051e0011868780046064200118192800460532001183e98004609c6001181048004608fa001180f78004600ca001180448004601c6001181878004603be001182888004604ca0011806c800460d9a001182e2800460b82001182de800460b72001182828004609760011825e80046096e0011827d8004609820011837e800460e5a0011814f800461742001182908004604fa001182c98004609ee001183728004618e2001181068004605ae001180e0800460ec20011808680046164a001183c08004618a6001182ff800460022037c8086c04340457011101eb4083609c6020d86388083604ca020d815e80836051e020d82a7808360492020d83ab808360456020d833c8083609ae0b9e80a3c0994028f056700a3c0824028f047d00a3c0194028f00cd00a3c1ae4028f032300a3c0af4028f0b1900a3c0bcc028f028f00a3c33e4028f000700a3c343c028f032100a3c0c94028f06cd00a3c12dc028f04fb00a3c0834028f06fd00a3c1cb4028f029f00a3c051c047f022f011fc1c4c047f02fd011fc0934047f065f011fc093c047f0b03011fc30c4047f0a9f011fc163c047f05bb011fc30a4047f0863011fc2184047f0a97011fc11c4047f0017011fc2894047f0cb101e4408be057a022f858c808be051e022f827f808be0972022f825b808be09f6022f8139808be0d6a022f814e808be059e022f82d2808be0462024880a3c08fc028f023d00a3c19cc028f071300a3c1cec028f06b500a3c0aa4028f02a300a3c051c0e79020d8132808360ace020d835c808360412020d83448083600ca020d8066808360112020d80728083601b2020d819180836057a020d858c8083605e6020d81478083619f2020d8687808360642020d8192808360d9a020d82818083609fe020d825d808360972020d825b8083609f6020d83eb808360a52020d8285808360a1a020d832f8083618ea020d8389808360ad2020d813980836059e020d823b8083605be020d82d28083605f6020d866f808360492020d81598083605ae020d82dd8083613f208e48104c0194041300cd0104c0224041301310104c037c041300d90104c1ae4041303230104c0af404130b190104c0bcc0413028f0104c33e4041300070104c0c4c041303170104c343c041303210104c0c94041305050104c12fc041304c10104c2a64041301bf0104c066c041302650104c087c041306ff0104c1bf4041307190104c0a7c041302b50104c08f404130ba10104c1ad4041305110389406fe153201bf815e806fe0a6201bf8156806fe0ed201bf814282a72033706b900cdc343c0337032100cdc0b6c0337019b00dfc0e54037f03e300dfc0e84037f03c500dfc31ec037f001500dfc224c037f078b00dfc337c037f0a3f00dfc1e0c037f078100dfc2724037f002700dfc00ac037f044700dfc227c037f07a700dfc03ec037f061103d54066e0d72019b86878066e0642019b80cd806fe0b7601bf82db806fe10c601bf82d9806fe08e201bf85e3806fe18f601bf8120806fe002a01bf83df806fe19be01bf851f806fe19a201bf86c6806fe0faa01bf8662821b2033706b900cdc343c033706cd00cdc16fc03370a6f00cdc2c2c033705c300cdc212c03370ce700cdc291c033707d500cdc049c11c900cd804480336026200cd815e8033619f200cd8003803360d7200cd8687803360d9a00cd817b803361a1600cd810a80336167200cd8670803360b7600cd82df8033614de00cd8585803360b8600cd847380336109600cd83638033600b200cd8673803360dae00cd82a280336148e00cd809382392011306b90044c0c8c011302bd0044c2c64011302f30044c33e4011300070044c343c011303210044c0c94011300870044c1594011302f70044c342c011302150044c2ce401130ce10044c16ec011305bf0044c170c011308e70044c1b1c011306d70044c1224011300cf0044c11c4011304770044c0e34011305690044c07f419650087867c8021e0d72008781918021e1a1e008781908021e064a008782a98021e05ca008780258021e00b2008785eb8021e0782008785448021e103a0087810f82a6200cb06b90032c0c8c00cb02bd0032c2c6400cb02f30032c33e400cb00070032c343c00cb03210032c0c9400cb06cd0032c171400cb05c10032c16f400cb05b90032c16d400cb03350032c1a4400cb04710032c021c00cb00650044c207401130a690044c159401130a990044c26ac011302e50044c2d4c01130aa50044c1b44011304e50044c2a3414f90087867c8021e0d220087815e8021e0d9a008782e28021e0b82008782de8021e0b72008782da8021e042a008780628269a00cb00e50032c2f8c00cb05b30032c16dc00cb05bb0032c16fc00cb05c30032c239c00cb06cd0032c1ae400cb0af70032c141400cb03390032c175c00cb09010032c16bc00cb03230032c0af400cb0b190032c0bcc00cb0cf90032c001c00cb05c50032c170400cb05bd0032c16e400cb05b50032c343c00cb02db0032c0194010f02e50043c0134010f0b530043c1b54010f04e50043c29f4010f05670043c153c010f02030043c0cbc010f02d70043c097c0659006580988019601ca0065806f801960d72006586878019617c6006582d9801960b6e006582dd801960b7e006582e1801960d9a0065853780196152e0065866f8019605e60065867c8019606460065819080196064a006582e2801960b82006582de801960b72006582da801960faa006585fd801960042006582b380196134e006580f88331200430be30010c16cc004305b70010c16ec004305bf0010c170c004308e70010c1ae4004306cd0010c2c5c00430af70010c1414004303390010c175c004306910010c0bcc004305c50010c1704004305bd0010c343c004302db0010c0cbc00430b290010c2ff40043025f0010c25e40043032d0010c080c1209) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d8687800760642001d819280076057a001d803280076051e001d818b800760626001d80038007619f2001d858c8007605e6001d80448007601b2001d806f800760262001d8066800760022001d80cd800760412001d808a800760346001d82b48007608ee001d80e08007603f6001d82988007608fa001d80718007601c2001d806e800760d9a001d82e2800760b82001d82de800760b72001d825f800760972001d825e80076096e001d827d800760e26001d81858007604e6001d8138800760d6a001d816780076101a001d81558007618e6001d80bb800760fe2001d836e800760e02001d8176800760602001d83908007602ae001d86cc800760bfe001d83cc800760f36001d800e80012022b06b9008ac0c8c022b0d0f008ac0c84022b0325008ac1b34022b04b7008ac13ec022b02fd008ac197c022b0c31008ac2a7c022b0841008ac16ec022b0c0f008ac005402290011803280046011200118098800460d720011819180046057a0011858c80046000e001186878004606420011819280046097e0011825b8004609f600118260800460ace001180088051e028e01df80e08077e05fa01df814e8077e0cbe01df811e8077e160601df854f8077e0f6a01df86148077e180e01df854b8077e05fe07a680e0c051c038302bd00e0c2c640383028f00e0c068c0383071300e0c1cec038302c7035a4051e057a0147858c8051e051e014781428051e0536014780d181cea002306b90008c08240023) (ReplayFast.packedGroup 0 0x1d835c800760646))))
def a11 : List (Nat × Nat) := [(8,0x1fe0f9078838019e09f0498240082020), (14,0x1fe0f907883b01c00cf0498240082020), (16,0x12e078830016c0b1057024c12008002080f8040010), (50,0xff07c83c41c00cf0498240082010), (67,0x2800ff070033c12608002080c0042011), (68,0x14007f83e41e20e0067824c082011), (102,0xff07c83c41c00cf049810407e011), (134,0x1c00cc049814409e011), (138,0x8f03c41c00d106782d813c093048020008203e01d80c0040011), (205,0x2c011e08803f01c00c005b027812609004001e00e004101f00c0040011), (223,0x1fe0fd07c83c412603a), (260,0x1fe0f9078838019e0930480104074020), (279,0x1fe0f907883a41cc0de067831412608e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16582db805960b66016585f180596178a016585ea805960356016582ce81b8a028f06b900a3c343c028f050300a3c13ec028f04ff00a3c21c4028f055300a3c1414028f02db00a3c212c028f039f00a3c0f84028f05fd00a3c2a7c028f03c100a3c0f8c028f0bcb00a3c2cb4028f087700a3c175c028f062900a3c11c4028f048900a3c260c028f018f0068400c60d720031827d800c602f200318687800c6002200318424800c6021200318003800c6064600318190800c6064a00318161800c6163200318179800c603f6003180fe800c60402003182b4800c60062014781d58051e090a019a8018c0bcc006305650018c037c006300d90018c0b0c006305310018c1b34006305c50018c1704006305bd0018c16e4006305b50018c1ae400630d0f0018c12ec006304b90018c12dc00630cc70018c1f54006303010018c2c24006301350018c180c0063003100a3c07c4028f09ab00a3c0dd4028f093b00a3c227c0171013582d9804d610d60135800282f8a016706b90059c13ec016701790059c343c016708490059c0424016706cd0059c1714016705c10059c16f4016705530059c14140167075f0059c0edc016706010059c21840167084d0059c0e6c016703b90059c2664016703b30059c0134016705b30059c16ec016705d70059c2ebc016705bf0059c2bdc01670b170059c30c401670a750059c16bc016705c30059c29ec016708e70059c29e4016706c70059c18a40167078f0059c05d4016707910059c0c64016706d70059c059c01670cdd0059c23041995001180038004606260011818b800460d7200118191800461a1e0011819080046064a00118366800460b8a001182e0800460b7a0011867c80046057a0011858c8004605e600118008802ce040e00b38100802ce040a00b382b4802ce016601358066804d60d12013580df804d6022a0135809a8051e0716014781db8051e0c02014784308051e074a014786598051e18f6014786638051e0b66014782dd8051e170a0147866182392026b00b3009ac1ae4026b0323009ac0af4026b0b19009ac0044026b0201009ac33e4026b013500a3c32cc028f00c301c6404d6016601358189804d6000e0135867c804d60d7201358191804d6057a0135858c804d605e601358008804d6040e01358100804d6040a01358066804d60d12013580df804d6022a013582b4804d608ee0135855d804d6051e01358687804d6064201358192804d60aa6013580a3804d6154a01358275804d6039e013580dd804d6036201358624804d60cf201358389804d60a920135835a804d6026a016580b282682028f02f300a3c1594028f00df00a3c0814028f06b900a3c2acc028f019b00a3c051c0383086b00e0c0e9c0383038900e0c00c406e9019b82a98066e17ae019b811a80f02028f020700a3c15a4028f045700a3c0bcc028f056500a3c04c4028f00e500a3c0384028f00dd00a3c11dc028f020100a3c1ae4028f0d0f00a3c0c84028f0ce700a3c2e14028f0a3f00a3c2dac028f08e700a3c1b1c028f06d700a3c051c03370cc700cdc291c02dd014783668051e0b8a014782e08051e0b7a014782dc8051e0b6a014786878051e0642014784cf8051e071a014784218051e0f8e0288808ac0b94022b0aa505a4403360ad200cd823b803360d7200cd8191803361a1e00cd819080336064a00cd8366803360b8a00cd82e0803360aa600cd854c8033615c600cd823e803360c7200cd800e8033601c600cd807280336026200cd80668045600f2011580268045617d6011581c68045600ba08a08066c1ae4019b0d0f0066c339c019b06cd0066c1714019b05c10066c16f4019b03210066c0e2c019b06010066c2184019b03a50066c0134019b05b30066c16ec019b0b830066c3344019b05ef02df402ce0d7200b38191802ce057a00b3858c802ce002200b38103802ce0ad200b3823b802ce040a00b38100802ce05e600b3867c802ce000e00b38687802ce064200b38192802ce0d9a00b382a9802ce05b600b3810a802ce04ca00b38640802ce190600b384c3802ce05ca00b380e4802ce156600b382a6802ce043e00b3806e802ce01b600b38072802ce153200b3800e802ce185200b3803c802ce10c200b381d2802ce077200b381d9802ce06ee00b385e9802ce0b7600b38226802ce13a600b38686802ce16b200b3857b802ce162e00b383e2823b200f30a99003cc15a400f306b9003cc0c8c00f30d0f003cc0c8400f30325003cc01e4016701070059c18c4016700890059c16ec01670a5f0059c197410c500898366802260b8a008982e0802260b7a008982dc802261a1e0089857b80226163a008982d780226175e0089861c817fa00f30a99003cc1ae400f30d0f003cc1b3400f30505003cc019400f305bf003cc2c5c00f305c3003cc239c00f30c4f003cc175c00f30bfd003cc25e400f30785003cc017400f3007101d3401960b760065852f801960cf60862800ec3354076d0011835c8004606460011815e80046163200118179800461a1e001182818004609f60011827f8004610e2001182a9800460a0a001180328004601120011807280046019a001180088007605ca001d80258007600b2001d802a8007617ae001d84258007607c2001d82fe800761342001d82b3800761512001d82a7800760b86001d843b800760bae001d827280076076e001d810f8007605ae001d82df8007614fa001d85fe8007604060b968008c0194002300cd0008c0224002301310008c03a4002300e70008c038c002300e10008c037c002300d90008c1ae4002303230008c0af400230b190008c0bcc0023028f0008c33e4002300070008c0c4c002303170008c343c002303210008c0c94002305050008c12dc002304fb0008c08240023047d0008c0044003b019b000ec14c4003b0115000ec068c003b0569000ec11dc003b001d003cc144400f30299003cc09ec00f30283003cc07ac00f30ba1003cc043400f300790059c323c01670c7b0059c02cc028f02ff00a3c1e9c0781) (ReplayFast.packedGroup 3 0x6c700b4c239c02d3087700b4c2d6c02d308b300b4c151402d30aad00b4c300402d3016900dfc126c037f05f102fd406ee031e01bb8098806ee0d7201bb827d806ee02f201bb8687806ee021201bb8191806ee064201bb8192806ee02ca01bb8473806ee0d8e01bb8427806ee037601bf807f806fe198e01bf8317806fe15ba01bf80978337a0377018f00ddc1ae403770d0f00ddc25b40377047100ddc0c840377013100ddc28fc037700df00ddc0c8c0377032500ddc1e9c0377054500ddc33140377012300ddc041c037701410556405960d7201658687805960f7e01658260805960b86016585ad8059616da016585b78059610da016582df805960f4e016582a2805960b760165817f805960602))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1698191805a61a1e01698190805a6064a016980c7805a602d201bb8431806ee078e01bb8348806ee078a01bb82dd806ee040201bb86a1805d202d3018f00b4c04c402d306b900b4c13ec02d3017900b4c343c02d3010900b4c0c8c02d3032100b4c0c9402d3050300b4c13fc02d3087100b4c231c02d3047100b4c06ec02d306d700b4c26bc02d3) (ReplayFast.packedGroup 0 0x1698148805a60d72))))
def a12 : List (Nat × Nat) := [(8,0x3fc1f20f1070033c126041), (14,0x3801800ba057024c10006002080f0060029), (24,0x7e83e41e20e006782d815e09e049810407c020), (50,0x197025c0ba05b02b815803e01800bc05200e), (60,0x25c0cf05d02d815c0ac054024c10004101f00c005e020), (68,0x65d0e282d81580a804981b807c03b01800bc04400f), (89,0x3f81c00c005b02b813c093040010407c02e), (102,0xe006782e816c0ae05602a013c09304001c0082030), (138,0x3f01c00bb04f024c082021), (154,0x17e028210007c83d01e20ac04e024c12005002080c0052020), (163,0x7f03f01c00c005b024c10006002f010407c020), (178,0x6ae0b0030012608003e81840bc04101f008003e010), (180,0xa083f81f80f106782d815e093040018408203e01e008003e010), (205,0x3801800b604f024c0c004101f00f0060020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38003802ce109200b38048802ce0d9a00b382e2802ce0b8200b382de802ce0b7200b38282802ce096e00b3827d802ce0aba00b3832f802ce174200b38601802ce04fe00b3813e802ce0b2600b38059805a6184e05fe8059c12dc016704fb0059c1ae4016703230059c1414016706990059c137c01670ad50059c164401670ba10059c0bcc01670b190059c09e40167055d0059c300c0167027d0059c13dc016705230059c09fc01670d0f0059c0c84016703250059c1b3401670be30059c1aa4016705a30059c2f54016705550059c2b34016704790059c1954016705bb0059c2714016705bf0059c2bdc01670a6f0059c1354016705c30059c158c1a2500ab835c802ae064600ab8687802ae064200ab8192802ae000e00ab8008802ae109200ab8018802ae012200ab826f802ae09f600ab80bc802ae021200ab8281802ae09fe00ab8438802ae118e00ab825b802ae07ca00ab8427802ae074600ab8026802ae0d8e00ab8473802ae0b8600ab8581802ae16b600ab82df802ae0cbe00ab82dd802ae0b6e00ab82d9802ae175e00ab8059802ae02d200ab85e0802ae135e00ab8055805fe067e017f8244805fe02ca017f84df805fe0262017f827b805fe0aca017f860d805fe1aa20acc80b4c013402d3000700b4c0c4c02d306b900b4c0c8c02d30d0f00b4c0c8402d3032500b4c12dc02d304fb00b4c14c402d302c300b4c254402d302f300b4c159402d30cd100b4c04c402d302cf00b4c1e9c02d302ff0382402ce109e00b38363802ce11ce00b382e1802ce0b7e00b382dd802ce0b6e00b382d9802ce0d7200b38191802ce096e00b3827d802ce160600b3832f802ce0aba00b38026802ce0d3200b38003802ce062600b38687802ce064200b38192802ce0a0a00b38261802ce097e00b3844a802ce111e00b385d0802ce08ee00b38055802ce058600b384a8802ce04f600b38389802ce05e600b3866880b3a0157084f0055c1b1c015708e70055c0134015706b90055c13ec015701790055c343c015701090055c140c015704ff0055c21c4015708c70055c2f04015709af0055c1224015701650055c04c401a10091835c802460d32009182818024609f60091827f8024610e200918463802461a1e009182a98024605ee009186598024601960091801f80246017e0091849e80246193e009184188024607ca00918427802461532009181d88024605ea009182b4802460d8e009182768024609d60091804c8024608ee0091847380246135e009185f680246019e0091809882dba006300110018c2124006300310048c0314012300cb01e3400c60d720031827d800c602f200318687800c6002200318424800c6021200318003800c6064600318190800c6064a00318366800c609fe0031816d800c60062009183af802460166009180458024602d200918048802ae0a1200ab8183802ae160600ab82bd802ae0af200ab8299802ae186200ab8287802ae11ce00ab82bb802ae14ae00ab82dd802ae0d8e00ab84c4802ae02aa00ab8161802ae10c600ab836b802ae08e200ab8244802ae19a600ab84c1802ae031e055e8048c1ae401230d0f0048c0064012304fb0048c05e4012301090048c001c012306cd0048c0244015708630055c0f1c01570b410055c16ec015705bf0055c29bc01570a750055c170c01570a790055c3004015707910055c05d4015703190055c29dc015703c50055c3374015704930055c05fc13290091835c8024606460091825b8024609f60091832f802460aba00918687802460032009180bc8024602120091800380246064200918192802460a060091827f8024610e2009183668024605b6009180558024605e600918048806ee12a201bb8312806ee0ad201bb80dd806fe0b7601bf82df806fe162e01bf8537806fe14ea01bf82e1806fe0be601bf8473806fe0d8e01bf84c4806fe0dae01bf8530806fe109e01bf853c8260a037706b900ddc0c8c037704b700ddc13ec03770acd00ddc1ac40377028700ddc24bc09ed00ab835c802ae1a1e00ab800c802ae09f600ab80bc802ae021200ab8190802ae0a0600ab827f802ae10e200ab82b2802ae198e00ab806f802ae026200ab8607802ae0f4e00ab82a2802ae0f1a00ab8662802ae14b200ab843b802ae0be600ab8530802ae18da00ab86b4802ae01560ccc80b4c1ae402d30d0f00b4c006402d304fb00b4c05e402d3001100b4c042402d3000700b4c0c8c02d3032100b4c0c9402d3050300b4c13fc02d3087100b4c154c02d3050500b4c12dc02d3084b00b4c0f8402d305fd00b4c2a7c02d303c100b4c2f2c02d3014700b4c21dc02d305d700b4c18a402d3065f00b4c254402d302f300b4c159402d30d6900b4c25e402d300df00b4c02ac0f19008b835c8022e1a1e008b84248022e0166008b800c8022e0a06008b827d8022e09fe008b84388022e0aa6008b82828022e097e008b825e8022e05b6008b81728022e0096008b85a48022e009a008b80238022e1096008b81f08022e0bfa008b854f8022e0782008b819a8022e1796008b84d08022e14b2008b843b8022e0bae008b83148022e0ff2008b829a8022e0756008b82b48022e01160b688018c0044006308490018c1ae4006303230018c154c006304b70018c13ec006302910018c00c402d302e500b4c012c02d3004d00b4c011c02d30a9f00b4c0cd402d309a100b4c197c02d3020100b4c06d402d304e500b4c264402d3062500b4c1dc409ed0031835c800c609f6003180bc800c61a1e00318008800c6109200318084800c6000e00318191800c6064200318192800c60062016985e0805a6028e016980b4806ee090a01bb8244806ee090e01bb81d7806ee067601bb864380e1202d306b900b4c0c8c02d30d0f00b4c0c8402d3032500b4c2f0402d3029100b4c001c02d3031300b4c141402d3016900ddc03440377056500ddc187c0377047700ddc0bcc03770add00ddc1a440377056900ddc165c037705a300ddc2aec03770d4300ddc07540377062500ddc148c1741) (ReplayFast.packedGroup 3 0x5fa8083c239c020f0cc50083c1b1c020f010700bfc1b5c02ff079100bfc048c02ff049304ca405a61606016982bd805a60af2016982c7805a6148e0169809380f22016700110059c1ae4016703230059c343c016703210059c0c9401670bc10059c02ac016700070059c2124016700310059c0244016704df0059c13ec016701790059c0424016702f30059c2b5401670b190059c2bb4016702a50059c0c54016700b300b4c15ec02d3057900b4c165402d3069d00b4c0bd402d30d4300b4c1b8c02d3031100b4c2b6402d304790556402ce0d7200b38191802ce05e600b3858c802ce04f200b38018802ce0d3200b3826f802ce15aa00b382c8802ce002200b38687802ce064200b38192802ce1782))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10780598041e0aca010786638041e0faa0107806f8041e0262010780c78041e181e010783d38041e02d201078083804860b86012180b2804860b7e0121819d804860b76012182db804860b6601218668804860dae01218363804860a060121827f80486096e0121827d8048609ee01218436804860242017f8354805fe06e2017f82f8805fe119a) (ReplayFast.packedGroup 1 0x10780558041e0d72010781918041e1a1e010781908041e064a010780038041e0022010784248041e0062010780488041e09f6010780bc8041e0212010781898041e1782))))
def a13 : List (Nat × Nat) := [(24,0x7c83c41c00cf05b0278126041), (69,0x3f81c00c005b02b813c093040010407c021), (72,0x1fc0f9070030016e093040010407e01f), (85,0x7c83c41c00cf04f024c0fc041), (89,0x1f80f9078838019e09e0498104062020), (131,0x1f80f9078838019e09e0498184082020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db0090c170c024308770090c2c0c024305bf0090c22f4024306290090c16ec02430a990090c35a4024309830090c0c54024308630090c086415d9011782b28045e02620117835c8045e1a1e0117827d8045e02f2011782818045e09fe011784738045e16b6011784718045e0faa011783d38045e022e01218091804860be205fa8083c1594020f018f0083c04c4020f06b90083c343c020f05030083c13ec020f04ff0083c21c4020f01790083c1b1c020f08e70083c21dc020f0b5b0083c22cc020f07d50083c1e9c020f0d690083c1e3c020f04930083c126c020f05f102fd402ce0aca00b38098802ce0a0600b3827d802ce09fe00b38438802ce118e00b3835c802ce1a1e00b380bc802ce109e00b384d7802ce0d8e00b38473802ce16b600b383ea802ce0f4e00b38091802ce024e00b382f8802ce11c600b3808b817ea01570d0f0055c13ec015701790055c2a9c015703e50055c213c015706c7062b401c600220071835c801c6064600718687801c6064200718192801c6178200718018801c605ca00718038802ae060600ab8553802ae0ab600ab80d980cfa00e300110038c1ae400e303230038c343c00e303210038c0c9400e30bc10038c00c400e300070038c1b3400e300990038c01c40157018f0055c02ac016705b70059c16ec016705bf0059c30c4016705c30059c239c016706c70059c213c01670175036b402ae000e00ab8008802ae006200ab8172802ae151200ab835c802ae064600ab8687802ae064200ab8192802ae178200ab804c802ae00a600ab8038802ae031e00ab8055802ce031200b38070802ce00ae00b38281802ce09f600b3827f802ce10e200b3825f802ce097a00b382d9802ce034a00b38551802ce17c600b385e2802ce17aa00b38435802ce153200b38272802ce0a6a00b384c8802ce0e4200b382b4802ce05a200b3822b802ce0f2e00b383cc802ce05d200b38250802ce094a00b38090802ce016601078083805960dae0165840880596116608c08090c0624024300e30090c140c024304fb0090c13fc024308710090c231c024309af0090c27f40d55010786878041e0a060107827d8041e09fe010784388041e09860107825f8041e0166010781e28041e0dae010784088041e1a8e010784598041e062a09668059c06cc01670d0f0059c25b4016709ff0059c2424016706b70059c21440167086d0059c08041a4100ab835c802ae08e200ab8055802ce0b6600b3863f82f12015706cd0055c1714015705c10055c16f401570d0f0055c1414015705b70055c180c015705bb0055c0864015705bf0055c2c5c01570a990055c170c015708e70055c313c015706c70055c175c0157084f0055c22f40dad00718018801c605ca00718544801c6002200718003801c60d7200718191801c61a1e00718190801c6064a00718366801c60b8a007182e0801c60b7a0071825b801c609f600718055801c60b66007182db801c60b76007182df801c61862007182e1801c60aba0071832f801c611ce00718363801c60dae00718244801c60db600718231801c608d200718238801c608ee00718301801c60ad200718110801c6043200718300801c6109e0071854c801c60d9a007182d9801c60b6e007182dd801c61862007180ba801c60b66007182db801c60b76007182df801c60b8a007182e0801c60b7a007182dc801c6031a007180cb801c6129a0071851b801c60bde00718038802ce114e05fe8055c014c01570aa30055c2f1401570a990055c31fc0c710099835c8026606460099868780266064200998192802660a060099827d8026609fe009984388026602f2009982a9802660a0a0099825b802661096009981f0802660bfa0099854f802661796009981f180266066a009982e18026610ee009982eb802660cbe00998244802660366009982df802660c52009982dd802660b6e0099802580266031e009980698026608ee0099860e80266040e05688025c233c009708f90025c21740bf500318008800c6000e0031818b800c60d7200318191800c61a1e00318190800c6064a00318281800c609f60031827f800c610e2003180bc800c60aa600318282800c6097e0031825e800c6096e00318424800c60212003180188012e0122004b80558012e0166004b81728012e0096009985a480266009a0099802380266066a009984258026607c2009982fe80266153e009984d0802660ff20099843b802660bae00998354802660a6a009986378026609ee009982b480266090a009985c5802660356009985008026608ee0099804c8041e07c60107854c8041e01a6010780c7822f2016700ab0059c1ae4016703230059c343c016703210059c0c94016700070059c0044016708490059c00c4016700910059c13ec016701790059c0424016705030059c13fc016708710059c1414016701070059c212c016703e10059c17f401670a9f0059c21dc016705d70059c18a4016701210059c0f8c016700b300b2c159402cb018f00b2c233c02cb08f900b2c21740bf50121808380486073e01218425804860b86012182df804860b76012182db804860b66012185d7804860b5e012182818048609f60121827f8048610e2012182fe804860d720121854f804861a1e012182828048607c2012182eb8048601560121843b804860c520121819180486096e0121832f8048606420121819280486000e01218008804861092012180188048601220121826f8048602f201218084804860a62012181618048612a201218179804860aca012186b48048601be0121818a8048619e601218409804861532012183b581ad2020f00ab0083c1ae4020f03230083c343c020f03210083c0c94020f00070083c0044020f08490083c00c4020f00910083c137c020f04fb0083c05e4020f01090083c041c024305310090c0b0c02430b190090c0bcc024305650090c331c024307d50090c04c40243018f0090c0c04024307a70090c0bfc024307330090c1c14024303150090c0a640243053b0090c0c640db9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9985f18026603660099860e8026601a2009980c48026613f6009985b88026615320099809580266178a009980e382a9200e300110038c1ae400e303230038c343c00e303210038c0c9400e30bc10038c02ac00e300310038c001c00e306cd0038c01c401330565004cc04c401330189004cc063c013300990076c28fc01db00b30076c041c01db06d70076c122401db096d0076c27a401db01170076c048401db01230076c1adc01db0b170076c03b4024f09fb0093c2dc4024f05bb0093c335c024f0a990093c16dc024f05b30093c2f8c024f0bc50093c071c1549012380a88048e11ee0123846782652024309890090c1414024305650090c063c024306b90090c343c024308910090c175c0243) (ReplayFast.packedGroup 2 0x11781798045e0d72011782db8045e18ee0117855d8045e03660c1c8076c141401db0c4f0076c175c01db01310076c063c01db0a3f0076c25b401db0123031a4026609120099835c8026606460099868780266064200998192802660d9a0099825b8026609f60099818380266162e0099832f802660b76009982db802660b66))))
def a14 : List (Nat × Nat) := [(24,0x3e41e20e00678278126041), (37,0x70336185f81fc0e407003681ac08003f81f40dc064030017809e03e), (56,0xfc07c83c41c00cf049810407c030), (76,0x7e03c41c00cf058027c12608003f81f40ca06102080f8040010), (85,0x1c507f038012605f), (89,0x7f03f018009304001f80c205e02080f8060020), (118,0xe066af0a0824c10007f03e81900c205e027811407c020), (131,0x1d0018009304001fc0c205e02080f8060020), (139,0x31a033c13e0930380104072031)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11780888045e09da011782688045e0d72011780038045e0022011780558045e0a62011781618045e06460117858c8045e05e6011786878045e0642011781928045e0aca011780c78045e0132011780868045e000a011780988045e09760117825b8045e09f6011786b48045e0f1e0117818a8045e0632011785cc8045e1026011782cd8045e05fe0117814c8045e053a011781678045e02ee0117836e8045e0fbe011781808045e0402011783d280cd2022306b90088c001c022300110088c02ac022300710088c14c4022302c30088c0c8c02230b190088c0bcc02230d0f0088c0c84022303250088c15940223018f0088c02640223010d0088c0014022301310088c141402230111008bc35a4022f078f008bc0c54022f0319008bc2a74022f0725008bc1c9c022f068d008bc05f4022f0301008bc1444022f0299008bc09ec022f0b8f008bc2e84022f02ff008bc0c24022f07a5064a404460d72011181798044606460111868780446064201118192804460aca011180c780446021a011185828044602a2011180a78044601fe01118665804460402011180fe80446066a01118196804460ad2011185c2804460faa0111819980446060207b28086c343c021b01fb0086c0a14021b04f30086c1c9c021b03190086c1e3c021b0b050086c0544021b014f06654001605b200058003800160d72000581918001600e20005816180016163200058179800161a1e0005819080016064a000582b28001602620005800880016015600058366800160b8a000582e0800160b7a000582dc80016000a010d81d58043610d6010d82ff804360222010d82db804360faa010d82dd804360602010d854a8043616120bc48002c0b64000b00070002c1ae4000b03230002c01c4000b02c30002c2c64000b02f30002c343c000b03210002c0c94000b05650002c0364000b05310002c0044000b00ab0002c00c4000b04bb0002c12f4000b04b70002c1304000b00050086c2c24021b04f50086c2e44021b03010086c1b94021b010d008bc1d54022f07d5008bc0714022f01f5008bc19c4022f036d008bc29ac0ad10005816c8001601b20005835c8001606460005816180016163200058179800160a62000580088001601560005801880016000e0005868780016022e000584258001603ea000585b380016000a0568808bc04c4022f06b9008bc343c022f0111008bc1e9c022f0005008bc0bfc022f0569008bc138c173d00998179802660aca009980728026601b200998161802660a620099835c80266015600998687802660aa6009981f280266109e009981d1802660d8e00998473802660b860099852c8026616b6009982df802660faa009982dd802660602009982db802660d0a009982d98026610d6009985d7802660b5e0099804c8045e17c6011785848045e169a011785bf82fb20133084f004cc1b1c013308e7004cc170c013305bf004cc16ec013305b7004cc21ac01330503004cc13ec013304ff004cc21c4013306b9004cc2c0c01330877004cc17cc01330a59004cc0bcc01330d0f004cc0c8c01330201004cc081c013303bd004cc15a401330559004cc298401330c6d004cc0aec078d0071835c801c6002200718055801c6006200718003801c6062600718191801c61a1e00718190801c6064a00718281801c609f60071827f801c610e200718463801c60aa60071825f801c60982007185e0801c600e20099804c8045e07ca011784278045e135e0117819f8045e0246011783638045e0912011784738045e0b86011785ad8045e0b7e011782dd8045e022e012785128049e1792012784718049e15c2012784968049e0c460bcc804cc1ae401330323004cc01c4013302f3004cc2c6401330279004cc004401330d0f004cc0c8401330325004cc2f04013300ab004cc00c401330007004cc0c4c01330503004cc13ec013304ff004cc21c401330179004cc1414013304b7004cc0264024f084b0093c0f84024f05fd0093c2a7c024f03e30093c0cd4024f05c30093c21dc024f05d70093c1574024f04890093c06cc024f05bf0093c18a4024f0c030093c16ec024f004b0093c045c024f018f0093c0344024f02e50093c2a24024f07710093c2b74024f0d2505b9402660d72009981918026600e2009981798026616320099813c80266002200998687802660642009981928026617820099805580266006200998003802660626009982818026609f60099827f8026610e2009980bc8026602460099804c8049e06760127836b8049e0d8e012784738049e0b860127843b8049e16b6012782df8049e1166012782dd8049e0b6e0127808b8049e0b66012785508049e01a2012785568049e0262012780c78049e0f4e012782a28049e0f1e012782498049e0936012782f8817ea013302f3004cc0c4c013306b9004cc0c8c01330d0f004cc0c8401330325004cc12dc013304fb004cc1224013300990093c239c024f05c30093c2c0c024f0b5b0093c16fc024f065f0093c16ec024f05b70093c045c024f05b30093c0344024f0a250093c2f8c024f01310093c21b4024f01b30093c1514024f0b750093c04ac17890123835c8048e0646012386878048e0642012381928048e0d9a012382e28048e0b82012382de8048e0b72012382da8048e05ca012385448048e15ba0123856a8048e157a012383ad8048e09ca01238552835fa01330489004cc0bcc01330313004cc1ae401330323004cc343c01330321004cc0c9401330505004cc12dc013304fb004cc0264024701230093c170c024f0b030093c2d6c024f05bf0093c1574024f05f50093c16ec024f0c030093c045c024f030f0093c0344024f0a250093c0624024f018f0093c21b4024f08e10093c25b4024f027d0093c175c0bc9012382448048e0d72012381918048e1a1e012381908048e064a012383668048e01da012380688048e022e012382dd8048e1862012380908048e032201748090c343c024306cd0090c29d4024303210090c28fc024309e90090c291c11c9) (ReplayFast.packedGroup 4 0x2660d72009981918026600e2009981618026616320099800280266013200ff8018803fe05ca00ff8544803fe002200ff8189803fe1a1e00ff8190803fe064a00ff8261803fe097e00ff825b803fe09f600ff807f804361576010d80d980436040e010d82ad804360ab2010d812180436021a011180278044609ca01118371804461322011183368044603d6011183ad8044604da01118153804460aa20d468027c1b34009f05c50027c1704009f05bd0027c16e4009f05b50027c35fc009f037f0027c013c06d9010d8161804360a62010d8261804360976010d825e80436096e010d827d804360ff6010d827a8043615fe010d81678043609b2010d83898043609be010d815b804361a3e010d80bd81d6a01ff02e5007fc310c01ff0c7d039d4026605ca00998366802660b8a009982e0802660b7a009982dc802660b6a0099835c802660646009981008026603fa0099819a8026616a600998272829f2000b06b90002c0c8c000b00710002c0b0c000b0b190002c0bcc000b05310002c0044000b00ab0002c001c000b0d0f0002c0c84000b03250002c1594000b018f0002c0264000b010d0002c001401ff0111007fc13d401ff0117007fc0c4401ff0b05007fc054401ff014f007fc03fc02470ccb0091c0804024701fd0091c0cd40247032d0091c1614024705690091c2e14024707d50091c0ccc024703010091c1a3c024708ad035a4045e00e2))
def a15 : List (Nat × Nat) := [(2,0x7c83c41c00cf049810407c020), (39,0x1c009c04c024c082021), (56,0x7e03e41e20e0067824c08203e), (76,0xf9078838019e0ac049810407c010), (144,0x1abccba1c50b0024c10007f03e81840bc020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d835c801760646005d800280176194a005d8103801760402005d836f801761a1e005d819080176064a005d826f801760022005d80b68017600ba00718275801c60b2a026e802ec001400bb02cb002ec1ae400bb0323002ec329400bb0207002ec141400bb0be5002ec156400bb04df002ec343c00bb0321002ec0c9400bb06df002ec080400bb0011002ec05b400bb066d002ec08a400bb02f3002ec001c00bb0cf9002ec212400bb01bd002ec24dc00bb0565002ec063c00bb00e5002ec038c00bb00df002ec037400bb0689002ec00b400bb0569002ec1fa400bb0553002ec017400e306690038c34ec00e300f10038c078c00e300710039c0d8c00e703770039c266c00e7044d04e8401c605b60071800c801c61afa00718416801c600ea00718039801c600be00718355801c61122007180aa801c616f60616802fc054c00bf005f03d44017619f2005d83668017607b6005d81be801760bde005d84368017601e6005d82df816ea005b06b90016c0c8c005b00050016c3294005b02070016c15a4005b04770016c1414005b0be50016c1564005b02010016c1fa4005b06df0016c0bcc005b00070016c343c005b03210016c0c94005b05030016c13ec005b04ff0016c21c4005b01790016c0bec005b057b0016c1f9c005b058b0016c2acc005b00cf0016c037c005b00e10016c063c005b005d0016c0bdc005b016d0016c1a24005b013f0016c2124005b01090016c1d7c005b04df0016c19b4005b002d0038c170c00e30b2d0038c296400e308770038c238c00e305bf0038c078c00e305f30038c16ec00e304570038c218400e3081b0038c298400e300190038c0ba400e3005f0038c25ec00e30c5f0038c01d40d55005d835c801760646005d800280176194a005d8103801760ad2005d823b8017605e6005d8003801761a1e005d819080176064a005d83f4801760dbe005d83f3801760b16005d82828017617ca005d855980176019e005d80728017601c2005d806f8017601b6005d82a48017605f6005d8100801760022005d80188017600e2005d80618017600f2005d802e803ae0d1200eb82688312200e3038b0038c0ed400e303630038c0ddc00e3044d068b401760d72005d819180176000a005d865280176040e005d82b48017608ee005d817980176000e005d8687801760642005d8192801760fd2005d836f801760b16005d82828017617ca005d855980176019e005d80728017601c2005d806f801760ab2005d81008017600ba0071803c801c6147600718519801c60cda00718144801c603ba0071800c801c619360071808182562006306cd0018c1714006305c10018c16f4006306b90018c343c006303230018c0c840063038d0018c0e9c0063086f0018c180c006303bf0018c32cc006304570018c16cc006300eb0018c03bc00630cf705b5400460d320011826f81552000b03130002c1ae4000b05050002c0044000b00310002c001400e302f70038c01c401ff0abb007fc261c01ff010d007fc1a6401ff04df007fc164401ff00ff0088c15ec02230ba10088c09f402230d450088c08040223020702aa403fe002200ff8002803fe00e200ff817b803fe006200ff84c3803fe021a00ff835c803fe1a1e00ff8121803fe151200ff80e3803fe036600ff8189803fe157600ff808b803fa021b0b3d0086403fe09f600ff825b803fe064600ff8167803fe062600ff855d803fe098600ff825f803fe097600ff834c803fe09be00ff8105803fe022200ff807f8048e199e012380ed8048e040e0123837481c5a022f06b9008bc0c8c022f06cd008bc15e4022f0c31008bc2b5c022f0577008bc16ec022f0201008bc032410c1011181918044609f60111804c803fa021b02f70086c04bc15d500ff825b803fe09f600ff8191803fe09ee00ff8282803fe0d3200ff82c8803fe0aaa00ff85a882e8201330207004cc1954138900718018801c6000a0071817b801c6151200718172801c60d7200718008801c6015600718191801c61a1e00718190801c6064a00718366801c60b8a007182e0801c60b7a00718282801c60a060071827d801c600e2009985e0802660676009985f1802660d3a0099819a80266067e009982d9802660aba0099866f80266018e0099806080266019200998300802660c060099857e802661532009985798026617760099833b802660ad200998275802660b0a009985d08026608ee00998565802660c3a0099851180266115a03328038c00c400e300050038c0bdc00e30a890038c004400e306b90038c0c8c00e30d0f0038c0c8400e303250038c12fc00e304b90038c12f400e305310038c0b0c00e30071004cc1d5c013304e5004cc087401330099007fc15ec01ff024d007fc0a0c01ff055d007fc19cc01ff0713007fc203401ff06b5007fc1c3401ff076b007fc0a9c01ff0a99007fc2bb416790099835c8026606460099828180266096e0099827d802660e36009982bb8026609ee00998060802660a22009983b282a6200e306b90038c0c8c00e302c30038c2c6400e305310038c001400e302f70038c00c400e300110038c343c00e303210038c0c9400e306cd0038c171400e305c10038c16f400e304bf0038c12dc00e304fb0038c130400e30b090038c13d400e30b910038c0b3c00e30071004cc137c01330b3d004cc3374013302b7004cc026401ff0a31011140266036e009982b580266047607188038c1ae400e303230038c130c00e304bd0038c12dc00e304fb0038c136400e305950038c157400e3065f0038c0b4c00e307130038c160400e302b70038c07f400e30cbf054e400160d7200058191800160aa60005803880016000a0099817280266013200ff816c803fe00b200ff8028803fe00aa00ff81bf803fe134200ff863e803fe09ca0a7c804cc0014013302e5004cc01c4013302c3004cc1ae401330323004cc1414013304bd004cc12dc013304fb004cc130401330099007fc2f9c01ff04f3007fc1a7401ff0c43007fc1d5401ff0a8f007fc06bc09ed) (ReplayFast.packedGroup 3 0x7984ee801e60b7600798250801e60b7e00798537801e611ca00798144801e60b8600798538801e603ca0079800c807ca00eb0005003ac094400eb02cb003ac13ec00eb04b7003ac1ae400eb0323003ac00b400eb02cf003ac329400eb02f3003ac1b7c00eb0201003ac081c00eb0569003ac11dc00eb005d003ac001c00eb0d0f003ac0c8400eb0325003ac141400eb0be5003ac01c400eb0ab3003ac1fa400eb058b003ac033c00eb00e1003ac039400eb0073003ac157400eb0713003ac0c3c00eb04f7003ac0be400eb0bc7003ac08dc00eb01e500b7401ce0d9a00738581801ce186200738420801ce0b7600f48038c0c8c00e306cd0038c32bc00e3026f0038c16cc00e30c310038c16ec0b6d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d836f800b617ca002d83f4800b60402002d8103800b60ad2002d823b800b6005a005d81678017600ba00718038801d60b1600758559801d6019e00758070801d601c600758072801d600e6007582ae801d609ee00758389801d605f200758187801d600ea007982d9801e60bfe007986cc801e60b6e00798300801e60c0600798573801e61272) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d8652800b605e6002d8165800b604a2002d8003800b61a1e002d8190800b6064a002d8366800b60b8a002d82e0800b60b7a002d82dc800b60a0a002d825b800b609f6) (ReplayFast.packedGroup 0 0xb60d72002d8191800b6000a))))))
def a16 : List (Nat × Nat) := [(2,0x1f20f1070033c126041), (8,0x7141f20be05b82b8150093), (22,0x1f20f1067824c122041), (24,0x9404781f20c805b02b815809e04e024c09804101b00c0052020), (47,0x97019c09e03e01800bc05200e), (57,0x71425c12807282d815c0a804f024c070030), (76,0xf907883901a80cc06282a4148091), (139,0x1fc0f107703941a00cc049824408203f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2183f68360a000f06b90003c0c8c000f0d0f0003c0c84000f03250003c1b34000f05c50003c1704000f05bd0003c16e4000f05050003c13fc000f04b90003c12dc000f04fb0003c001c004300050010c094400430ca50010c0bcc0043002d0010c008400bb0291002ec22fc00bb01fb002ec15a400bb0071002ec030c00bb0be3002ec0ce400bb069d002ec0cfc00bb032d002ec16cc00bb0d99002ec175c00bb0485002ec16dc00bb05bb002ec16fc00bb0b17002ec2cac00bb05c3002ec239c00bb0629002ec0174018f030b0063c09cc018f06b50063c09b4018f02cf0063c1694018f0a270063c08c4018f01d30063c2124018f01bd0063c032c018f0d690063c129c1439005d835c801760d9a005d8016801760646005d8687801760642005d819280176000a005d8010801760522005d8038801760186005d85f1801760b66005d82db801760b76005d858b801760a0a005d819c801760bae005d834e80176067e005d82df801760b86005d8473801760c52005d845f80176194a005d8179801760596005d812880176096e005d827d8017600ce005d802e8031e05ee00c780658031e03ce08488038c0a4400e302cb0038c094400e303230038c098400e305670038c01c4018f056b0063c031c019f05490067c0954019f0c8b0067c21f4019f04e5043c4031e0a2200c781308031e059600c781288031e0a0600c7825b8031e09f600c780f58031e09ee00c7813e8031e027a00c786648031e02b607d68038c159c00e302610038c22fc00e302910038c329400e302cb0038c094400e304b90038c09cc00e300710063c2034018f01f70063c1bfc018f02a90063c0a9c018f0571043e4030e059600c381918030e096e00c3827d8030e178200c386088030e194200c380338030e04e601a88033c0b2c00cf02510033c0c1400cf03130033c0c5c00cf03230033c019c018701eb0061c137c0d2500218016800860d720021819180086000a002186528008605e6002181658008604a200218003800861a1e0021819080086064a00218366800860a0a0021825b8008609f6002180108030e19f200c3826f8030e018600c785e08031e182200c786508031e021600c780d48031e008200c7834f8031e00ce00c781888031e176600c782bd8031e186200c782898031e0b2a00c782bb8031e15b200c782dd8031e0cda00c7817a8031e09e600c7823c8031e10c200c780678031e14be00c7800b8031e019200c7807282582018700210061c137c01870cf90061c00b4018700050061c0b2c018702510061c1ae401870d0f0061c0c8c018704b70061c13ec0187069d0061c0cbc0187033f0061c1574018700c90061c05540187005d0061c14c401870ca10061c042c018701a9003340176005a005d85f1801760b66005d82db801760b76005d82df801760b86005d8366801760d72005d853780176162e005d82e2801760b82005d82de801760b72005d82da801760656005d85d6801760d3a005d8480801760646005d800280176194a005d8179801760596005d8003801761a1e005d819080176064a005d8114801760676005d858780176031e005d82b2801760db6005d81728017608f2005d83f6817e20043002d0010c1ae4004303230010c001400430ca50010c0bcc004300070010c343c004303210010c0c94004306cd0010c1414004302db0010c008400bb0203002ec017401870be30061c0ce40187032f0061c1a440187032d0061c16cc018705d70061c030c018f04710063c1214018f05b70063c034c018f05bb0063c0394018f05bf0063c2bdc018f05c30063c2ca4018f025f04734017604ea005d8271801760596005d8128801760646005d82818017600ba00c781478031e04c200c784dd8031e034600c782888031e00ea00c782a48031e04fa00c7809e8031e199200c780ad81f5a00eb04b7003ac13ec00eb0c8b027b401760596005d812880176096e005d827d801761456005d85e0801760aba00668010c00b4004306b90010c0c8c004300050010c3294004302cb0010c094400430d0f0010c0c84004303250010c13fc004304bf0010c13040043073b0010c07bc0043005d0010c098c00430021003ac205400eb02d3003ac26ec00eb0245003ac0a3400eb0533003ac1a7400eb07e5003ac1d8c00eb06fb003ac2f0400eb0b8f003ac1d6c00eb026703b2400860d720021819180086000a0021865280086005a0021868780086064200218192800860e76002182b48008605e60021816580086000e0021825b8008609f600218139800860d6a002181678008600420075803c801d617820075819f801d60d2200758198801d6018e0074803cc13cc04b50075819f801d6065e0075863481a42004306b90010c0c8c004300050010c3294004302970010c0944004304b90010c13fc0043026d0010c09cc004305a50010c0174004302630010c13ec004304b70010c0b3c004306b50010c08c4004302490010c0b5c0043002d0010c343c004303210010c0c940043073b0010c1fcc0043030b0010c07bc004305690010c11dc004302f30010c0b2c004300070010c0b1c004302150010c26d4004302290010c034c004300d90010c0384004300e50010c03a4004300750010c01e4004300210071c07a4065100798165801e60d7200798687801e603fe0956803ac2a6400eb030d003ac343c00eb02db003ac0efc00eb0331003ac0f3c00eb03b5003ac0dec00eb09dd003ac346400eb0b7d003ac017c00eb003704ad401760d72005d819180176000a005d865280176005a005d8687801760642005d8192801760e76005d80f7801760d9e005d802e801d6109200758130801d6137600718136808ba00bb0569002ec11dc00bb06b9002ec0c8c00bb0005002ec329400bb002d002ec343c00bb0321002ec0c9400bb073b002ec0bcc00bb02cb002ec001c00bb04b7002ec13ec00bb01bd002ec32cc00bb0565002ec036400bb00e1002ec039400bb0073002ec008400bb02d3002ec281400bb02cf002ec0bec02dd) (ReplayFast.packedGroup 3 0x3210061c0c94018704bf0061c1304018701b70061c22bc018707630061c0b94018702f7068a40176097e005d826080176155e005d856e80176036e07628016c1ae4005b0d0f0016c2f8c005b05b30016c16dc005b05bb0016c0cfc005b0b2b0016c0cdc005b019d0016c1b34005b0b170016c1414005b03390016c175c005b05bf0016c170c005b08e70016c18cc005b0a6f0016c1a74005b032b0016c0c8c005b02db0016c2124005b00cb0016c0084005b0d150016c0bcc005b0aaf0016c2b4c005b0ac50016c2b74005b05690016c2ac4005b006b0016c2bf4005b07f30016c0cec005b093f0016c260c005b018f030f400860d9a002182e2800860b82002182de800860b72002182da8008605ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8595800b6000e002d819b800b6033a002d8366800b6162e002d8282800b60672002d82eb800b60b7e002d82e1800b611ce002d8319800b61626002d857b800b60646002d8190800b6064a002d8185800b6005a00c7802e8031e0f1200c780af8031e018600c781978031e019200c785948031e164e07848061c1ae4018703230061c343c0187) (ReplayFast.packedGroup 0 0xb60d72002d8687800b617c6002d82d9800b60b6e002d82dd800b6067e))))
def a17 : List (Nat × Nat) := [(3,0xf9078833c126041), (16,0x3e41c209e0498240082021), (22,0xfe07c83a41c20cf0498240082010), (46,0x78038419e09f0498240082031), (51,0xe283f81fa0f907883b81d00e106a033c120084), (56,0x38a0ff07c83c41c20cf06002bc126090), (58,0xff07e03e41c80e1067833018a093), (60,0x4001fa0f9075838419a0ad), (97,0x19741fc0f0070833c15e09f0498178082030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf83f08169a019300c70064c037c019300db0064c11c4019302530064c1fa4019306df0064c001c019306b90064c0c8c01930d0f0064c0c84019303250064c1414019302f30064c025c01930bc70064c08dc01930caf0064c2f54019300450064c1134019300230064c26e401930d170064c20640193077b0064c0bfc0193048f0064c00cc019302d10064c110401930cf70064c2a64019305c30064c2c0c019308e30064c16fc0193085f0064c0bec019305bb0064c1ee401930ca70064c2e8401930ab50064c13a4019301e10064c2dcc01930add064b4031e08e200c781298031e0fd200c7836f8031e060a00c780038031e0d7200c781918031e1a1e00c781908031e064a00c7827d8031e02f200c782828031e05b600c7801d8031e05e600c7804b8031e178e00c7811b8031e17aa00c782438031e008a00c782268031e004600c783238031e0c3e00c785638031e131a00c7869f8031e106a00c782e18031e14b200c7867d8031e0b5e00c782df8031e14f600c782dd8031e14a200c785c38031e05fe00c781688031e01f600c781e68031e11c600c782a48031e0f7200c7859b8031e194e00c785d08031e153200c782748031e156a00c780e882dca012f02f3004bc1b34012f05c5004bc1704012f05bd004bc16e4012f06b9004bc0c8c012f04fb004bc16cc012f05b7004bc16ec012f05bf004bc30c4012f05c3004bc2634012f009f004bc025c018f00a30063c17fc018f06010063c15a4018f0d1b0063c138c018f06550063c2ac41581003b836f800ee000e003b835c800ee0646003b8687800ee0642003b8192800ee018e003b82d9800ee0b6e003b82dd800ee0b7e003b82e1800ee131a003b835c800ee0646003b8687800ee0642003b8192800ee0dbe003b8063800ee0b66003b82db800ee0b76003b82df800ee0b86003b8473800ee0d8e003b8366800ee162e003b83f4800ee000e003b82e2800ee0b82003b82de800ee0b72003b827d800ee02f2003b8589800ee007600c9851680326109200c98084803261a2a00c98172803260b1600c9802380326109e00c983f3803260ff200c981b580326033a00c98498817fa018f0bc70063c08dc018f04870063c011401a9003b82df800ee0b86003b8473800ee1132003b8363800ee0d9a003b835c800ee1862003b8129800ee0dbe003b8191800ee1a1e003b8190800ee064a003b82e2800ee0b82003b82de800ee0b72003b8282800ee063a003b815f800ee04c2003b85d4800ee005a003b806a800ee1946003b823e800ee090a003b8243800ee0dae003b854c800ee046e003b8156800ee184605fe8016c1fa4005b06b90016c0c8c005b04b70016c13ec005b02e50016c162c005b07090016c1f9c005b0255027b400ae060a002b8003800ae0d72002b8191800ae1a1e002b8190800ae064a002b8366800ae0b8a002b82e0800ae0b7a002b819b800ae17c6002b834e800ae0b66002b8016800ae19f2002b815f800ae0d22002b8238800ae0056003b82b3800ee00ba003b8573800ee0186003b8072800ee007600c781728031e03d200c786778031e059200c786768031e04ba00748061c343c018706cd0061c2f8c018705b30061c16dc018705bb0061c2bdc0187032f0061c2ca401870cf90061c1a4401870b170061c1414018703390061c175c018705bf0061c170c018708e70061c18cc018704c30061c0b6c018704c10061c2ccc0187025f0061c1e1401870a990061c0cb4018702ed0061c087c018704e90108400ee1202003b806a800ee1946003b8243800ee0676003b82b0824ea0057002d0015c33e4005706910015c11c4005705050015c1ae40057069d0015c2ea4005702610015c0afc0057031d0015c2f8c005705b30015c16dc005705bb0015c16fc005705c30015c239c005708990015c1b3400570a6f0015c2bdc005700070015c0cdc005703230015c343c005703210015c0c94005705c50015c1704005705bd0015c16e4005705b50015c269c005700210015c20e400570a710015c0314005700c30015c009c005700df0015c035400570ca30015c11f4005704850015c0cec00570a990015c0cb4005702ad06114009e17c6002782d98009e0b6e002782dd8009e0b7e002782e18009e0d9a002782e28009e0b82002782de8009e0b72002782da8009e0656002785d68009e0b620027825d8009e09720027825b8009e0f16002783c68009e004e002b8015800ee0bd2003b801d826520187002d0061c33e4018706910061c1b34018705c50061c1704018705bd0061c16e4018705b50061c269c018700c50061c1ae401870be30061c16cc018705b70061c16ec01870a6f0061c16fc018705c30061c343c01870a710061c2bdc018708390061c0084018705050061c1a7401870ba90061c0984018702bf0061c001c018703370061c0c8c018703210061c0c94018702f30061c02a401870aaf0061c2b4c01870ac50061c2b74018705690061c1bfc0187006b0061c131c0187029f0061c0cec018700750061c2f44018704890061c1fcc01870a990061c187c018703290061c037c12bd002d835c800b60d9a002d85f1800b60b66002d82db800b60b76002d858b800b60a0a002d819c800b60bae002d8003800b6066e002d8687800b60b7e002d82e1800b611ce002d8319800b60d3a002d8191800b60642002d8192800b6067e002d80ce800b61656002d80168030e018600c784248031e004200c780658031e1a2a00c781798031e155e00c785698031e158a00c7856e8031e0ad200c780e18031e00d600c7857e8031e174200c785138031e156a00c782388031e02ce00c784a182ab2018706b90061c343c01870be30061c16cc018705b70061c16ec0187033f0061c2cac018703370061c0674018706cd0061c2c5c018705050061c0ce4018705d70061c16fc018705c30061c239c018706330061c2c4c01870af70061c0174018700c30063c0cbc018f00c90063c2ca4018f0b270063c25d4018f07850063c1adc018f018b0063c2d8c0f1d) (ReplayFast.packedGroup 3 0xaf50067c17e414f50045854c80116055a0a9c8011c0324004700c70011c037c004700db0011c11c4004706b90011c1a64004702530011c1fa4004706df0011c001c004703230011c343c004703210011c0c94004705050011c2f1c004702370011c32bc00470bd50011c01140047044d0011c008c019f09b90067c345c019f08190067c27c4019f02ff0067c123c019f00330067c0b44019f04410067c33dc019f05c30067c2c0c019f08e30067c217c019f02fb0067c1ee4019f0ba10067c033c01a70cab0069c14c401a702c506824033e153200cf82618033e097200cf82608033e09d200cf80f08033e192e00cf81078033e042600cf82928033e0a3e00cf83af8033e0fea00cf80da8033e03f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd382da8034e0b7e00d382e18034e11ce00d384c48034e175a00d3835c8034e14de00d3857b8034e1a1e00d385388034e019e00d3849d8034e0cae00d3853d82722019f05bf0067c170c019f06cd0067c29bc019f0d0f0067c29c4019f05c50067c1704019f05bd0067c16e4019f05b50067c239c019f09890067c2eb4019f0af70067c257c019f) (ReplayFast.packedGroup 0 0x34e0d9a00d382e28034e0b8200d382de8034e0b72))))
def a18 : List (Nat × Nat) := [(17,0x5d007c838419e093048810407c037), (19,0x8f024c12005e02a00f806e02000f804001c004), (21,0x3e41c20cf0498240082010), (22,0x4001f20e407083781a009e0498244082021), (29,0x2800f9070833c12609102080f8070030), (34,0x4001fe0fd07a02b012603a), (75,0x2e883e41e00e10498244082031), (97,0x71425c0ff057027c12609003880f8060010), (99,0x14007c838419e093048810407c037), (100,0xf9070833c12609102080f806e031), (103,0x197438a11e04c024c07c03b01b808003e01d), (105,0x197423c09c04c024c08203e01d80dc04001f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5af02f14025e1a1e009783668025e0b7e0097857b8025e14de0097867b8170a007706cd001dc1714007705c1001dc16f4007706b9001dc343c007704fb001dc05e4007705b3001dc025c007705b7001dc180c007705bb001dc33e400770109068a400e60a060039827d800e609fe00398438800e6118e0039835c800e61a1e003980bc800e60a0a003981f3800e6131a0039869f800e6106a003981c8800e606de003984cb800e60786003982f3800e60b860039852c800e619f6003982d7800e608f200398023800e609120039867c800e60b7e0039853d800e61a4e003982dd800e601a2003982db800e601be003982d9800e6018e02368012c008c004b07e90012c1b7c004b00070012c1ae4004b03230012c343c004b03210012c0c94004b04fb0012c05e4004b05050012c140c004b04ff0012c1b84004b058b0012c0094007305bb001cc16dc00730863001cc16cc00730cf9001cc137c00730bc7001cc08dc00730bd5001cc042400730479001cc00e4007700a9001dc2b1c0077098d001dc34fc00770835001dc2964007705af001dc29ec007700c7001dc010c007700df001dc00ec01930abd0064c3404019305910064c337401930a990064c0ac4174100c784b18031e0f1600c782fd8031e006a05f08054c11e4015304870054c1ae4015304fb0054c05e401530d0f0054c0424015305030054c13fc015306470054c0674015300df0054c0e8c0153084f0054c2ebc015306c70054c16bc015308e70054c296401530a7b0054c258c0153078b0054c17ec0153003502f8400e60b660039811b800e6090e0039835c800e609f6003980bc800e61a1e0039867c800e602120039826f800e6058a00398298800e6064600398282800e609860039825f800e6096e00398068800e6031e0039801c802a6015200c780638032611ce00c9836380326109e00c980a680326180200c984be80326063200c9818a8032615e200c986a3803260e6a00c983b3803260a3600c9827b80326174200c981408298a018f01610063c0374018f04df0063c33e4018f02c50063c14c4018f0d0f0063c0c8c018f05050063c21dc018f0b030063c33f4018f0a2d0063c2a64018f0b650063c13b4018f030f0063c1d24018f07690063c2aa4018f02b105d0402a6031e00a9806e802a609be00a9867c802a60a6200a98281802a609f600a9827f802a610e200a98463802a60d7200a98687802a60d5e00a984c6802a6135a00a9843b802a619fa00a98459802a6180200a9854c802a6063200a98336802a6153a00a98586802a603da0768801cc33e400730503001cc13ec007304ff001cc21c4007308c7001cc1ae400730d0f001cc2af400730aed001cc0c540073002d001cc1abc0073098d001cc26b400730877001cc22cc1559002d804f800b60146002d8435800b6151a05688012c1fa4004b06df0012c1b84004b058b0012c001c004b06b90012c0c8c004b0d0f0012c0c84004b03250012c1b34004b05bf0012c2bdc004b0a6f0012c170c004b098d0012c0094005b002d001cc025c00730bc7001cc08dc00730bd5001cc33dc00730487001cc11e4007300df0323400b60d72002d8366800b6162e002d82df800b60b86002d8473800b61a1e002d8282800b6189e002d82eb800b60c66002d8537800b61862002d857b800b60b8a002d82e0800b60b7a002d82dc800b60aca002d806f800b602c2002d8642800b6162a002d82b4800b6151a002d82ff800b619ee03888012c16fc004b05c30012c239c004b06c70012c001c004b098d0012c1b34004b06b90012c29bc004b0af70012c1fa4004b06df0012c162c004b00230012c1714004b05c10012c16f4004b0d0f0012c0674004b00a90012c213c004b0cf90012c180c004b08530012c0e34004b05b30012c00ec004b00df067b4008e000e0023835c8008e1a1e002383668008e0a0a002380638008e02c2002380648008e0046002582d9800960b6e002582dd800960b7e0025858b800961862002582e18009611ce0025862780096131a00258363800960bae0025831980096004a002d801b800b60dae002d8298800b6058a002d8546800b6005a003982b4800e615320039858a800e60eda003980ce800e6174200398427800e6053e003981498056a006f06b9001bc1b34006f0b17001bc16fc006f05c3001bc239c006f0d0f001bc1414006f0c4f001bc175c006f0633001bc2c4c006f01a1001bc2924006f0787001bc051411c9002d8230800b608fa002d835c800b60d12002d8012800b60d9a002d8011800b60b66002d82db800b60b76002d858b800b60b7e002d82e1800b611ce002d8003800b6131a002d8687800b60a0a002d8627800b60bae002d8319800b61132002d8537800b61862002d857b800b60192002d8063800b602c2002d8074800b601ce002d806f800b601b6002d8238800b60d32002d83f4800b60dbe002d82e2800b60b82002d82de800b60b72002d82da800b60976002d825c800b6096e002d8370800b6151a002d82c5800b60ad2002d8069800b6162a002d8424800b60daa002d81ae800b6133e002d86ca800b6033a002d8130800b61752002d82d7800b61846002d818c800b6017a002d801b800b60072002d82f1800b6132a002d841d800b609260a648012c1ae4004b06cd0012c008c004b05b30012c16dc004b05bb0012c2c5c004b05bf0012c170c004b08e70012c001c004b098d0012c343c004b05050012c313c004b05d70012c18cc004b06c70012c30c4004b0af70012c0324004b00c70012c0584004b00e70012c037c004b00dd0012c1a64004b02530012c1fa4004b06df0012c0c8c004b03210012c0c94004b05c50012c1704004b05bd0012c16e4004b05b50012c12ec004b04b90012c12dc004b05ff0012c3214004b031f0012c0674004b01a10012c213c004b06d70012c0984004b05310012c1b84004b002d0012c0114004b00d30012c1b54004b035d0012c267c004b05af0012c249c004b05e30012c009401c309f10070c110c13d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x179000cc042400330479000cc121c00330647000cc037c00330097000cc16ec00330863000cc063c00330161000cc0394003300db000cc037400330007000cc140c003304ff000cc12fc003300a9000cc21dc00330b03000cc33f400330a2d000cc2a64003300c9000cc031c00330101000cc006401a308610068c085c01a308450068c278401a308d30068c2d14197500c9826f803260d7200c98687803260d8e00c984c480326109e00c9836b80326175e00c9855680326112e00c982d780326062a00c982538032615da00c9856a80326042e00c98545821820153044d0054c12ec015304b90054c12dc015308e70054c33dc015309890054c123c015304910054c2ebc01530a650054c1eec0153) (ReplayFast.packedGroup 2 0xd608f200358226800d6090e0035835c800d6064600358190800d605b60035852c800d6088200358077800d601ee003582d4800d6189e003583ff800d60ef60035801a80326092a08c2800cc1ae400330323000cc343c00330321000cc0c940033057d000cc13ec0033))))
def a19 : List (Nat × Nat) := [(12,0x2e803f81f80f9067827012607102080f806c02000f8074032004), (17,0x7c838419e093048810407c037), (18,0x7e83e41c20cf049824408203e), (22,0x17e01fa0f904981c4082031), (26,0x47023009303c018008202000f8074032005), (27,0x19742e009303e81c4082030), (28,0x7e03e41e00e10600278130093038010407c036), (29,0x2e883e41e00e1060024c12204101f00d804001f), (75,0x65d2e8071423c09c04980f804001f), (84,0x6af2e8047823811804e024c09e04501f00f007002000f8074032004), (99,0x70236184781b40d602f013c07c02000f807403200e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b7004ac16cc012b0237004ac0144012b0487004ac33e4012b0863004ac11c4012b003b004ac001c012b0567004ac0174012b00d5004ac0364012b0047004ac2f54012b01cd03f64011e1a1e004784308011e002e004782db8011e0b660047862d8011e18b20047808982632007f0261001fc33e4007f003b001fc0064007f002b001fc001c007f06b9001fc0c8c007f0d0f001fc0c84007f0325001fc12fc007f04c1001fc011c007f0567001fc0174007f0763001fc14dc007f02d7001fc0b94007f01cd001fc214c007f003f004ac16ec012b05b7004ac16cc012b0237004ac2f54012b0487004ac0354012b00d9004ac316c012b0c59004ac044c1319003f8130800fe057e003f835c800fe1a1e003f825f800fe0982003f8023800fe0ec6003f8122800fe0dfe003f814f800fe0dfa003f829b800fe05ca003f801d800fe0032003f8015800fe000e003f8191800fe0642003f8192800fe0d9a003f8282800fe1862003f861f800fe1742003f803a800fe061a003f817d800fa008f02610023c0afc008f06b90023c1b34008f05050023c011c012b0a99004ac0254013b05bb004ec30c4013b0ba9004ec1bf4013b06ff004ec0ad4013b029f05d040256008e009586708025615320095800c8025600420095867c80256005600958003802560d7200958191802560b6e00958431802560b66009585e380256017a0095856880256013a0095804a802fe014200bf8477801d2017b06b9005ec0c8c017b0d0f005ec0c84017b0325005ec16dc017b05b3005ec08dc017b0487005ec0064017b002b005ec0054017b0a99005ec00ec017b0b5f005ec0364017b00df005ec03f4017b0783005ec2dfc017b02d1005ec21ac017b04e9005ec3114017b0c5b005ec2f54017b04e502b84011e0032004780108011e04c20047815f8011e19f20047801d8011e000e0047835c8011e0646004786878011e0642004781928011e0d9a004782828011e08fa0047805e8011e0dfa00478023802fe187e00bf8581802fe186200bf8420802fe15a200bf82dd802fe0b6e00bf8431802fe0b6600bf85af802fe046e00bf8657802fe01ba00bf806f802fe006600bf867a802fe0b520cf6805ec11f4017b0019005ec0084017b02bf005ec33e4017b003b005ec00ac017b0007005ec1ae4017b0323005ec343c017b0321005ec0c94017b06cd005ec1414017b0295005ec2ea4017b0aaf005ec0c1c017b0b03005ec30c4017b0841005ec2b1c017b08e7005ec313c017b05bb005ec0054017b05d7005ec218c017b0861005ec3504017b00e505994011e08fa0047835c8011e0d120047800c8011e0042004781308011e057e0047867c8011e0076004780158011e000e004781918011e1a1e004781908011e064a004782818011e0632004783eb8011e0a16004781868011e0a560047828f8011e00ea0047817d8011e04960047801f8011e0b76004782db8011e10c6004782d98011e08e2004782308011e178e0047811b8011e0f9a004780198011e17aa0047805e8011e110e004780748011e0472004785ae80352007f06b9001fc343c007f06cd001fc16fc007f0b17001fc2c2c007f08e5001fc170c007f08e7001fc2634007f06b7001fc1b1c007f00a7001fc052c007f0133001fc1b5c007f09d5001fc0684007f016102b2400ee0d9a003b82e2800ee0b82003b835c800ee0646003b8282800ee09fe003b825c800ee05ee003b801d800fe19f2003f815f800fe04c2003f8685800fe0b76003f8618800fe1752003f837e800fe0dfe003f861f800fe053e003f803a800fe1742003f82a4800fe0496003f8118800fe056a003f82d2800fe1532003f8571800fe03a60b38801dc0bdc00770019001dc00ac007706b9001dc0c8c00770d0f001dc0c8400770325001dc1b34007705c5001dc1704007705bd001dc154c00770bc1001dc009400770023001dc319c00770039001dc212400770035001dc28c4133100398065800e6018a03c6801ac12fc006b04c1001ac06dc0ec50025817b80096097e0025826080096197e0025805f800961092002580db81d8a004706990011c2a64004704ed064f40066000e0019835c8006606460019868780066064200198192800660a060019827d8006609fe0019843880066118e001980bc800660aa60019828280066097e001983f48006600320023817b8008e00460025806580096018a0025865980096007e0025805f80096126a0025854c80096004a00358084800d6135a003585e6800d6127a00358427800d6078e003581d8800d60d8e003584f0800d6193e0035804f800d611ce003582b4800d609da0035843b800d61606003584d7800d6145200358654800d6145a0b788012c0064004b00230012c02fc004b0cb30012c0bdc004b06b90012c1b34004b05050012c33e4004b02bf0012c0984004b02950012c342c004b06ff0012c2d3c004b05bb0012c0a7c004b0c3105d04008e00320023817b8008e0dbe002383668008e0b8a002382e08008e0b7a0023835c8008e0a0a002384248008e1082002385e38008e19f20023815f8008e04c2002385d48008e0dfe002382d98008e15ce0023859c8008e053e002385a782e82003306df000cc008c003300190012c2124004b0cf901c6400660d7200198191800661a1e0019819080066064a00198003800660dbe001983f480066004600198012800660072001982a980066003200358172800d60b1600358023800d60fce00358657800d60ff2003581b5800d606ca003581b8800d6194e0035856c800d60b6600358334800d6028a0035867c800d60342003582bc800d60b6e00358516800d6179a0035829c800d60b76003580c9805d2003306b9000cc0c8c00330d0f000cc0c8400330325000cc001c003306df000cc1fa400330023000cc009400330039000cc0c1400330317000cc00ec00330237000cc32bc00330bd5000cc121c00330479000cc191c003300dd000cc036c003300df000cc025c003305bb000cc218c00330035000cc33e40031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc580e681fb2017f0019005fc00ac017f06b9005fc0c8c017f0d0f005fc0c84017f0325005fc08dc017f0051005fc001c017f003f005fc02f4017f0cf9005fc00ec017f06cd005fc0054017f00a9005fc218c017f039d005fc16ec017f0baf005fc2bdc017f05af008c402f615ba0aae8054c00640153002b0054c1ae401530d0f0054c0054015303230054c0c84015303250054c08dc015300510054c121c01530caf0054c11c40153003b0054c0354015300dd0054c0364015300db0054c037c01530b950054c03f40153089f0054c1e0c015302d10054c027401530bd50054c27bc015300a904714027609ca0570804ac0064012b002b004ac1ae4012b0323004ac343c012b0321004ac0c94012b) (ReplayFast.packedGroup 2 0x25619f20095801d8025600320095801580256000e0095835c8025606460095868780256064200958192802560d9a0095811b80256090e0095802880256017e009585e380256012a00c582dd803160b7e00c5857b803160b8600c5847380316131a00c584c480316175e00c582d780316169a00c5808f8031610a6))))
def a20 : List (Nat × Nat) := [(12,0x1f20e1067824c122041), (17,0x7141fa0f905f02dc12603a), (18,0x3f81c20cf049810407e03b), (26,0x1c20cf05f02bc13e093), (28,0x1fc0b6049810407e01f), (29,0x1f20e1067824c08203f), (31,0x3fc1f20e106782f8126041), (35,0xc681c508803c01c20c0057024c1200300100074032011), (74,0x17401fe0f9070833c126041), (78,0xf90708264126088), (84,0x5d007c838419e09302080dc06001f), (94,0x1e00bf0498240082031)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55000cc0dfc003309a1000cc31f4003304e5053e4003e0d72000f81918003e1a1e000f81908003e064a000f81828003e0032000f80158003e0042000f85e08003e001e00338172800ce00a20033867680b22001f00190007c00ac001f06b90007c0c8c001f0d0f0007c0c84001f03250007c0084001f0bc10007c00ec001f00070007c13ec001f01790007c00cc001f000f001fc32bc007f0561001fc16cc007f0849001fc16dc007f0109001fc00fc0b75003385e0800ce058a0033835c800ce1a1e00338191800ce0d9a00338183800ce1606003382bd800ce0af200338618800ce158e00338568800ce145a00338473800ce0aee003382dd800ce1312003380ce800ce0b6e003382b2800ce0b660033806c800ce046e003385d7800ce0066004785ea8011e09ca0047812b81682006705af0019c1ae400670d0f0019c044c006703210019c236400670a930019c0f2400670d3b05a64003e0032000f80158003e0d72000f81918003e1a1e000f81908003e064a000f80108003e1782000f801d8003e000e000f804a8003e001e003381c0800ce046e003381c3800ce0b66003380ce800ce0b6e003382b2800ce0b760033806c802fa001f00070007c0064001f002b0007c1ae4001f03230007c343c001f03210007c0c94001f00210007c2f04001f00950007c00ec001f04870007c003c006708490019c0284006700a90019c11e4006700d50019c0364006700bf0019c16ec006700330023c010c008d00bf8010802fe007600bf800c802fe005600bf8003802fe0d7200bf8191802fe1a1e00bf8190802fe064a00bf868a802fe020a00be8054c1ae401530d0f0054c2f54015303730054c16cc015305b70054c16ec01530b2b068a40286039a07ec8023c121c008f06b90023c11e4008f00470050c036401a900438110800d2006700330021c1434008705b70021c16cc008700210021c003c008708490021c098c008704870021c001c008700190021c00ac008706b90021c0c8c00870d0f0021c0c84008703250021c2f04008700950021c0b1400870c110021c00ec008705050021c13fc008704b90021c12dc008704fb0021c20fc008708630021c1f9400870bd50021c2d7c008700d90021c011c008701b70021c2e9c008708af0021c010c014304d10050c2cc40143087b0050c13dc014305a50050c09ac0143023101244010e058a004386c28010e18820043812d8010e04d2004381338010e09ee004380e98010e045a07368019c16dc006705b30019c00840067000f0019c2124006704870019c001c006700190019c00ac006706b90019c0c8c00670d0f0019c0c84006703250019c2f04006700950019c0b1400670c110019c00ec006705050019c140c006704ff0019c130c006704bf0019c12e4006704b70019c13ec00670ba10019c00540067083f0019c218c00670bd50019c2d7c006700d90019c011c006700350019c22bc0067021b0019c1f64006700330021c1344008704e30021c1c940087068d0021c1bcc008702690021c099c008707b9027b400ce0a0a003385d3800ce058a0033827f800ce096e0033827d800ce166200338554800ce149e0033827b800ce0dba00338125800ce046601d2800ac137c002b02a1000ac351c002b051b039a4003e000e000f800c8003e0056000f835c8003e0646000f86878003e0642000f81928003e0042000f85e08003e012a000f81628003e1822000f801d8003e09f6000f80bc8003e0a0a000f82618003e097e000f80848003e007e000f82dd8003e0b6e000f82d98003e0152000f84318003e09be000f800780056174200158150800561a8e0015828d81cd2001f06b90007c343c001f00150007c121c001f000f0019c2a340067076d0019c15a400670a990019c11dc0067095f0019c037c01a9000f835c8003e1a1e000f800a8003e090e000f84358003e1a0a000f8007800ce12be003380198010e008600a1806f802860ef200a1823380352012b0505004ac0bcc012b00a1004ac2abc012b0ac5004ac01ac0ad1003f835c800fe0b7e003f868a800fe0b86003f8053826320043003b0010c00640043002b0010c001c004306b90010c0c8c00430d0f0010c0c84004303250010c1b34004305c50010c1704004305bd0010c141400430cf90010c00fc004300bd0010c0254004305b30010c16dc004306030010c16ec004304710010c16fc00430af70010c2c5c00430c310010c29bc00430b0b0010c170c004308e70010c313c0043098d0010c175c004306330010c005c004300210062c0314019300d10064c032401b700bf006dc036401b70029006dc035401b70487049d400860d9a0021835c80086012a002182d9800860b6e002182dd8008618620021815f8008600320021801580086060a002181918008605ca0021802880086004200db86778036e059200db812e8036e0ac200748068c1ae401a30d0f0068c006401a3002b0068c025401a305b30068c1b3401a305b70068c16ec01a30af70068c005c01a30c310068c171401a305c10068c16f401a30cf90068c180c01a304710068c001c01a3003f0068c02f401a3003b0068c0c8c01a303210068c0c9401a305b90068c16d401a300c50068c032401a300bf0068c036401a300d50068c11f401a304870068c2a6401a3021f04cf40326096e00c9827d8032618e600c98646813da018b06b90062c343c018b00190062c00ac018b00950062c16cc018b06cd0062c16dc018b05bb0062c2bdc018b00170062c16fc018b05c30062c239c018b0b170062c001c018b098d0062c1414018b0c4f0062c175c018b06330062c1b1c018b0c310062c1714018b05c10062c16f4018b0cf90062c180c018b04710062c00fc018b00bd0062c00ec018b03230062c0c84018b00750062c1b5c018b02fb0062c0684018b09410062c288411c9001783668005e0b8a001782e08005e0b7a001782dc8005e0b6a0017869c8005e002e0600805fc343c017f06cd005fc2c2c017f0c55005fc1e0c017f04e5005fc0b440ae1) (ReplayFast.packedGroup 3 0x5b70010c16ec004305bf0010c2c5c00430c310010c170c004308e70010c313c0043098d0010c28bc004306c70010c175c0043009f0010c32140043084f0010c1b5c004301930010c030402e90019835c800660646001986878006606420019819280066001e0019800c8008605ca00218003800860d9a002182e2800860b82002182de800860b72002182da80086066a0021862180086066e002185f1800860d3a0021814580086067e002180268008616a6002182d980086109200218272800860b6e002185448008614fa002182dd8008605ee0021805e8008618fa0021819d80086006e002180c9805d2003302e5000cc1ae400330323000cc154c003302d9000cc016400330bc1000cc01440033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b82e1800ae1096002b84c6800ae145e002b8671800ae00b6002b8026800ae197a002b8424800ae0bfe002b8544800ae090a002b80a4800ae013e002b817b800ae1432002b8232824c2004306cd0010c1714004305c10010c16f4004305b90010c1ae400430d0f0010c1414004306750010c2a9400430cb90010c2a64004305b30010c17fc0043) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b8003800ae001e002b800c800ae0ff2002b8010800ae09ea002b83aa800ae05aa002b8366800ae0b8a002b82e0800ae0b7a002b82dc800ae0b7e002b858b800ae11ca) (ReplayFast.packedGroup 0 0x2b825e800ae05ca002b8260800ae0d72002b8191800ae1a1e002b8190800ae064a))))))
def a21 : List (Nat × Nat) := [(7,0xf9070833c126041), (10,0xe284001f20f407382dc164096), (11,0x2fc83fc19e093027804401e004), (12,0x3f81f20cf0498240082021), (16,0x3f81f80f907803801800ac0500274126041), (21,0x65d07f03e419e09d0498120082021), (33,0x1c20cf05b82bc13e093), (74,0xfd07c83c01c80930480104062011), (80,0xf9070827c132093), (84,0x1fc0f0060026012604101f00c0040018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8710053c05e4014f05530053c1414014f084b0053c0f84014f05fd0053c2f2c014f036d0053c0dfc014f03e30053c21dc014f05d70053c18cc014f04790053c121c014f004b0053c063c0c8d009f835c8027e1a1e009f80558027e00b2009f802d8027e163e009f802a8027e09fe009f81918027e09f6009f83918027e00a6009f83a78027e00ae009f82818027e10e2009f80bc8027e0aa6009f82828027e0e66009f83828027e11e6009f828b8027e0fca009f804f8029e014600a7823c8029e012200a783238029e109600a781f08029e0bfa00a785e58029e07c600a780c78029e10ee00a782eb8029e0c66004a8051c1ae4014706990051c33940151009f817a8027e107a0ab28048c1ae401230d0f0048c25dc0123092d0048c335c06f5005b835c8016e1a1e005b81c08016e079a005b81ef8016e06de005b8243824b200ab04b7002ac13ec00ab06b9002ac0c8c00ab04ff002ac1c8c00ab0053002ac1d3c00ab0057002ac13dc00ab0059002ac02ac00ab0d0f002ac137c00ab04e3002ac051c00ab0569002ac015400b70381002dc0f3400b7036f002dc121c12590055802c801560d72005580558015601460055802a802ca00af0509002bc14cc00af050f002bc168400af04df052b4014e09fe0053827d8014e0e460053802c8014e0d72005380558014e1a1e005381918014e096e005382988014e00ae0053827b8014e0cfa005382bb8014e15b2005380298016e0a1e005b80a68016e08f2005b82688016e05ea005b83988016e062a0aac802cc154c00b30059002dc069c00b7019d05e5401660a060059827d8016609fe0059843880166118e005984d680166033e03de802bc1ae400af00ab002bc343c00af0057002cc0e0400b303cd002cc0f7c00b3036f002cc121c12590057817d8015e0d72005780558015e1a1e0057802b801660aca005980548016600aa005980988016607ca005983e580f5200af06b9002bc343c00af06cd002bc00b400af009f002bc028c00af05b7002bc15a400af05bb002bc2a3400af08e5002bc2acc00af03ab002bc24b406c10055835c801561a1e005580a680156163e005582bd8015605f600558055801560642005582b2801561436005584bf801560152005580988015602c2005585208015616420055835b801560f9608e28029c14c400a706b90029c02ac00a70d0f0029c0c8c00a705030029c12dc00a704fb0029c1c6c00a704f70029c19f400a705770029c144400a7098f0029c067400a7014d0029c1cac00a705690029c0c6400a700a30029c1e3c00a7018f02b2401460d7200518055801461a1e00518191801460d9a0051825b8014609f600518010801460d4600518316801460b060051827b8014616aa0051833e801460aee0051818080146153e005182dd80146163e005180ce801460faa005182db800b2004304f50010c13c40041002b8007800ae000e002b835c800ae0646002b8687800ae0642002b8192800ae09ca002b801580146008e0051827a8014609e200208023c12dc008f04fb0023c18b4008f0595027b400ae007e002b800c800ae0d72002b8007800ae0156002b8003800ae0646002b8687800ae0642002b8192800ae0a06002b827d800ae09fe002b8438800ae118e002b80158011e008e005180d380146033e09ac8023c1ae4008f0d0f0023c338c008f04e50023c152c008f02ff0023c12fc008f04bd0023c1e9c008f01310023c1594008f0ad50023c011c00a303150028c2bb400a3004d0028c029c00a300a30028c15a400a305350028c0cfc00a303290028c2afc00a304870310401360a06004d827d8013609fe004d843880136118e004d84d6801360702004d81e180136090e06208023c1ae4008f0d0f0023c338c008f07a70023c0644008f05030023c13ec008f04ff0023c21c4008f08c70023c011c009b06af0026c2634009b09ad0026c21dc009b08b303c84011e0d72004786878011e097e0047825e8011e12a6004780538011e01460047819f8011e0a6a0568801fc003c007f06b9001fc0c8c007f0d0f001fc0c84007f0325001fc0bdc007f0a89001fc2124007f0227001fc02440071002b800c800ae001e002b8003800ae0d72002b8191800ae1a1e002b8190800ae064a002b82a9800ae07be002b85e5800ae0796002b81bf800ae033a002b80a6800ae090e002b8015800fe05ee003f8065800fe151208488015c0e7c0057084b0015c170c005705bf0015c16ec005705b70015c16cc00570baf0015c16bc005706b90015c296400570d0f0015c2c7c005703210015c12fc005704bd0015c1f44005705690015c14d4005703350015c029c00570b4d0015c28840ac90019800780066000e0019835c8006606460019868780066064200198192800660aa60019825f80066097a00198172800660032002b8015800fe1692003f8027800fe1512003f8272800fe0a6a003f8390800fe0076003f817b800fe15aa003f82b4800fe05a2003f8019800fe07be003f85e5800fe0796003f81bf800fe163e003f80ce800fe029a003f824381f42006704770019c1ae400670d0f0019c338c0067005b0019c014c006703810019c0e1c0067037b0019c0534006707d10019c24ac006701430019c11ac0067015d03cc400ae0032002b8172800ae001e002b8003800ae0d72002b8191800ae1a1e002b8190800ae064a002b825b800ae09f6002b83fc800ae0042002b827a800ae0ff6002b8015800ce09ee0033854f800ce0b2a0033802b800ce09ca0ad88015c12f4005702e50015c1304005706b90015c0c8c00570d0f0015c0c84005703250015c001c0057000f0015c0064005707f90015c0084005704f50015c1d5400570aff0015c1fec005702f90015c00ac006705bb0019c16dc006705b30019c21ac0067003b0019c2f54006700570019c312c006703df0019c2b0c00670a890019c0bdc0065003b82728264200670c7f0019c1ae400670d0f0019c154c00670b1f0019c330400670bcb0019c0f5c0067019d0019c05341261) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7230028c014400a70053002ac1d3c00ab0057002ac015400b7005b0048c2c7c0123009f0048c135c012300a70048c02cc012300910051c0d6c014703730051c02a4014703710051c028c017f014d005fc2b54017f012b005fc0d94017f0a150579402ce091200b3824380e12014f06b90053c02ac014f0d0f0053c140c014f04fb0053c13fc014f) (ReplayFast.packedGroup 1 0x15c001c0057000f0015c0164005700190015c1ae4005700ab0015c0c8c00570d0f0015c0c84005703250015c13fc005704fb0015c00ac00a3))))
def a22 : List (Nat × Nat) := [(12,0x1fc0f9067824c082021), (16,0x1fc0f907803801800bd0500274126041), (21,0x7f03e419e0c8050024c08203e), (25,0xfe078032018009c049818408203e01800a4042008), (29,0xf90648280132093), (31,0x3f81f20cf050024c08203f), (35,0x32018a0bc05c028013a093), (38,0x5001fc0f006002d813809304001c0082020), (43,0x10007f03e41ca0e006c03581900c5), (44,0x1fc0f0070024c102041), (83,0x1fc0fc072038018009c04c024c100071030010407c020), (89,0xfc04e024c08203d)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1753 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1753 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1753 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1753 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1753 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1753 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1753 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1753 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1753 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1753 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1753 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1753 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1753 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1753 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1753 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1753 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1753 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1753 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1753 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1753 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1753 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1753 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1753 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1753 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1753 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1753 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1753 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1753 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1753 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1753 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1753 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1753 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1753 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1753 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1753 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1753 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1753 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1753 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1753 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1753 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1753 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1753 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1753 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1753 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1753 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1753 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1753 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1753 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1753 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1753 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1753 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1753 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1753 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1753 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1753 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1753 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1753 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1753 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1753 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1753 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1753 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1753 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1753 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1753 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1753 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1753 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1753 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1753 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1753 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1753 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1753 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1753 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1753 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1753 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1753 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1753 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1753 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1753 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1753 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1753 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1753 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1753 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1753 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1753 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1753 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1753 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1753 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1753 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1753 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1753 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1753 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1753 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1753 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1753 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1753 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1753 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1753 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1753 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1753 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1753 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1753 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1753 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1753 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1753 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1753 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1753 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1753 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1753 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1753 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1753 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1753 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1753 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1753 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1753 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1753 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1753 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1753 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1753 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1753 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1753 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1753 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1753 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1753 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1753 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1753 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1753 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1753 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1753 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1753 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1753 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1753 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1753 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1753 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1753 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1753 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1753 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1753 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1753 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1753 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1753 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1753 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1753 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1753 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1753 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1753 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1753 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1753 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1753 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1753 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1753 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1753 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1753 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 40, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1753 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9768) : outRef i%2≠0 → outRef i/2<1753 ∧ newAt (outRef i/2)=i := by
  by_cases he0_76 : i<4864
  · by_cases he0_38 : i<2432
    · by_cases he0_19 : i<1216
      · by_cases he0_9 : i<576
        · by_cases he0_4 : i<256
          · by_cases he0_2 : i<128
            · by_cases he0_1 : i<64
              · have h := routePg0 ⟨i-0,by omega⟩
                rw [show 0+(i-0)=i by omega] at h
                exact h
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
            · by_cases he2_3 : i<192
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
          · by_cases he4_6 : i<384
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
            · by_cases he6_7 : i<448
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
        · by_cases he9_14 : i<896
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · by_cases he12_13 : i<832
                · have h := routePg12 ⟨i-768,by omega⟩
                  rw [show 768+(i-768)=i by omega] at h
                  exact h
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
          · by_cases he14_16 : i<1024
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · by_cases he17_18 : i<1152
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
      · by_cases he19_28 : i<1792
        · by_cases he19_23 : i<1472
          · by_cases he19_21 : i<1344
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · by_cases he26_27 : i<1728
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
        · by_cases he28_33 : i<2112
          · by_cases he28_30 : i<1920
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · by_cases he31_32 : i<2048
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · by_cases he36_37 : i<2368
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
    · by_cases he38_57 : i<3648
      · by_cases he38_47 : i<3008
        · by_cases he38_42 : i<2688
          · by_cases he38_40 : i<2560
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
          · by_cases he42_44 : i<2816
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · by_cases he45_46 : i<2944
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
        · by_cases he47_52 : i<3328
          · by_cases he47_49 : i<3136
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · by_cases he50_51 : i<3264
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · by_cases he55_56 : i<3584
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
      · by_cases he57_66 : i<4224
        · by_cases he57_61 : i<3904
          · by_cases he57_59 : i<3776
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · by_cases he64_65 : i<4160
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
        · by_cases he66_71 : i<4544
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
          · by_cases he71_73 : i<4672
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
  · by_cases he76_114 : i<7296
    · by_cases he76_95 : i<6080
      · by_cases he76_85 : i<5440
        · by_cases he76_80 : i<5120
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
        · by_cases he85_90 : i<5760
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
      · by_cases he95_104 : i<6656
        · by_cases he95_99 : i<6336
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · by_cases he102_103 : i<6592
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
        · by_cases he104_109 : i<6976
          · by_cases he104_106 : i<6784
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · by_cases he112_113 : i<7232
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
    · by_cases he114_133 : i<8512
      · by_cases he114_123 : i<7872
        · by_cases he114_118 : i<7552
          · by_cases he114_116 : i<7424
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
          · by_cases he118_120 : i<7680
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · by_cases he121_122 : i<7808
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
        · by_cases he123_128 : i<8192
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · by_cases he126_127 : i<8128
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
      · by_cases he133_143 : i<9152
        · by_cases he133_138 : i<8832
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
        · by_cases he143_148 : i<9472
          · by_cases he143_145 : i<9280
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
          · by_cases he148_150 : i<9600
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9768 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9768 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9768 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9768 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9768 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9768 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9768 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9768 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9768 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9768 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9768 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9768 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9768 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9768 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9768 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9768 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9768 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9768 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9768 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9768 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9768 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9768 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9768 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9768 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9768 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9768 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9768 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 25, newAt (1728+i.val)<9768 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1753) : newAt i<9768 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
