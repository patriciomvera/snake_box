import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1f8001f7001f1001df001dd001d5001d4001d0001cf001cd001ca001bb001ba001a20019d0019c001980019700196001590015700127001210011f0011e0011d0010d0010a000fe000f8000f3000c7000c5000c1000c0000bf0008e0008c0008b0008a00089000740006e0006a0006900068000670006500064000630006200061000600005f0005e0005d0005c0005b00055000490004700045000410003f else 0x395003900038f0038e00389003790036d0036a00367003660036400319003180031700316003120031100310002f3002f2002e8002e6002e1002e0002dc002db002d9002d1002d0002cf002ce0029d002990029700292002900028f0028d0028c0028a00287002700026d0026a002650025f0025a0024f0024e0024d0024c0024b002490024700234002300022e0022c0022b0020500202001fb001fa001f9) else (if page < 3 then 0x65900658006400063e0063b00637006350062f005fd005f7005ee005ec0058a005880058600585005820057f0057800576005750054a005490054700546005440054300542005410053f0053c0051c00519005130047b0047a004790047700476004750047400471004700046e0046d0046b0046a004690045b004530044f00436003e0003d8003ce003c5003c3003c1003c0003bf003b5003b3003b200396 else (if page < 4 then 0x7c7007c6007c4007c3007c1007bc007bb007ba007b9007af007a30079f007970079500794007910078e00789007880078700785007500074d0074c0074a0074900747007430073d0073b0073a007390073800735007320072b0072900728006ec006eb006e9006e8006e6006e4006c2006bf006bc006ae006ac006aa006a9006a6006a3006a10069a00699006650066300662006600065d0065c0065b0065a else 0x91a0090800907009060090500904008f3008e3008e2008e1008e0008df008de008cf008c9008c6008c5008c2008c0008ba008b9008b5008b4008b3008b2008b1008b0008af0088a00888008870088600874008720086e0086b0086a00869008670086600865008640086200861008600085f0085e00858008550084e0084b00848008420083e008290081f007d8007d7007d6007d2007ce007cc007ca007c9))) else (if page < 7 then (if page < 6 then 0xa01009fb009f0009e4009e3009de009dc009d5009d3009d0009cd009c7009c6009c4009c1009bd009bc009bb009ba009b9009b8009a2009a00099f0099e0099b0099a00994009920098c0098700984009820097f0097d009790096f0096d0096c0096a009690096700965009610095f0095d0095c009500094700941009400093b0093800936009320092f0092d0092c0092300921009200091e0091c0091b else 0xb1400b0600af800af700aec00ae900ae800ae200ae000adf00add00adc00acb00aca00ac800ac300ac200abf00abd00aba00a9b00a9300a9200a9100a9000a8e00a8d00a8c00a8b00a8700a8600a8400a8300a8200a7900a7600a7300a6d00a6b00a6200a6100a6000a5f00a5e00a5d00a5c00a5800a5500a5200a4a00a4900a4800a2c00a2700a2400a2000a1e00a1b00a1700a1600a1500a1300a1200a09) else (if page < 8 then 0xc4d00c4b00c3900c3800c3700c3600c3200c3000c0700c0600c0300bf300bf100beb00bea00be900be400be300be100be000bde00bdd00bd400bd300bd200bd000bcf00bcd00bca00bc900bc700bc400baf00b9000b8f00b8b00b8900b8700b8600b8400b8300b8100b7f00b7d00b7c00b7b00b7900b7800b7700b7200b7100b7000b6f00b6e00b6d00b6c00b5100b4300b4200b4100b4000b1d00b1600b15 else (if page < 9 then 0xd2600d2500d2300d2000d1e00d1c00d1b00d1a00d1900d0300d0100d0000cff00cf000ced00ce900ce500ce400ce300ce200cdf00cdd00cdb00cd700cd600cd500cd400cb500cb200cb000cad00caa00ca700ca600ca300ca200ca100ca000c9f00c9d00c9c00c9a00c9200c9100c9000c8a00c8500c8400c8100c7f00c7e00c7400c6e00c6b00c6a00c6900c6500c6400c6300c5a00c5600c5400c5100c4e else 0xe0f00e0000dff00dfe00dfd00dfc00dc600dc100d7900d7800d7600d7100d7000d6f00d6e00d6d00d6c00d6a00d6700d6600d6400d6300d6200d6100d6000d5e00d5d00d5c00d5b00d5a00d5700d5600d5500d5300d5200d5000d4f00d4e00d4d00d4c00d4900d4800d4700d4600d4500d4400d4300d4200d4100d4000d3f00d3e00d3d00d3c00d3b00d3a00d3900d3200d2f00d2d00d2c00d2a00d2900d28)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x10dd010d0010c2010b30109b0109a0108301032010300102e0102c0102a010290102801026010250102401022010210100e00fcc00fcb00fb200fb100fa000f9a00f9600f9500f7a00f7900f5b00f5a00f4f00f3a00f3900efc00efa00ef700ef600ef500ef300ef200ef100ef000ee800ee700ee600ee500edd00eb600eab00ea900ea700e8f00e7700e7600e7500e6400e4800e4700e2300e2200e1500e13 else 0x1311013100130f0130e0130d0130701302012fc012f7012eb012de012d001283012810127f0127d0127b012790127701275012730125f0121d01203011f1011eb011e7011e6011ad011aa011a9011a8011a6011a5011a4011a30119f0119e0119b0119a01199011980119401192011900118401177011690115b0115a0115901158011420113601108011060110401103011020110101100010ff010f4010e9) else (if page < 13 then 0x14b3014ae014ac014a7014a5014a30149f0149c0149b0149a01497014960149501494014930149201491014900148401483014820147c01477014760147501471014700146d0146901467014660146501464014600145f0145e0145d0141e01411013d6013d3013d2013d1013cd013cc013c8013c4013c2013c1013bd013b9013ad0137e0137901377013750136a013210131a0131701316013150131401312 else (if page < 14 then 0x1b1e01b1d01b1b01b1901b1801b1701b1601b1501b1401b1201b1101b1001b0f01b0e01b0901b0001af401ae301ae001add01adc01ad701ad501ad301ad201ad001acf01acd01ac601ac401ac301ac201ac101abf01abd01abb01aba01ab901ab701ab501ab301ab201ab101ab001aad01aaa01aa401aa001a9f01a9d01a970179701782014f3014eb014e1014db014d1014ca014c8014c7014ba014b9014b8 else 0x1b8f01b8d01b8c01b8b01b8a01b8901b8801b8701b8301b8201b8001b7e01b7d01b7c01b7801b7701b7601ece01ecd01ecc01ecb01b7401b7301b7201b7001b6c01b6b01b6a01b6901b6801b6701b6601b6501b6401b6301b6201b6001b5f01b5e01b5c01b5a01eca01e3d01e3c01ec801b5001b4d01b4601b4401b4001b3f01b3e01b3d01b3b01b3a01b3901b3701b3601b2801b2701b2601b2201b2001b1f))) else (if page < 18 then (if page < 16 then 0x1bf601bf501bf401bf301bf201be201bdf01bdd01e4c01e4a01e4601bdb01bd901bd801bd601bd301bd201bd101bd001bce01bcc01bc901bc801bc701bc201bc101bbf01bbe01bbb01bb901bb801bb601bb501ed301ed101ed001bb401ecf01bb301bb201bb001bad01bac01baa01ba701ba601ba501ba401ba301ba101b9e01e4101e4001e3f01e3e01b9a01b9801b9701b9601b9501b9301b9201b9101b90 else (if page < 17 then 0x1c5a0219b021980219701c5702196021950218701c4b0217e01c4301e8201eff0228a01c3f01c3c01c3b01efc01c3901c3801c3501c3301c320216802165021630216201c3001c2f01e7f01e7e01e7c02156021550215101e7a01ffd01c2901ff901c23022ca01ef1021450214101c1e022d101c1d01c1b01c1801c1101c0d021290212701c070212101eed0211c0211b01c0101bff01bfe01bfc01bf901bf7 else 0x22d901cbf02218022d801cbe01cbd022130220d0220c0220a01cb801cb70220201cb401cb3021fd01e91021f901caf022d7021f301cad021e9021e2022d6022d501ca001e8e021db01f0e01c9601e8c021d301c8a01f0c01c8901c82021ca01c7f02002021c5021c301c7c01f0b022cc01c7a01c79022d401f0a01c7701f0801f06021b5021b202001021ae01c6a022d301c68022d201c5e01c5d021a30219d)) else (if page < 19 then 0x226501d350226301ec10226101ec001ebf0225e0200d0229c01d310225b01d3001d2f01d2d0225401d2c0225201d2a01d2901f1b01f1a01f1901f180229b01ebc01ebb01d2601d2301d2001d1f020090224b01d1b01d1a0224901d1901d180224801d1701d1601d1301d1201d110224301d1001d0f0224101d0e01eba01d0d0223e02007020060223c0200501cd501cd401cd301cce01ccd01cc801cc702224 else (if page < 20 then 0x22e30210a022e2022e1022e0022df01e3a02109022de022dd022dc022db022da01e3901fa00210701e3501e3401e2e01e2d01e2701e2201e1c01e1601dff01df501df301def020ad020aa020a4020a2020a10209f01ded01de601de401de201de001ddf01ddc02026022800227d01d410227b01d400227a01d3f01d3e022cf01d3d01d3c0227601d3b02274022730227201d3a0227101d390226f0226b01d36 else 0x22ea022e9022e8022e7022e60210b022e5022e4)))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x196e32cc6558ca9194e32946508c9d193232546478c8d191230cc6098b8717022d7c5ad8a891d2a36946678cc91d3a3a1c7368d951abe32e46458c8717e62bc466f8c9f1936324c6348c67171a2db45b18aa914a6399c6fe8dbb1aee348c68d8cff19ea33a46728cc5195e32b46518c2118222fc45b28a9d else (if page < 2 then 0x1c6e387c7068df51b6636bc6cf8d931b0a340c67e8cf719d6337465a8cb117f62a4c5268ed91d06390c6da8d6519e233bc66b8c8517de2efc5d38ab119e6338c66d8c1b170a2dec58d8af515e639cc71d8de31bbe37546e78dc11b2e342467c8ced19ce338466a8cd319a2332c6638cc3198232fc65e8cbb else 0x3b9c7728ee11db63b5c7698ed11d963b0c75f8eb51d663ac47578ead1d563aa47528ea11d3e3a5c7408e7f1cf639947318e5f1cae39347238e451c6a38cc7098e011bf2379c6e38dbd1b56369c6cd8d991b2235e46b88d6d1ad234d46978d291a42347c68b8d0d19b2333476a8ec71cea39ac7308e3d))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else (if page < 2 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf)) else (if page < 5 then (if page < 4 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf) else (if page < 6 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf) else (if page < 10 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf)) else (if page < 13 then (if page < 12 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf) else (if page < 14 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else (if page < 17 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf)) else (if page < 20 then (if page < 19 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf) else (if page < 21 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf004c0bf02fc06d02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf02fc0bf02fc058015c01e02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc06002fc0bf02fc01402fc0bf02fc0bf02fc00002fc0bf02fc0bf01b80bf02fc0bf02fc02c02fc0bf02fc0bf))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x2fc0bf01680bf02fc0bf02fc0bf02fc01602fc0bf02fc00100540bf00b80bf00b40bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf01640bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf else 0x2fc0bf01bc0bf02fc0bf007c002018c0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf01880bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf01840bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc01702fc0bf00c005b02fc02f) else (if page < 25 then 0x2fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc01900600bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf00c80bf02fc0bf02fc0bf02fc0bf02fc00402fc0bf01700bf02fc0bf00c400302fc0bf02fc0bf02fc0bf02fc0bf else 0x3007502fc04d01d000b017c067019804c01cc00a012c009017804a007407201740870194049012004700a40860118028011400801100430108041010002200fc07100f8070001c00600f403c00ec03a00140390070038006c03702fc03600680bf00d40340084033008006402fc0bf)) else (if page < 28 then (if page < 27 then 0x2fc0bf02fc092003c0bf02fc09102fc09002fc08f02fc06802fc0bf008c0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc0bf02fc08e02fc0bf02340bf02fc08c02fc0bf003808b02280bf00340bf02240bf02fc0bf02fc08802fc04e02fc0bf01d80bf else 0x2fc01102fc09b02fc07c02fc0bf02fc0bf02fc0bf02680bf01500bf014c0bf02fc0bf02fc05202fc0bf01440bf02fc0bf02640bf02fc05002fc09800400bf02fc06901ec0bf01e80bf025c0bf025802a02fc0bf01e40bf0254094013c02401e009302fc0bf02fc0bf02fc07702fc0bf) else (if page < 29 then 0x2a00bf029c0bf02fc08301580bf02fc02502080bf00480a6029408102900bf02fc0bf028c0bf02fc0bf02fc0a202fc0bf02840a001a80bf02fc08001540bf01fc09f02780bf02fc0bf02fc0bf02fc0bf02fc0bf01f80bf02fc0bf02fc0bf02740bf02fc07d02fc0bf02fc0bf02fc09c else 0x2f80bd02fc0bc02fc0bf02ec06c02e808502e40b802fc0bf02dc0bf02100bf02d80bf02d40bf02fc0bf02fc0b402cc0b202c40b002bc0ae02fc0ad02fc0ac02ac02702fc0bf02a802b02fc0bf02fc0bf02fc0bf00980bf01ac0a9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x12e05701b807c03001780a801d2e05701b807c030017809801dbc05e02b007cb423b2d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a0240065681b405a00dad01e80b401b5a02d0128036b40da02d015d680b405600d9502a80d402e01600ac04400ad603b01780afb01780ac017ac05e02d015de02d015802fb01780b40579c06e027003e701b80bc04f1f088c7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e0160075f00f806c01f7c03e01b00bc742231c04e00f004001d00d00500191c04e017007802000e80500196c07601f00df601f00d802ed807c03a01bec03e01d00dfc03a01b005c40120030010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200e004440120050018008002200c0045f027807c01f0e047013805c010007802800d3c05e01f007cf017803c00f3c03e00f003de01f007801e7807c01e00bbc03e00f005cf017804401f3c03e011007de01f008803e7804401e007bc02200f003fc02200f003cf008803c0177804401e00bf804401e00ba204d0088036680b402200db403a011006da0110068016d00e80340176804401a00b,0xedd0e790e150de70dd10dbb0d570cf30c8f0c600c310c020bd30ba40b400b120ae50ab70a8a0a5d0a2f0a0109eb0987092308bf085b082d07ff07e90785072106f306c60698066b063f05db0577051304af044b041d03b9038b035d032f030202d402a70279024b021e01f001c301970169013c011000e200b40087005a002d0000) else (0x19c09e047003e3819c092047ce049023801f1c0ae049023e7027812408f920c502481171409a045002e2815409a045c5024811400b8a0650248117140aa049022ff01f80bc03ffc07e03700fff01f80dc05ff80dc05e01ffe03f01d80dff01d80dc03ff80ec06e02ffa03d01a80b7d01a80b403bf407a03b01afa03b01a80b6761379d84d67611f9d8476761119d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401a9b84be6e11d9b84466c07601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00f8070037013005a6c0b603b00f806e032013005adc0ee037013db81dc07e0379a84be6a11f9a84466807401e00e006a0320120052680b403a00f00700350120052d40ea03d01ada81d406a033b501a80cc02bd406a03300ada80d4066025ea0350198096d407a035019fa0350198056d4166035019cc816407201d00d00660220095980ec06e033b301b80d4067d80dc06a03397847e5e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e,0xd7d0d4f0d200cf20cc30c950c660c370c080bd90baa0b7b0b4d0b1f0af10ac40a960a690a3c0a0e09e109b309860970095a0944092e091808b4085007ec07880772075c074606e2067e061a05b60552052304f404de04c804b2044e03ea03bb038c035d032f030002d202a30276024701e301b4018501580142012c00c800640000)) else (if page < 3 then (0xfe071037819f881bc0d602fb603b00f807003681a80c804cb603b00e006d035019009802cfa06d02680b7881b409a02dfa0710368137e81b40d604db403a00e00690330190090028f20710348127c81a40ce049e20690338126c2149b084eec2135b084bec211fb08446c00e004001840bc05c02c0082c00e004001840bc0580280082c00e004001840b80580280083f817c09e01ffe05f02b807ff817c0ae04ffe05f02d807ff817c0b604ffe06102f807f0817c09e01ffe06102f813ff81840be057fe06102f816fe81840ba04dc205d02a8137081740b604de2061028804788144092011c205102480478814409a011c20510268047881840a204da204d02480478814409e011c205102780468813c092011e205102781268813c09a011e205102781370814409e04da784469c0ce03701780a004f025011a9c0ce03701780a004f023003b3c0be051027d2426f49088d2019006802c0140092046004690248114013a40b2049022d10248114013a40a2049022d9028812408b2408e045004d9024811c08b44092047022e3819c09e047,0xc900c620c340bd00b6c0b3e0b100ae20ab40a500a2209f409c609b0099a0984096e0958094208de087a081607e807ba078c075e0730070206d406a60678064a061c05ee05c0059205640536050804da04ac047e0450042203f403c60398036a033c032602c2025e022f02190203019f01710143011500e700b9008b005d002f0000) else (if page < 4 then (0x2fe12fbf84b6fe11fbf8476fe111bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe07b03b817efa179be8586fa13bbe84d6fa12fbe847efa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfe07b02d80efe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ef2171bc8586f2149bc84eef2137bc84d6f212fbc847ef2111bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee067fa07502a80d7c81d40aa035fa07903a80d6e214fb88526e213bb884dee212db88476e2111b803c010007103701b00a0030b803c010007103701a00a0030fe06f02780bff81bc0ce02ffe06f033813ff81bc0d602ffe07103780bff81c40de04fe206f03380bf881bc0ce04f,0xb9e0b880b720b5c0b460b300acc0a680a0409a00972095c09460930091a090408ee08d80874081007ac0748071a06ec06be06900662064c06360620060a05f405de05c805b2059c053804d404700442041403e603b8038a035c032e030002d202bc02a60290027a0264024e023801d401700142011400e600b8008a005c002e0000) else (0x16a0ad0548296f814009f04d025811c01ede050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01ebf04f826c11f780a004e826812808c00e6e028013a09a04a0230039b80bc050027413409400e6e02f014009d04d0230039b80bc04e826812808c00e6e02f014009d04a0230039ba0a104e82377413a09b046ee8274136095bd04e826c12bba0a104e826e8413a09b046ed02e813809b0490228035b40ba04f026c12408a00d5d827c13608bdb05d8274137b609d04d822eec13a09b045ed827c13a09bbb04f82741373e09d04d822f401400910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c04400437c19e09f047e8833c12208fce057024011e08a043003b3815c09e047822810c00ecf057827c11f9e0af047821ebc13e08f043e782bc11e08bcf04f823c1175e09f047822f3c13e091047d7827c12208fcf048823c10f5e091047821e7c12208f043de82b413a08dac04e024011a08a04200333415a09d046d6827411a085ad04e824411b5a09d046822f2815409a047023011600ac6053025811c088043801b10148094046022010a004bf85f6fe179bf85c6fe161bf853efe149bf84eefe137,0xe790e4a0df40d9e0d480cf20c9c0c6d0c170bc10b6b0b150abf0a690a3a0a0b09dc09ad097e094f08f908a308740845081607e707b80789075a070406ae0658060205d305a4054e04f804c9049a046b043c040d03de03af03800351032202f302c4026e023f021001e101b2015c010600b0009a0084006e00580042002c00160000)))) else (if page < 7 then (if page < 6 then (0xf505a829406b7a0b505280d6d41660a501ade82ec16a0b3f205d02d81680b3051024aec16a0b3019dd82dc16a0b3f006002c41580a804800c3c41620a9048f882c415a091f105882b4153e20b105782a6c415e0a9048f882c415e0adb105782b41537c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805de20ed05882b7b01780b005682a814808cbc05802b41540a404600b3b01780b005682a814802cec05e02b41540a404600b3b01780b0056829011802cad052823405b7a0ad05280b6f41620ad016d882b414a08dad055823405b7a0ad05580b6b41560a5016d682ac14a08db105682ac11bd40ba05702ac14408a0157582bc15608beb05d82bc157d60ad055822fac1760ad055f582bc15a0abbb05782b4157700b005482981480880147402c01520a60520220051d00b805802a414c0880147402e01600a90520220051d20b90548297a41720a9053f482a414e0a5a90538294113620af054829f9815c0a8053828810c026e605b02b814e0a2043009adc15e0a7043db82a414e087af054829c10f6e0af054829f9416a0a5042f282d415a0a5b5056829410bca0b505482979415a0a9052d682a414a085,0xecc0e9d0e6e0e3f0e100dba0d8b0d5c0d060cd70ca80c790c4a0c1b0bec0bbd0b670b110abb0a650a0f09b9098a093408de0888083207dc07ad077e074f072006f106c206930664063505df05b005810552052304f404c5046f041903c3036d033e030f02e002b10282022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x1d00d806803241880880247483441920c5d1064831c18ba20cf064831f3c18e087023eb833c18e047d7067831c10fae0c9063821f3c1920c7023e7832418e087d7067832418fa20cd06483172418a085022f2832418a045d5064831408bca0cd06483175419a0c9062e082f81780b805802800810006082f81780b80500102000c105e02e01600a00204041fe0c105fff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fdf82ec15e09fff05f82ec16f7e0bb05b827efc1760b7057ff830417e0b7c105f82dc13ffe0c105f82ef0417e0bb04fe082fc1760affd05e82b413b7a0b505682770417a0ad04ede82ec15a09dbd05d82d413bf40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d7d02f01760b20550268075f40be05d82c815409a01d7d82ec15609bfb05d82cc137760b3055826fec17e0bb059df82ec16609bbf05d82cc157ec0be05c02dc1640a604b7b02f81700b7053025806dee0b705380defc16e09701bdf82dc14e037f705b82cc06fee0b7059829edc1660a704bdf82dc166037bf05b82cc12f7e0b7059829fd01780b805a82c8148094,0xde50d8f0d600d310d020cd30ca40c750c460c170be80bb90b8a0b5b0b2c0afd0ace0a9f0a4909f2099b096b093c090d08de08af08800851082207f307c4079507660737070806d906aa067b064c061d05c70571051b04c5046f041903c3039403650336030702d802a9025301fd01ce019f01700141011200e300b4008500560000)) else (if page < 8 then (0x1e20ed0758337e81dc0ec075832815406af90748324153e20e906482a7e41e20e9054fc83c41d20c9f10748394153f20f10748397841bc0dc06c03401400608003841bc0dc06c02800c10007083701b00d00500183841be0dd06cff03801be0da06b03380bdfe0df067827ffc1be0d704fef835c19e09fff070837c13fc20df067827f841be0d704fff83841be0d7e106f836c13ffe0e106f836ff41ba0cd04efe83741aa09ddd06a833413bfa0e106e8277841ba0cd04ef083741aa09dfd06e836c13bba0db0668277841ba0db04efd03781b80db06502680b5ec0de06c035c18c09602b4041e20e1068f803801a20ce06603200a1e00e006883381900900287883841a2091e10688324123e20e10688327841a20cd048f883841a20cdf10688334193e20d10678247c41c20d1067e8833c192091f1068833c193a20cf0668247c41a20cf066f0834419e0cdee06f034019e0ca063023bb81bc0d0067832818c04ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013b4419e0c7027f6034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c02675833c19a0cbe806c032418c0c40440123a01b00d00648318110048,0xf1d0eee0e980e690e3a0e0b0ddc0dad0d7e0d280cd10c7a0c4b0bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a7085107fb07cb0775071f06f006c1069206630634060505d605a705780549051a04eb04bc0466041003ba0364030e02b80262023301dd0187013100db00ac00560000) else (if page < 9 then (0x2020ff0788386020ff07c8306020ff07c83c6020ff07e83c6000ff07d03d81dc0de03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07e8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0fb07a8376020fd07d8377f81f80fb07903a81b407afe07d83c81d40da05d01ebec1d60db05dff83ec1b60bbff07d83ac177fa0fb07582effc1fa0fb05dff83f41f60eb8003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1fc0f807b83c81cc0b603b7f03dc1e40e606b02d80edfe0f706b82dfe41ee0d705bff83e41ee0b78083f41f20f5fc07c03d41e40e406a01d3e01ea0f20720350168074fc07a83c81c80d405a01d3d41ca0d505afe83d41aa0b5fd07a839416bf20f506a82d7e41ea0e505afe83e41ea0b58003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708083c41d20d1f107683a41a30107883b41d30107883bc1a3e20ef0748346020f107783a7f81e00ef073033815c06eef075833c15fe20ef06782bffc1e20ef057ff83c41de0cff107783ac15fe20ef075833ffc1e20ef075f6839419a0adfd07883b415be20ed07282b7b41d60cd056f883b41d60ad,0xf7e0f4e0f1e0eee0ebe0e670e100db90d620d0c0cb50c5e0c080bb10b820b520afc0aa60a770a480a1909ea09bb098c093508df0888083107db07850756072706f806c80672061c05c6059705680539050a04db04ac045503ff03a803780349031902e902ba028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x19e0c5056813c08a02df905982b40f2033016e782cc15a04f01980b7241660ad02480cc05b8e0b3056811c06602dc505982b408a033016db82d413e03701a807ecc15a09f01980b403fc5062714089c10206d4169b501a6cc165b30196b4159ad0166a40519d04e674039fe07ffd03efd81efdc0efea075f1038f781bfb40dbd606be9034f081877c0bfba05dd902ceb815f440a39a04dcb025df80fef407b5e02fab015d3809e9404b46023a1010cd806e5c02f2a01593009c880463c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41e20e18083f41e20c18083f41e20e18083f41f20e18083f41f20f18083fc1c20c1,0x7a90760071706ce0685063c05f305aa0561054b0535051f050904f304dd04c704b1049b0485046f04590444042f041a040503f003db03c603b1039c03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150012000f000c00090006000300000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xc005a027008003400e6002b813804001700730015809c02000b0039800a804e010005001cc0051827008001cc004e010004601cc004f027008001e00e7f030012607e0207e030012607c0207c030012607802060024c0e6040f0060024c0e0040f006001c0080013e0060024c0c0040ce060024c09c040ce0600138080013cc060024c098040c8060024c090040c80600120080013c005d024c08003ac0057024c08002ec0057010005c013c0056024c08002cc00560100058013f0054024c0e0028cc054024c098028c0054024c080028c00540100050013c00498100047800a3020004f0013c093020007b0013c04000f004ea013c093014007b0013809302000730013804000e004ff818009003f0100021f00c004801e0080010f006002400e00400087003001200600200043381800900270100021900c00480120080010fe05d02400fc03a0087e02e812007c01d0043e017409003c00e8021800ba0480100074010fe05b02400fc0360087e02d812007c01b0043e016c09003c00d8021800b6048010006c010c0056024008002c0087002a012006001400433015009002600a0021800a80480100050010c00518240080010c004f024008001e0085d027812003a00f0042d813c09001b00780218009c0480100038010c00498240080010c00480100026010cf06282d409e04501ae3831416a04702280d6ec16e0b501d80dc06b9e0c5059813c08a033,0x106c10230fda0f910f480f0c0ed00e870e4b0e0f0dd30da40d680d2c0cf00cb40c780c3c0c000bc40b880b4c0b100ad40a980a5c0a2009e409a80979094a090e08d20896085a081e07d5078c074306fa06b10668061f05d6058d054404fb04b20469042003d7038e034502fc02c00277022e01e5019c0160012400db009200490000) else (0xf006002a00e004001470030015006002000a3381800a80270100051980c00540130080028c806002a00900400147802e815007001d00a3001740a802000e8051e00b605401c006c028c005b02a00800360146002d015004001a00a30015c0a802000b8051800ac0540100058028fe060028c0fc040fc060028c0f8040f8060028c0f0040c005181cc081e00c005181c0081c00c005181800819c0c00518138081980c00518130081900c00518120081800ba0518100075800ae051810005d800ac0518100059e00a805181c0051980a80518130051800a80518100051800a802000a0047f00c004f01e008001ef006002780e004000f70030013c060020007b3818009e027010003d900c004f012008001efe05d02780fc03a00f7e02e813c07c01d007be017409e03c00e803dc00ba04f018007401ece05d027809c03a00f6002e813c04001d007bf816c09e03f00d803df80b604f01f006c01ef805b02780f003600f7002d813c06001b007b3016c09e02600d803d800b604f010006c01ec005a027808003400f6002b813c040017007b0015809e02000b003d900a804f012005001ec0054027808002800f5d02a013c03a014007ad815009e01b00a003d800a304f010003d500a304f00a003dfc0c004e01f808001cf806002700f004000e6002700e604000e78030013807002000738018009c03001000399c0c004e013808001ccc060027009804000e64030013804802000730017409c02000e8039800b604e010006c01c,0x113c10f310aa106110180fcf0f860f3d0ef40eab0e620e190dd00d940d580d1c0ced0cb10c750c390bfd0bc10b850b490b0d0ad10a950a590a1d09d4098b094208f908b00867081e07d5078c074306fa06b10668061f05d6058d054404fb04b20469042003d7038e0345030902cd0284023b01ff01b6016d012400db009200490000)) else (if page < 13 then (0x7e033817407c02700eb8019c0ba0300138075f80cc05d01f009803ae006602e80c004c01d7f032017407e02400ebe01900ba03c0120075c00c805d018009003afe06002e80fc04001d7e030017407c02000ebe01800ba03c0100075e00c005d01c008003ae006002e80c004001d67030017404e02000eb301800ba0260100075900c005d012008003afe07e02d80fc07c01b7f03e016c07e03c00dbf01f00b603e01e006dfc0e005b01f80c0036fc07002d80f806001b7c038016c07803000dbe019c0b603c013806dfc0cc05b01f8098036fc06602d80f804c01b7c033016c07802600db801980b6030013006d9c0cc05b0138098036f806402d80f004801b70032016c06002400db301900b6026012006dfc0c005b01f8080036fc06002d80f804001b7c030016c07802000db801800b6030010006d9c0c005b0138080036cc06002d809804001b64030016c04802000db381800b40270100069800ba05a0100074034f806002b80f004001778030015c07002000bb801800ae030010005d9c0c0057013808002efc05d02b80f803a0177c02e815c07801d00bb801740ae03000e805d800ba057010007402efc05b02b80f80360177c02d815c07801b00bb8016c0ae03000d805d800b6057010006c02ec005a02b80800340177f030015807e02000b3c01800ac03801000599c0c0056013808002cc806002b00900400166002e815804001d00b3801980a80300130051e00c805401c0090028cc06402a00980480147f030015007e02000a3f01800a803e0100051f00c005401e0080028c005401cc080028,0x123311ea11a11158110f10c6107d10340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000) else (if page < 14 then (0x17c0b601bf605f02ddd02d806ee816c0977c0ba05bf2059024f9030816708164093e40b2055c205902af902c815ec815c093840b2057ee05700bdf02b811ee815408b6c0abe4072035f203901bf203701ae6023c2021008e10108076100e80470808403f0807c0230807c03b640135004d900bf2017b8026100bd701b805f700b801f700f805fe017003d501a8057500a8017500e80573009ec0277009d40275806c017b007802e48044013100480164802400f1004801ee00f003f40396f16381ff03e018007e03c0103f81e00c003f01c0081e00e006001c00c0040f006703000e004e0207f032018007e0240103381900c00270120081fc0fc05d01f80f803afe07c02e80fc07801d7f038017407e03000ebf01c00ba03e0180075f00e005d01e00c003a,0x929090808e708c608a50884086308420821080007df07be079d077c075b073a0719070506e406c306a30690066f064e062e060d05ed05cd05b905a705930580056e055b053a051a04fa04db04ba049a047a0467045504430431041103f203d103b2039103720353033b032302da0291024801ff01b6016d012400db009200490000) else (0x364113b20a1b9050d082276412b7209595044d082568412f2e095d704b821f5c13e097b704f825e7c12e087d504e8256d413a0959d04a8216cc1273609397049ca824f2c13608bab04d822f2c11e08b9b047822e3c11a08bc9054822724122089a9048822724112085a9044821644112085c9044821ea411208791044821f1c14e087a704b821f1c11e087a7047821f1c1120878f044821e8c1274608ba3043c9821e2c10fcc067bc0d602bf606f035ef03681af3811c04fdc0ce027ee067023ef033811fb81bc0cfa40ce027ee069033ef034819f3808f9819f5819f38196d812c037ec0b604b,0x7360721070c06f706e206cd06b806a3068e067906640642062005fe05dc05ba059805760561054c05370522050004de04bc049a047804560434041203f003ce03ac038a036803460324030202e002be029c027a02650250023b0226021101fd01dc01bb019a017901580137011600f500d400b30092007e006a0056004200210000)))) else (if page < 18 then (if page < 16 then (0x7783ac197f60ef075f683ac157da0eb065fd83b41d7da0e5062f4839418bda0e9072f903a81cc0e405175828f94147d60e5fb06d826f6c19609bdf06d826f741b609bfb06e836f741b60cbdf06e836fe41c20d9f906c8357e41b20d7d906b8327841b20d7f706f835f7c1ae0c7d906b831f7c1b20d7f506a8317d41ba0d5dd06a8317641aa0c5dd06c8357c81b40d606a024b6c127ae093db06bea824f6c1abae0d5e606b03381900c70237303581900c7043011b981ac0ce063821808dc80d4066032018a044e406a032018a0840227203501980c50420113e41720a9f906082e7041720a9b905a82a6e416e0a9b3051d5828e9c1474a0a3e105082478414209dc105082768413a091e1050827e8413e091a104f8277601700a004b0250111b20b9,0x90f08ed08cb08a9088708650843082107ff07c307ae0799078407620740071e06fc06da06b80696067406520630060e05ec05ca05a8058605640542052004fe04dc04ba047e04690454043f042a0415040003b7036e032502dc0293024a0228020601e401c201a0018b01760161014c012a010800e600c400a20080005e00150000) else (if page < 17 then (0x5082700c004000e0043b819e0be05802bc14c08b0175e01f008003f81e40d005801c00de20090026812406002d0100047d81bc0d7063028620090027812406002000f8046c0080030816009e049010007eb812003e01800bc054026010004401c00c0045f810007f03b01b80bc03bfc07d83c81d40da05d75833015e0ab04e0234109e40f1077839015e0a2af051024812208f0427103801b20ce02b405bd00ad0548298142028b802000e206e034014005b600a00488238118088a204f824812208f0424d816c07601f00dc04c021b002000e206102e01240410007e83e41d00d805a81e38a04d024eec357f5833c17c0b005782b411c02ef106482d415a0a904400a30415a09d0488238110010f106482a41400910470220021780bb05b82c815e0ad04d00ebfc1fa0bc05d82dc16409a01d7903c41d40e9054828bc81e20ef072033c145b00b805b82881400940450220109fa0f907b03a01b00b805b82d406e035ff07e83d01d80dc05e01f3c41d60be05d82c015e08e0175c02c01520a304400a3660ae04800e805c010d9838012006001d0043660cc0480130074010d982ec16fb3060024008003a0087903841be0d4067824ac015a09d0488238110010cf06482dc14c08e044021c00d6a0b005682a414c0880146703001680b30270100074033c005a02cc12004001d00cc021cc0e405f02f01760b204d00eb660bb05ada00e006903301900900288003fc1f40f606f02fb901980c803b01780ac0440120030013f81e00be05802bc14602ee283341936007002000c205e02e01428812408a0430212c00e004001840bc05802780462009002c81400600110077103801b40d906a0339c506a8337a01600a90530290051fc0f007783a81cc0cefb07582afbc1d60ab,0x142f13e61383131212ae1272120e11aa111310bc1073101d0fd40f8b0f410ef80ea10e580e0f0db80d610d0a0ce70ccf0c6c0c160bc00b5d0afa0a970a4e0a050995091808c2085f081607cc07820738071506cb0682062c05c90573051004ad044a042703d00386030a02b40291023a01fe019a014300f900d6008d004400220000) else (0x7103801b20ce03fc1ec0b805902c015e0a905200a3701780a004e825011601cf106482c015a0a004e8247c419a0bc058028813a09100e00438a065026f8833416009d0488223c41d80e806783241600af0387083341780b50568274039e20ee07403341920b005681c3e010007d03c81d00d80680308134078038c105e02dc15e0ad0500102f808003f81f40e806c01d80d6f80fc04001fc0fa07403600ec06bd80b505802bc15a09d04580b3f01c00dd06d0350199e20e805c02dc15e0a904400a3c41d00e406c03501920c60440210090044b0038010007f03081600a001fbe02000fa074036016c079c40e006c83380b805802bc1520a404400a3c419a0ad0500244110010ec05a82c015a0aa04600b3881c00d906a03380f903cca80d403a01700ac04400ab0038010007903081780b80118f03f01740ae04f02400f805e01f00e804001ad0058028012208c0447903681a80b704bd201900680308160092044008fa02f01700b5052024ef00f804001e40ec07403080e3881c00d906701720b5a2035419a0640260114009bc0be04f826811c01ecf051027c12408f04271419a085dc06082b413a09a04600722006102480c004001100600236603b01ac40120050018008003e01d008802e2009002800c004001f008801f6819c0cc065822b8a0e5066f903841b40d904971433809f00fe602b013809b0468213341600a00488238111c00d606a03380ee06f03401940c505f028013e0960470117c81be0d4067827c125aa0c905c02d41400960446803141600a204f8248122088ff079037c1a809f0495801c008003e81840bc04f026f883b81d80d006482a4122070e004802000c2058028013c04001f00880300114806401e40d004f0248118022008da86ce580ac03881340780300168090023b301b80d71418009c042812408a04000e67831815e0a6050821f1814c0a1047021fe013c08003f81e40d005802780f806e02000f803a780bc05001f00c004001f00b004401c008,0x16c7162215cc1576150614e3149a143713e1137e12f4129e123a11c91166111d10ba10300fcc0f750eea0e940e3e0de70d900d2c0c940c4b0c0f0bab0b620afe0ab40a5d0a1409cb09a8095208ee08cb085a07f607ba0797075b072b06e2069905da0591053b04d8048f042b03c8033102c002aa0239021601b3016a012e008a0000))) else (if page < 19 then (0xc185e305700bb07179415802cc185e305600b2f316ec1500a2014008af216e41500a2014008af316f4144022bc85bb051008af116e4144022e5c70307303900cc064e5c705073019b961c5c1cc066e5c7050720193961c0c1c8064e2c6ed0720192de164c13c01eb7459104f007ade164c13801cb7459104e0073ab1d041e0070eac72d07501aaca024811408604200480140060025942aa82481200120085920490240024010b24555049004ac80248025da8e820f203975707901cb441974190048e207003681ac0d40673b583f80fddac1f807ceac72fe086dde046dbdb06b1d6468bd60689d5c687d14661d1065fd0c65dcb8635c6c60fc6860dc6460bc1c5e7c185e5c145e3bc85bdb78595b74593b70591e287003681ac0d4067009c046e287003681ac0d4067019c046e287003681ac0d4067018c04ee287003681ac0d4067019c0c6ed60f803c554043021000c004aa808a0420028009c40da86a006dc40da86a016d7807c02000fa079034016006b0007f83e81f20ee05d82dfa01700b705802a410e028,0xc440c120be00bae0b620b160ae40ab20a800a340a0209d0099e096c093a090808d608a408720840080e079b074f071006de06b906870662063005e605c1059c0584056c0554053c0524050c04f404dc04c404ac0494047c0464044c0434041c040403ec03d403bc03a4034002dc0278021401ef01b001710141011100ad00560000) else (if page < 20 then (0x1fc0fc07902f81780bb059028013a09a04a00e80390007903841bc0d00500274124060f804f02000fe07903b01d00c203e01c008003e0160077101e40f1073030415a0a804e82000c804001a80c005001cf805e02e814009d04a02000fe07d03c81d00d003e01e00ec0700370190073881a80ce03041780bb05a82c015a0a002000d7e41e20c105e02c0140040e004001f40e806c03081780b805801e0083f81f00e005702b414c09e04001fc0fa07903a01b40d206403080f807803801b00cc06002f01680a003f7907002f01680a004e823010007403081780b003c01c00d404802000e7f03e01c008003f81f40f207603a01b40c203e01c007ff01f00f507903b01780ba05802b815a0a4050027813a09403a00b0039c40e006d035019c05a82b406b980ac04e024011bb50d402b405b2c07203501980c805601b008803c017009001b901a80cc06402d01580a80220097203501980c8022009002800c004b681c80d4066032008ad207203501980c8022a281c80d4066032008a5607203501980c8022e405a02b015004401200500180096d03901680ac0540095b404401200500180093301100480140060024ac04401200500180090f01100480140060025241cc07603701a00ce0460134441cc07603701a00ce0460135c41cc07603701a00ce0460134dc1cc07603701a00ce0460135e41cc07603701a00ce0460135fc1cc07603701a00ce0460135840b0038010005802800888816007002000b00500111d02c00e004001600a0022e205801c008002c0140044dc0b00380100058028008bc816007002000b00500117f02c00e004001600a00226e086023009802c00e004001f821b641c00da030016b821b6c1c0060e046ed0700183821b6c1b405ae046d906d016b6e1ac41ac0d402b01536d1abc1ac0d402b01536d1ac41ac056db86b306a01536d1ac41a8054db06af06a0153591a2419c04ed60687067013b3018d41800ba02000eb2f18cc1800ba02000eb3018dc180040cbc63506001032e18cc180040cbc63505d00eb2e18cc17403ac6860b05b00db07179415c02e,0x17f1174d16dc162b156c147a13e2138c130211b510cf101e0f390ed50e990e690dd20d630cf40caa0c600c160bcc0b5d0b130ac90a7f0a3509eb0987092308bf085b07f70793073c06e5068e063705e00589053204ce04820450041e03ec03ba036e032202f002be028c025a022801f601aa015e012c00fa00c80096006400320000) else (0x7c03c81e20ec06002ec16e0b505702b41500a004e826c12008003e01e40c804001c00dc06002800e5f82f016007c03b01c00c005e02a010007f03e01e408003e01c00dc05002000ffc03c81e20c005c02dc16a0b105682a014009d04001f40f206402000e806e03501800a0039f00f207883001780b8054028013c09d04b025012008003f81e40ec07402f813408003e01d00e006002800e005801d7809704401f00c005e02dc16a0ae05682a013c09d04802000fc07903a01c00d206402000e006e03001400722009002c8134060020008803af012e07c02dc15c09e04001f80f207403901c00d206403080e006e03001780a004402000f803be01e40c005f02dc16a0ad054028013a09004001fc0fa07902000e806e03501800bc05001c,0x8f307b306b3058d041902be025a01260000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1288 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedAll : ∀ j : Fin 1288, refAt j.val<8939 ∧ rawSeed j.val=rootMask (refAt j.val) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1288) : refAt i<8939 ∧ rawSeed i=rootMask (refAt i) := by
  exact seedAll ⟨i,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (h : ∀ j<8939, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1288) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8939, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1288
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b9019c8145c0d9a0a41000c8281400a600548539c11fc0946041301a98239404ae03d503f3811ca14e3059d035c80ce4099a02e50176817ac0a2e001903668014c148200550502429be0b3a00df0251815240b920601019c81d840a060a4d006b8068c011606dd02e58294c0bfa06f305368297c0952028903f78131c14c20267024b80874043205f905318050214db059d036781bcc067204cd017280bb414810a6b82a4817240c02033903b08140c149a060702a5813cc0ece0249012680d5414d204c3023f80f7c115209fd013a80fb40f0603a901db812640792072f03de808ec088a04130238429a603460339036e8172c14a605fd037982994015e00dd0461817ac039202e5053380b2c11aa0289015681fba14cf05fd010e808640bf2051700a0804cc0daa01568532c17f40de604a3006b8068c0116050303b080ce40dba05cb0529818040b920549052e8297c0952028903f78131c14c20267024b808740bf2014105318086214c705fd028b81b540266015700b180574014e002f0363429860de604a3006b8068c09aa008b036e812fc04c608d502568032403ce01c500688076c1186090500538074c0e1e01af035a8277a14bf05fd016780b2c095a021d010c803240bf2051700b280504026606d500ab429760bfa06f302a4817240c02033903b08140c149a060701aa809240346008b036e80bb40a2e06d5052d8099c043a02c302fc829440282013302688055c118601c8852dc295405da05170172817ac0bfa06f302a4817240c02033903b08140c149a060701aa809240ece04f302518068c011606dd02e58294c0a96094f048c825dc1246092904c5824c4126e094b04a081334097e0a57025480a24050e07ef04088131c09220a5904618241409a2070f00d780c5c12de0733049e809d4133a03e2852cc1b5401ae04d500f580704038a01c900eb8029c01920157035980184026609cf00bc4295e0c0e03550126809240ec2033902a580c0414a207c5022281ef214ab054902e481804067207610281829340c0e035501248022c05f6030d05284294e080a040103f7429460bfa06f302518181c01ae01a3036e818040b92054b02a48172c05ca02ed016a817ac0a2e06d505278099c092e021d010d817e41022014100998124402ae01c900ae80594118609050017803240e1e06a1040c4293e094604bf013180b34095a02b700648102c1006016502378056c09810a4d806b8068c09aa008b036e8135c01c201cf00d5827dc149600c500638128c04da04bf00ed8083c03d601f500f9806e40e1a0721037f81bbc0dd609de8525c073c09ae00d700d1813540dba020300f38071403ea01f304748076c0372070d038e81bdc0dde06eb04ef429260dba09f902758137409b205f3019a828f410ca080b02748241c12120761051d8230405e6076f03be812940f1e078503c5817f40a2e0a4503028101c148e0607023c81154108e046b012e4291e0c0a05fd02f980bcc0b960a3f051a8133c09460301014481fbc055e04570193429160b3a06b903798145c0be602f303b080cd40dba054b02e58068c147e060701a58290c1092032b0197820840bd6045b025680a2401c600190180810dc0f7a04bb022280c5c09560297039c80214077e0089026080132148705f3030380d2c05e6033502668128c049e0a41017282892148301a302ce81ae40a2e06dd02f58038c00320053002a80224037a0a070482428fe0b3a06b902f9806ac01ce09fb050a80064094605eb0424428f61116083102f7428ee13f205f3019a813ac09ba04d904f38207c13c6090704848230405e60a11051881814080e0a33051c8181c08f204550423811b408d602ff013180b2a1473059d0302817cc05e60761019a828dc04da02710424812fc07a603cd024b808640bd605f902fe8145c00320133037981b3c0296015b001980572146f0605020380cd40dba04a3051a80f34090e046b023380c8c05fe02ce851ac167401ce06b902fe81b3c0296005100fd8057c037a0a0c8519c0bcc0ec2033501a48092c04da0271019580cbc08ca02bb0180428c6142205f3017981d84066a054b02e58135414260a1f030380d2c14560a2f0127828b4144a00e302f5428be04da027101e180f24043602170454823240f7a08110420812ec088a03d901df81cc2145b05f3019a823c40bf2060701a5813cc0d7201a3017981b74099a04a301278285c144a049b0366817ac14460019002a80224037a0a05050382412145705f305088287c0c0e034b026a8284c05e6033502fe828a4049e0a2705128038c0bd50a2983b080cd404da0271019580cbc043a07df015d8238c060207c48513c1b3c0de605f3030380d2c09e606b900d180bcc066a06dd030081724099a04a301278288c00aa008900de82414144a05eb05038280c09360219024c800a4048a05fb01d5428960be6054b02e5812bc082602ab016f82884065a0733022c820440fde028b020280b3a14470053002881264005a05fb02088288400320517010c80eac04890a2182f580aac05b50a1f826a8284c09e606b900d181d840be60335036e8152c0b9601ab0073828640622034702f58286c11e205f9050e809b404e203c3024b8086c043202170454821040a2e0493036680064006e0a09002a80132143b05f3019a8286c0a9604a301298093c11520a1703c18126c0d9a001902498014c14120881002a8002c006d0a1b82fe81bcc0d9e08c300a5828540392015b0251812fc04d90a198073806ac09ae04f3035c8068c09aa05f3017981d84066a06dd02a58172c13fe04a301298093c142a05fd050b8126c140205eb015580cb409a6046103fb820ec0ffa08d5016f8086c0e660810850bc152c0b96051701db808640482024503a081cbc10210a1583678230c029601bd00284284e0be602f303b080cd40a96059d01a48092c0ece02790197827fc04da0271044c80aec0f8a03008508c17cc05e60761019a81b7405ca02ed016a8282c0c0a0a0f0136809c4058602b9018080c9c08c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc501018032c03e6003302608126404e90a7f809981b54037601c90017800cc02ae015903508003c0dee013f00a28274a14fb06f303b080ce40dba0267025f80f4402ae01c900b28230c034a00a304cc80314019201d5025682694059a09690144429ee0ec2033901e98087404cd0a79828181d84067206dd0300817240a96054902e58133409aa01a3006b829340c0e0a770136809c4145e04bf024b80874043205fd02fc8145c0de606d500998299c03d201c900ae8076c118609050017807440e1e04c503518276402dd0a7782a4817240c02033903b08140c149a060702e58294c0a9604cd0251829ac0b3a00df0537823c40bf20a710539829d4093603b7010c8285c048a074e853ac17ac0b3a) (ReplayFast.packedGroup 2 0x2a060dba03390251828d4049a024903b3813cc035600e1026b817f40de60605053d817e40116050303b0817240b96054b02a48253c123209770491824a413160931049b8180405ca02ed02f58145c0daa0133053e8125c0436026301618204409220a7f04618133c0146046901808134c060e))))
def a0 : List (Nat × Nat) := [(1289,0x3f01e40c005c02dc16a0ad054028013a04001d00a003c01c), (1290,0xf804f02000fe07903b01d00c203e01c007c034016), (1298,0x1fe0f207883981800be05e02d41640b005782b415008a02000e8058028), (1300,0xfc07002f81760b805a82c815a0a004e826807401c), (1303,0x1fe0f207082f01700b7056828814009d04d025012401c), (1305,0x3f41760b805b82d415a0a004f827407401c), (1306,0x7c03b01c00c005e02a013c08003f81f00f204001c00dc05001a), (1310,0x6cc1800bb054010006a028), (1312,0x1f00c005e02dc16a0ae05682a013c09d04802000fc07d03c81c00c805802000dc06a030014008003801a), (1316,0x1c407c03c81e20e605682a013a08003c819008003a01a80c005001c), (1318,0x1f00bc05d028013a09404001fc0fa079039019007603701a8088038012), (1321,0x1e40f1076839815a0a2), (1327,0xec07003001780ba05802b41500a404e82000fa05802000f807803b01900b005001a), (1331,0xb003801800ad054027411a08003e8160080028), (1334,0x3e01e20c005b82d41620ad054027813a08003f01f40f2064030810006e03501800a003801a), (1340,0x7c03c81e20e606002e016e0b505682a014009d04001f40f206402000ec06e03501800b005001c), (1341,0x3f419a0b5056828013a01c), (1342,0x3971ac41fa0f807603801b40ba05a82b414009d04602000fe07903b01900c205001f00ec06a032016008003801a), (1343,0xbc838012008003f81c80c205802680c005e0220090044018006), (1344,0x39703e01e20ec07003001700b705a82c415a0a8050027413608003f81f00f206402000ec06e03501800b005001c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2190176809c40596024901438204410ba073b041542bae039e00d70070817f40ece04f300458140c0ec2033902e58294c0c02094b04a08152c099a0517036a82b840bd60ae7024b80874043605f900998050415d204c100a3817ec1176027b0251803140196016500178299c0d910ae9836a8135c1026020900ae8059403e200330063801ea15cf05fd036a8073c01ae04d500708022c0db2060102e48152404ce0271025f81f84094600c501018079c01a6016500ec8076c034e0ae300a18051413a20ae50099805c402ae09df00d88015c017606c48572c17240b96054b02a48253c123209770491824a413160931049b817e402f203cf03838266412da09a48571c135c102601f300f8804cc0362018900bc8276a15c305fd03b380ce40b960a5302a580d4405ca08e5055480874043605f90408804cc02820233013a809f4098204a304098031402c90adf819c8172c14a605f3017982b440f0a059d035c82b74096600e700718181c0bd602e504728289215bb060302f981e140b3a078f02fe82b04094a077d03b780ce40ec202f305628172c157a0517052982ad40bd600190026801540112015f055c82b6c0c0e034b023d81104062e0451025580bfc010a02cd025642b6e0f0a059d03c7817f4094a077d03bc8145c0a960ad702fc82b6404d204bf01e780f14102607bd025c804dc025605f702fd80fd406d60380856cc145c094a078f02fe81e140b3a0ad703be81de404ba0253056a42b5e02660a05046e42b560bfa051702a5817e415a606f10406817dc0972012b01fa80e1c0bf6038101af80dac0f790ad382fc817f40b9608dd0407812e4026e05fb01c380e2c0bee036101c281fba15a3033903b08180c0be602f30562813540b960abf02ce81ae4158e048b03ec82b3c0c0e00e7056642b3e0fb2048b02208113407e207ef02058116412050acd819c823c40bf204c302e5817cc157a051702ce81b340ec2054b026b82b240bd6001905658086c042e0811042081cfc092605f70097822040982015504fe817ec07510acb83668099c04e207e101e48128c1192005303c1801540926003700188002a159302f303b080ce414a604af017282124068e02ab047282aa404a6032d010d8134c08c208110420820ec0e5d0ac782ce80ce40ec205f3017982b140bfa0ac3056042b160b960a530302810b409060301023680a2408ae07ee8561c16740d7205cb02f982af405e60339026a82aec096600e70071828a40c0e05eb012780b9414490ac182608052c0292060702fd80d2c08f604410208811c2157f05f30279828cc14250abd819c8294c043202ed046a80b2c055e028903f742aee09aa0a1302fe81b3c0be60761019c8145c156a05eb000c8013400aa015f055c8099c04e207e1055b8093a15730517024b8299c006e06c8855bc145c0bfa054b02e5812fc02b604bd0378828140bee05f901e7823240f060745039f82042156b05fd0367817cc05e6033902e58294c05ca084905548128c043a005102fc8057c02660141040942ace13f20ab102758137409b20aaf046942ac611660a3d02f942abe0dba09f902e58294c0a9604eb026e81364149208b304328202c09d20907048480ce411820a9103bc812940f1e078503c5817f40b3a0517037981ae401be0aa5030282aac0c0e04790544812fc04ca03c701e980f440bf207bd00998111402ae015f00ae82ab4003205eb017282aa2155b051702ce81294009a00310260805240d46087702fd817dc06d50aab82ce81ae40bfa06f3028b80ce40b960a5302a58052c154e004d024c8004c0036001902fd817ac05ca08e505548125c043a021b02fc8204402660293046e820a402ba05f7001781a8a155308d5016580ab4051207ee8553c07ec02be01bd050642a960f0a059d006f81e3c0bfa06f303c58145c094a06dd0300817240a96054902e581354034600d7054a82a64007e0aa3024b80874043602170533817e4102201e900e4805740266014102488075c120a08c30017805c40e1e06a104ee42a8e0ec2033902e58294c099a0269025f82a8405ca08d5016580ab4051207ee8550c17f40b3a0a97006b8068c09aa00df035c81bcc0a2e008b028181b740c0205c902f58006415360a9d04ed82a7c03ae017900998055c0392016104828280a153f01a3019c81b7403be01e300f58281c12090a9d826a8018c03a201db00638079a153701ad002b8230c017601c2854cc17f40b3a0a9703038035c01be06f300458140c067205cb05298152c099a0a410536812bc0826035304728297c0512028703f782044055a0293016f42a5e034604d5006f81b7409ae01ab04f58230c11ce01ea854ac068c0f1e05fd037981e140b3a078b025280ce40dba05cb0529813340946025b05498290414da08d5016580ab4051207ee8549c1ae403560a148548c1d840672054b053c8181414f605f90547809b404e204bf01e380f44079a0497010c823240f7a05fd028b81bcc0daa013300ab80574005e0493035181e0c0bee07d28547c29e40c0a050303b080ce40b960a5302a58128c151a0a87026180f34090e08fd0233811ac086a07e703de8095c115203db01f642a3609460605019c8172c14a6054b0303811e4151203d1013182a2c078e025703a980b34051202ff03f7811b408a50a8b823c80ce414a60249012680d54113207bd02228206c08e20453020981fbc051202cd025680ada1513083d0235810cc08a607ee8543c128c067206dd03008252c1282054b02e5828d404920a81054280864059602870408821740e76085e8542c1b74067204a3051a80934049204f300d58038409ae05fd03798181414f605f900458140c0b9205cb02a581524129e091904bb8248c1252098b0498824dc0c02094b04a08145c0daa0133053e8125c04360263040881244150608c3043d8133c034a00a302348134c018a045f01018131c03e601f500a1805140e1a09de8541c17f40a2e0133036a81d9c0c0205c902a4806ec03920a7f0019805640bd60499026080d4404e9) (ReplayFast.packedGroup 3 0x293026581264095a02dc857fc1d84067205cb05298180412960941026682b9c15e205ea857ec2b7c0b960a53019c82bbc01ae04d500458140c0c06076102a5813cc0ece0aed057b8038415d601cf024581f640f060af9010d8085c1022072f057d809b404f603c901e180f6c0f790afb83ec8130c09ae04a301268098c018a03ed01018130407b601f303de8134415e90af983ec8135404ce0271025f81f84079204a303de80314088601e702288076c099d0af783b38180c0a960607023d8110406aa0af5044c811d404f20af303f342bd6086207d7022842bce08ea047104368102a15e30a53017282aa215df060302a581814085a0483023380f1c07a207bd03ea8110c08a10aed83b080ce40936))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x493039f817dc025e002f00ef8032c018a04a30136812fc079203c300ed81ef4099e0443022842c0e0ec20339010c80bb404ce0271046a81f8409460753012b42c060b3a05fd00a581b3c039e04d7006f81ae401ae008b02818152c0b960517057f8125c043a021b010b817e41022013300a08204c15d2020900af805940bd601f100268031c05ca) (ReplayFast.packedGroup 1 0x582c2bf40b3a054b02e58294c15be050305818145c0d9a00df019c82bbc01ae04d500458180c0ec201cf05808122c0fb208f1057c817e4092e021b010b820441082))))
def a1 : List (Nat × Nat) := [(1348,0x4001fe0fd07903b01cc0dc05e02d414407c), (1353,0x7c027810007f03c81d00c203e01c00dc03e01a), (1358,0x2e810007d03a01ac0b803e01e00ec06402f), (1364,0x3c81d80e605e02d41600af056828811802c), (1368,0x3660c0054010006a028), (1369,0x7101e40f107302b415009d04001e40c804001a80c005001c), (1387,0x160088038012008003f818409a030010007c02200e), (1391,0x7903c41cc0c005c02dc16a0ad054027410007802000e806e03501800b005001c), (1399,0x1e40f107603001780b805b82d415009d03e01e0080028), (1400,0x1e40f107302f016a0af056828811802c), (1401,0x4001fe0fc07b03c81e20de06d02f817407e), (1402,0x4001f20f606a82e016a078), (1406,0x1e40f107303001700b705a82b41500a004f8274100078032010006e03501800b005001c), (1409,0x7883b01740b5056828013c09d049024405801c), (1410,0x1e40f107303001700b705a82b41500a004e82000fe078032010006e03501800b005001c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x927059a820c411d60343018280c0c130a092f049a8214c16aa0b5b05ae81a1c0d12094502de81a140a5a06dd00d18036c129a06cf05a481a6404e20267059b812fc05a6028304b2825ac16be067703a580fe405490b5f8379805ac026e01b500ab8072216bb02eb03cf81e3409ca079903ae82d5416b608b3027181b5c0d5e094f048c825c41242092704c2824bc126a0853052981c8c091a0b53048782d64129a069885adc126c0e8e024101528109216b305b903408052c0d9e062703c680cdc0f3e02eb02948006416ae08b70138812fc0ee602a501fc819d40de206a3009b8056c0062015c85abc128c166e004f0169807ec0112028304b2825ac031a01ef003e81c6216ab02c9010d8085c05520811039e42d4e116604e3036b813940f32075d03578253c1232097104908249c130a092f049a8214c14a607230246812240f1a033703cf80bac169a09430341816ec0c52094d034c82d44169e049b03a380904054a042485a8c1e34066e079f013882c9c0ee602bd015442d3e0b7606290295800640d06014b036781bcc09460b37046680b4c00aa015f014182c6c11ba0ad7040781fbc097e04b9033d819fc0716038485a6c138c0e46094b04a0813940eba06af04a781e6414a606d7045981e34066e079f01758133401b60b4901388099c094607e1012b81d3c16960b3f05a342d2e09360747042642d260ee602a90152812a407f20b3b037a81bcc0ce50b47806d8068c0dba08b3027181b5c09ca079903ae81abc129e091904b882484124e09850497824d410a6072304a58250409460b370169812a4050607ef026382d04106a09a7031281b340032096f00c6806a4168a0267024f82cec014a06c500558014a168b0625025f80984168601b9025e81bd40f06067303a542d0e03d601bf00eb801fc00d10b41806d8068c0dba04e3039181b5c1166088b037981b3c02960b3b04f68099c120a08c3025f8131403520b1b04f880a9413b2081d00ae801bc13de0493041b822d2167f00db0175816dc12c205110379825cc0daa092304948261c12620937049d82cf404e20773059d80aa409510b3d82db81bcc01b601a3036e8294c05d60b370169812a405060b3b0133812fc0fc20b3900f48072403b608c300e6806a41346096e859dc068c0dba0773024f80a94014a04c500e082412167304a302db812fc0fc2015b00ab8095c09820147025c81d3c0eaa05b5042180e52166f04a3015e81d4c0552025703b981f8404cd0b35827181b5c09ca079903ae81abc129e091904b88248414a6072304458123409120357025981e34066e02eb017b8260c067e033d018d80c64063a092d0497824d410a60b31032f8196c128a066102d881bcc0d9e094d00d18036c0d320b33010e808640ca6052500bb804cc028201d700ab807a2166701a3037981b7404e202d3024f812a4050600a504b28070412d60905046181c3a1663088b027181b5c09ca079903ae81abc129e091904b8824841306092d0497824d40e46048d024482ca4121e0657030f819740b5a094d03678052c0d320b2f024b808740432064f0290804cc028200190409800cc02b90b2f84298294c091a048903c680cdc05d608b7013880b4c097e077303bb81d8c050607ef04b28259c098e096b049e82cb40a4208d701208238c083e07dd01fe42cb60c3e018d032b8052c0d9e001905958082402c201ef003e81c621657065700ad8204c0de206e70376812e40256064904cf8195407f2036b01c042ca6111604e3036b813940f32075d03578253c1232097104908260c125a092f049a8214c0e46094b04a08294c05d60b2504a1819640b5e062104a681bcc0d9e069905938125c043a021903288148c02660019046e800cc02b90b2780a580cdc116e02d3025f80a0c163609650104825ac031a01a900f742c960dba04e503ae81e641166088b03cf80bac034600db058f80b24043a021b010c8085c1022073d01518131407f20b21059181934106a0647036681bd410f2090500dd42c8e1166088b03798241403920b1b046e8050410660645009b42c860b5605a900bb823b2163f00db00d181b7409ca079904598222c0f1a03370175822dc04e202d3025f8127c09520283005280794038200ad00b18076c03ae0177003482c74093608f902d48193416350b1d827181b5c09ca079903ae81abc129e091904b8824841306092d0497824d410a60b19058d820d4134e061d04b780064031a007e858dc1bcc0d9e014b00ad42c660b56050f04618233c03d90b1783c680cdc05d6079f01ac8122413e6035d02758137409b2076104f3827d404fe09e304838242411d60343018380c3c0602080702678108413d10b1582758137409b209f902e58294c156208650405813a4120e0909019c8230415660603056f8140c15de0b0d03be812940f1e078503c5817f40b3a0517035c8037c16220607023d8110408a2044d017f810bc07ea07ef02fb81bc4026e06a305898125c14ce002f00ae42c4e0c0e040b02ce8172c14a60af10166817ac10060019023b8220409810b1182ce8037c0d72051702fe8035c09aa008b019c8172c14a6060102e481524099a04d700e78052c161e05eb0578808740bf2013300a08204c041201e900af8059403e201f300ec80144018e0713038e800fc095a006504ea42c3e029601cf026b8037c0d7200d7026a8022c0032004d00fd8078400aa00cf00af807c403e600c5056b81c4c031201b300208276c13be017900d38239a161b05cb052980ce415de0adf02818180c0ec2054b057e82c0c160a0607023d8110415ea0b07024b80874042e0b0b026181f64145e04a301318095c07da03d48585c17e40c0e059d028b81b3409aa05fd009982c2404da08e303ed81f7c08ea047701a9810440bd605fb000c80524112e003300ae42c260a2e05fd00998181c0b3a06cd02a58128c04ae07e703f1811d408ee03530208817ac0bf6001900a48225c0066015c8583c2bd40ec203390133809c40fc204a3012b81ef40ea607d501668114405fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x75b02b880d5404fa0279024c80f7c07ca0b67011d8134411fd0b6f83ce81d8416da03f701518201c0efe0795018982044107e044d03ad81ed40f76048b01368238a16db056d02f18204216d704d902758279c121206d904f18223c0ec203390469806ac16d2081103ad812740ab2056b02a382d9c04da0a4d01e6815ba16d307970253817540bc20545016782934080e05e485b3c1d840eb6055f0285823140aca026d009981b54099e06f3025f8055c118601c885b2c1cf40522082685b1c0b2c05a20a5303cb42d86162a02eb02758137409b2079f019b81e3406ba035904f9812cc06ae0489024682c5c09d2080b04a38139409c608b3026f81e640eba06af036b81c8c14a6094f048c825c41242) (ReplayFast.packedGroup 2 0xb7382758137409b209e7044780bac0f0a0339013f8241c12120b6505b78234c0db204f304f181e740ec20b6b05b8820440f2a079703cc81fac0bb205d5041c8201c059e030103bf813140842042302648101c099e05e5021e8035c0f8a08ed01f58177216e304eb026e8136411a6076703ce81e140eba))))
def a2 : List (Nat × Nat) := [(1418,0x3880f2078839815a0a804e82000c804001a80c005001c), (1421,0xb0038010007f03c81840b801f), (1435,0xbc05d02e01600ad05582a414c0a004f027413609204600b405001c), (1437,0x3e01700b405802a414c09504001f40f205801e00d4050024), (1450,0x2e01600ad054829814409d049023405a028), (1453,0x2020f105c02c01520a60500244118028), (1455,0x7c038010007903a019c0c205c02480e0040011), (1456,0x3880f207883981820ad04e82000c804001a80c005001c), (1457,0xf207883981780b0056829011802c), (1458,0x2dc16a0b005682a410e028), (1461,0xe206a01e20cc06002e81700b505802b41480a004e824011408604202000fe079032010006a01c), (1462,0x3e018008a04302100f0040), (1463,0x7883301800bc05b82d41600a9052028013a08a04302100f004001b80d405001c), (1465,0xe203c81e20cc06002e816a0ad054827c13a090045021010006402000d405001c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f017580c7c05a60281040880a0c09520b8d0133812fc0642025302518169c0dba04fd05e881e0405420bd9024d823ec11f20241042f808940c6e04b901db808f40932061b037a818f4104a08ad03678055c029203fd00af8102c009e0643007442f66097e0823036682f5c079603c901e682dfc0c720bd5032080254013a063700bb8075c10f201de85ebc13f40dba0491025f81c8c0dae06af031e81bcc17a604f905ea80f440f8603cf032080dfc0c7200db00bb8068c097201d700ab807a217ab04f903ae81ef406e20383046f813d217a7063d0379818dc1796013700b582efc0002000504ee42f46098e079903ae80bdc04e2024f05c680c84063e0253013382f34179e049b047c8090410be023d0399822b4054a03fd020e42f3e0c7a06cf0248812fc0e4606d7035781d7410460bc901528131407f20bca85e6c0f24115207bd03c181daa17970637035181bd40c7a013705df8055c0002000500e48059c13ba01b7008981c5a179306cd025f81cdc051e0783030d812f40f7e08a9000c81ef40c7a07d3031b81a8c026e003100ab80572178f02eb019c8279c04fe09e305b142f1616c20b150175813ac09ba04d903c282dd409d2080b04a38139409c6088b04598137c0f32075d027882ed40432021701108208c171a0bb7017b8092c1786026d05dc81e8c0c7e0bc085e1c1e640eba02eb05db80bdc0496021d031c8086c042e081103b282e340432082301648125c09e2078503ba81d8c16aa02a3025582e1c0e66028f01fc82264113e027d030d818dc0c860825025981a8c025e001d00c7800d400fa008685e0c092c043a02eb05db818e404360217040880884043202c9024b81e1404da04bf05dc82ef4054e04c501fc818dc0dea012f05df80f340c8200db00bb8068c120a01d700f542efe0d46063d036a822d402ae015c85dec1e040496076503c280a7c170e0739014781f6c0c360bbb01e480f6c0f790bbb8260812fc0c7a06d50467804cc02ba0033043c800740c6e0383031d81f0c113d0bb9812582edc04360217040881d940f0a0b5503c182e1c0f7e07db03e481ef2176f021b010b820440f36029105aa42ed61166088b0271813940f0a02eb05c5820c40f360ba9025880cec058e0bb3033680fdc120202a3040382e9c0ee6077f024981d2c0e8e030b01248198c1046044f0226809bc099e048b025f819a4175a06f085d9c22cc1062033b033780b1c0962076703cd8139409c604f103ae81e640f0a02eb036e813f403460bb103b98127c0ebe025f015180aa4170204c501fc80c0c10460663013e809e40d4606f5024c808fc120a082500dd80704025200a5001a801aa176308b30418819bc0346076703cd8139409c604f103ae81e1405d60bab013782ebc0f0602a903df80c0c04fa0279011f813040fb6089901f481f2407cd0baf825f819bc09e2075d03c28124c0e96074703318208c0dea0bad01e580f240786066503de8002402ee012f01ed8075c04f601df024c800d2175b066f033481b54026e015700f48057403ae08b5003742eae09ca04e3027e81d9c0f36083103ae81e6411660785017580924049a0b8d03c180a8c055204bd04548131407e603f90148819a4120a066304088071c091e0211027a81f040f5208c7047a820ba17530b8b03cd81e1405d60ba5033680fdc12020ba70124809c40ee6077703b180a8c054a028301858113c089a0b85021f42e9e0eba079905c6820440546028085d2c2e2c0ece079b03cc8294c09e2075d03c280bac172a0283014081fbc098e0b9703b182e8c0ce20355044c809e40492024d040881ef405220445018a42e8e05d6078503cc81d7405020b9703b982e0410460763024f81ddc095206dd05ce809ac097e0ba101e580f340cca066f00bb8068c01b601d7005280792174304bf026b813f40ece079b027881c8c0dae06af0175819a40de606d505cf80a94098a03f9033181a8c171e013700ab80724137601b7034d81b9413c201a885cfc12fc0502028303b3813c40eba0799014e80a4406060811013e809e4045e0499026081f6c07ce0b8f03e68198c070608df027a42e760ec6077703b981e6c0eba079903c280bac0492024d0130820440f7a090101488131407f20b9b026180f6c07da03ef01de42e6e10460663035181bd4092204fd03b3813c40cd206d5009b82e6404e60213027b80dcc0226082500b38051c101d0b9983b380c5409a207cf00db809d403760499001842e5e0ece079b03ae81e640f0a0271013380924049a04bf05c68210410220b81045481efc0922090101488208c0f7a03f903e58198c04260b8f024c42e560ece079b027881d740f320785017580b4c17260271013380924171a0783015480a8c0f7e029101f980fe41022048f0108813d40f5208f5041182e421727079b03ae81e6405d6077303af80aa40546029104228204405610b9183b381e6c0eba078501388099c0492024d025f82e340f0602a9015181efc060603f903de8198c0f920275024c82e3c0fa10b8f8351819a40de606d5009b8055c02ba003085c6c1d740f320743039e82042171707990529813c40eba0785017580bdc066a024b0135809c40eea077303bb81db4093e075f03b182ddc09520283015e81fbc17020b8905c18190c069e0459019442e260c7e03f7015282e1c0fb607bd03e78113c089a0b85021f42e1e09560279013d80d340e66029485c2c133c08710b8383cc81d7405ee03350278813f416fe0b7c85c0c217410bd0b7f836e812fc079603cd031c8190402ee01a3006d8075c014a01e485bec147c097e024b03c2818f416f206f3036a80f4c08ae06390194800240266034d00ab8186c02ba0033024c8007404f6063b044f42dee099e043a85bcc18f40dba064100d18036c014a01e500e08058c03b608c30467807b216ef02eb016980a8c055e084485bac1e1405d604eb026e813640672076104f381e7404fe09e304838242409e6076705b18087404360219010b82dcc0a0602f301a48092c146609ff0514809e407bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f7019a82ddc050607ef0263812a40e4606d7035782044049e026b025f82dfc0c7a06f305f180fe40c6e0bd30351804dc0d6e015704dd42f8e0c7a06f303668126c09fa079903f78131c14a60723036b81abc05d604cd0152812ac052a08690214812e402ae015d045782f4c11e608ef0412818e400360009001942f86066a04e503ae81e641166088b027180bac105e082b047d8090410ce063701db808f40dea063d041281b3c10e601c905ef812ac0e66029485efc0a9416b604c504828190408ae046c85eec1e640eba02f7019a8169c14a602eb01388099c04a6024f018f82e3405a60283014081fbc10220bdb031f80fdc0f4602a503998217c10460bc885edc131c0f32075d017b80cd404e2) (ReplayFast.packedGroup 2 0x17db06a3037a81b340936063d009b82fac10ea0031031d8126400320851030d42fae0c7a06dd00dd8057411ba0159032181304081604730237811e409a2064100dc8068a17d306dd025f82dfc17a50be7817580fe409f202a5039c8237c070604f485f2c1b3409fa06dd03cc8294c0eba))))
def a3 : List (Nat × Nat) := [(1467,0xf207883b01780bb05c02b41520a40510230110028), (1469,0x1f00f507903901a80b4), (1472,0xb0051028013e0920488230110084), (1474,0x1f80f507903901a80b4), (1475,0x3981bc0bb05b029c1440a004f826812c01e), (1478,0x5982a4114089), (1479,0xe006002e812008003c817009204001d00c002200e), (1481,0x3c81e20b705982b41560a9052027412a028), (1491,0xe805c02cc1600ad054822810c028), (1499,0x16e0b005682a414409d049023405a028), (1503,0xe006002d810005c02c014009204001b00c002200c), (1506,0x3880f2078839815a09f04e82000c804001a80c005001c), (1507,0x1c40e006a03380f2078839816a0ad0548274118035), (1513,0xf807003201800b604001e40e406a032017008003801b00c005a0220100048022006), (1516,0x1e40f107403901ba0da06c030016c0b405982b413a090044021c10808003c81a80c804001d00d806a03301800b404801f), (1518,0xf207883981800b605a02cc15a0a9050027813a09404602000c804001d00d806a03301800b405001c), (1520,0x3660f807a03c41d80eb07303001760b805b02d015a0a9050027411808804202000f204001a80a003e010), (1521,0xf207883a01cc0e407003001700b605a02cc15a0a90440218100079032017008003a01c00d806603001680a003e011), (1522,0x3c81e20e606002e016c0b405982b41520a004e823011008604202000f206402000e806c03501980c005a02800f8070028011), (1523,0x3c41c80d806a03241700b305682a411008704200cc05a028), (1524,0x7c03741900c005b02d013a08003c81c80d406402000d806a030016809004402000a0048022006), (1525,0x2220fa07c03c41d60e006002f816c08003c81600a004001b00d404001f), (1526,0x3e81f00f107583801800be05b02c015a08003c812408003601a80c003e011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66f061480a8c098a03f701fc819b40cc606f5048281a8c03760031043c821d4097201370332820940cd203cb01c280e2a18ab079b0608816cc05d604cd061b81ddc093e075f03b1830f405a60c2902548311c0cc603f905f380a94174e030b06288314c0766042901bf81ffc09ea07a5025b80f2c07150c5383348313c18910c51833681134089e048305c24313e0cd206cd024d813f40de60b7b0625809ac0eaa0c4d0004800cc0152015d05f8823740cde0671041e431360cca03ad01c54312e0cd206f3024d812fc02ae016300ae82fc40066066f000480f4c0cc90c498266812e402560429041281032188f02eb061b830f405a604a902d981e6c18220c2903b181d7c093e0777061f831140cda03f7024580a94089a030a8622c16cc0d9a049b03ae81e6409fa0b7b0620809ac1886075506108199410f200a905f8819bc090e04668621c09ac094604c303cd80bac10220257061c824040fc6041b01f643106079a066f006d8068c183d0c3f8351816cc0d9a049b03cc80bac099a06690378804dc00620c3b00ae819b410e608dd01fb820940ce20843023d810aa187b02bd05c9430ee0dba0669009b81bc40d4604c702d981b340936075d03cc80bac185a0031025f802a402ba09b90135821cc02b208dd0024820940ce20843061c80ac40eaa02d301fe812a408a60bf10337430e6098e079b04088095c052207e703f282cdc07f90c3783cd830440b6606cd03ae80bac04e20267025181f84097e02570158830a418660c35033181a8c18590c3583cd81d7407f202a5018481e0c0f7e07d303de430ce115203c903c182322186306cd024d81e6c0f320a53017581de40ee6077f024981d2c171a0663061580fdc09fa0c2f01638201c0616028d02268188c08f6048b000c819c40cd2014b0378804dc02b2003100ae430be07ee06cd03cd80bac04e20267060d81d4c097e02830614830b4091603cd01e48112c17090c2d824d819a40de2013700188055c02b90c2b83a58198c171a049303b981de40d9a049b036b81e640eba06af04a78246412e2092104938263c12620937049d81c8c12960941052980bac0cda06f5061181fbc05620c27025880cec0cde01a3061483074183e026f012881d5418420665043c805dc03be01bb046d824141346016b04b7430a60932001906128188c05190c2783a58198c171a077303bc81b34093602eb01388099c05a6074f025f80a6c184a0b8f01e6819bc01b601a3060f430960f32001b000c820940c4602dd04214308e0e960663033681bd4171a049303b981de40d9a049b036b81e640eba06af04a78246412e2092104938263c12620937049d80bac0fd203f301418201c0956028d031180064183604b1019d819bc03460c1d060f809bc04a2075506108199410f2017700ef806ec010e01dd046d824141346016b034b825ac12b2005f038f80202184304b701d780e2a183f066f024d812fc07960665043c805dc03be01d6860ec1bd40d9a049b033482e3c026e04bf00a0800c404de066500ae81d5410e6038b041280e8218370271016981d4a183308b3027181b5c09ca079903ae81abc129e091904b882484124e083104c7824c4126e05b303cd81c8c12960941052980bac105e074703c5823ec0482085f033180edc047a04990334820940d9e06f104398072402c60c1103f78305c07ee04fd048080a8c054a08e1011c80b1c0616074f013881ddc0ec6044f022682e14087d0c1783cd830440cda06dd060a81314084a090500da806dc0cde04cf00d280cec08ce046d01e88114c13320671049e806a412dd0c1583368131c0f360c11024c80bac120202a30470808e4095202c7015e81d3c0ea2026b01388127c0ec60bf105bd819bc1826041f023180ff2182704cd0215811b40ff90c11817580fcc050602a28607c13940f320a5303ae822cc111604e301758169c05ee0335060081dec0ee2077903be812940f1e078b05bb8208c0506028103f78301c0c7e03f704318302c0e72028f030d80064181a063701c182f9c0f8e07b102258113c08f604d10223430360c7a04cd035182fbc0de2003100ae821cc11ba063b03218210c08f6042a8605c12ac1046063d03cc81d7405ee0335052981334102202950127821a404d204290215812fc0972047b03218052c1026015d0604818dc11e608ef0412818e40036000900194302610f20875031c818ec07410c0783cc8294c0ef6075d017b80cd40ef20b77014181fbc098e0281025481e2c1046078f031e812940efa0771017581b7409fa06f306018301404d2031b019082fb40c6e03f9043181ce4051e038101c18186c09720369000c82fac0c720033000443016092204fd036e8208c0e4606d70357812fc17a603f905f382f640f650c03831e81bcc09fa0799052981d7405ee033505bb80a0c0fde04c701408208c0e4606d7035782044049e0269025f82f8c07f2063705e9804dc115e015700ae4300609ca079903ae80bdc066a088b02d38294c116604e3017582f740eea077303bb81d7c0ec60b77014181fbc17ea063f01fb80a9417ee049b036682fe417ce028f031b8186c0d460bef000c800c402ba0bfd01358094c0636032103de82ffc0986048b022680fb40f9d0bff831e81bc410e60159046e818ec098206430421811ec08e50bfd831f812fc17f6048b01e68112c17090bfb831e81bc402ad0bf983668126c0956063f03cc81d7405ee04cd040880a54049e08690135810a4085604bf025c811ec0906048b032182e140c7a014b02278204c09a2015d022381edc11c603ad01d0818dc104a087485fbc12ac09ca075d03cc820bc10560867039980a5217eb04e503cc8294c0eea075d017b80cd40ee60b77014181fbc098e04a903b181d7c093e0777027181c8c0dae06af04598222c05d604fd05bd82f84093606cd05f28124417ce0637037a81a8c17d2026b019082fcc01b60b3b05f880a74051e00a905f78186c0062001885f9c11a40c810bf1836e8036c034600a485f7c1334097201290214818ec0819) (ReplayFast.packedGroup 3 0x94702728138c116604df03cc8294c181e083103cd816cc18320c31060881fbc18ae0c5503b881df40f1e0c5f062e8198c07f20863048080a8c06160ba702548318c0cda0c51022781ec40f8e037f01c180e9409ee07aa8631c19a4189206cd024d81bcc18c2026903aa831340012003300ae8237402ae015903388052408160825062c431860cd206f3024d812fc1896015703638057400610c5f817580064185206230156431760cd20137037881a8c0d9a049b03cc80bac185a0031025f806ec02ba0873046e820940ce20843062c8131418b603f703364316e0dba04fd0482806d40cde04cf041e43166099a0429021580e8408f2066503378050218af079b060881b34093602eb019d80afc058e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc6903668157c0ec2027f03ce8319c060204cf036c81de40926074b05b78157411a60b6b009781bd40ae2002f00dd806e409a200b1047f8155c003208708635c1b34095a02eb015580abc0aae07ef04228038c00320c1104038124c095608708634c142c0a2a08108633c1e640eba08108632c2f1416c20b150175813ac09ba04d905e3813a41016) (ReplayFast.packedGroup 0 0xc6d826e813ac09b2080b04848156401be02eb02748241c16ca))))
def a4 : List (Nat × Nat) := [(1527,0x7883b01d60e806002d8160051024810006c011), (1528,0x9a02d00fa07901a80b4048014), (1529,0x1f40f407603701800bc05b01f0080036), (1533,0x5801c00c005b02000b8050024810006c020), (1544,0x3c41ca0b805682a4110028), (1545,0x2000fd07a03c41d80eb07402f016007c), (1549,0x3b01780b0056829014009d04a023011601c), (1552,0x3c41d80e106e033419408c), (1561,0x3c81c20dd06d02e016e0a004e8250124088), (1586,0x3880f2078839815a09d04602000c804001a80c005001c), (1587,0x59822810c084), (1588,0x30012008a0430210080010), (1589,0x7903c41cc0c005d82e015a0ab0548290144093048010006e030014007c02200c), (1590,0x1c40d903c41980c005e02e815a0a904e824c12008a044821010006402000d406002a014007c03800c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4eb026d8137409ce0947067e813b409de057502bb814f40a76094f04ae825cc1246092904c5824c4126e058f04a5825040b26050d0689816341a0a0d1502c28205406c6036502c381fbc12d20175007882664127a096f00bf806c40326020b068b8039c01c2057302c180acc1a320d1b04888245402010d1b82578105c046e02da868cc13ac09b6094704898245c0b12036e868bc2664127e094700f7807d40dfa09a503db826840dc60151048b4345609d604db04a3814340b1a0d05067e813b409de057502bb814f40a76094f04ae825cc1246092904c5824c4126e058f04a5825040d460855007a803ac0b0e08090455826640fde093d04b7805fc03620169068680644122a019500cf8270c082e011302558203419b604988689c12bc09d604db026e8139c128e0cfd0276813bc0af2057f03ce815d40aee053d029d8253c12ba09730491824a413160931049b8163c12960941068881614102a074b01fc80d8c06ce036502c380a9410d207ef007880a3c13320811049e80ad412de02db011882444122a0589008043446099a04eb026d8251c19fa04ed0277815d40aee053d029d8253c12ba09730491824a413160931049b8163c1296094103518215401ea00eb02c38202411560999043481fbc127a03ff04b783434122a0917068780e840252058b021481bc4028e04c500898203c02cd0d0f835181334075e042702148122c098a0591036d81bd410f601c7044843436128e00f7007e8244a1a1704eb026d8251c09da04ef02bb814f41112085502c380ec4114608cb03a6820440e6a02270488434260d9a00190018801f4010d0d0782c68160401ca0cfd0276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc1a020585040a80d8c06ca058700ba803c40326099900cd824f412de01b1002b833fa1a0b0135009c8161c0b0a08148681c1d1c093603f9042580a94095602950399434060b1a05810072833f409da04ef02ba815dc0a7a053b04a78257412e6092304948262c12620937042a803ac0b0e0809045582664127a096f00d88015c02d2019100cd833fa19ff00b3005c81b0a19fb04ed0277803b411ee058502c38205219f704eb026d8251c09da04ef02ba815dc0a7a053b04a78257412e6092304948262c1262093702c780634031e018904b68275c1226091702c4824fc06ea036f02c28215401de00eb007c8161c117e09a0867cc01fc009a0088867bc13bc113604b902768217c1702022b045c80d9c07750cf5809a804b40c950cf3825581ce405290cf182688112219df04cb020c433b6097201350096819e40cfa038501c5433ae029606cd00278015402be080d046e433a602fa018304ef4339e027e06ed00ab433960efa077903f881fd406fe038301bc4338e00aa015f04068055a19c306f106504337e0806040903f74337604920229065c8217a19b704af016c433660bfe019300c8805cc098a016d03028180c10ae0484866bc12bc05b202e104008201219ab06d500a48006c101e003300ae4334e029608dd00288057a19a306cd06518006400aa00328667c32540a36051900984333602d20cc500c88082a199700e100c28073c032600c500ce433260526088701b64331e0526021301b64331602fe01b104374330e027606d5035182164005e015c8660c1ae401ce014b065d432fe0daa06a30378800bc02b2015c865ec1ad40d6609d2865dc1b3c1026005100af432e60e82073b0408432de045603e5013a432d61276093d04d1826640dbd0cb3864781d221963019500438064c00fe00688657c16640b3608308656c1e8408fa034101ad432ae0daa001900748052c1026015f00ae80134006206c08654c17c40bea08308653c03a4029608dd00278057a194b08c903de81e0c0fa90ca3836681ae4003200e30029432860d4606d5009b8055c0062015c864fc1534192d0c9d83798055a1937053f02ca8167c190d0c9981a28120406b50c9782e681824190d0c95809a804ec0c190c9382a7832421923060b02e78321a191f089d064543236030e087b00c88072a191708c903de81e0c0fa50c8983678052c1636005100af4321e0e7e074504084321609d604dd026c82c5405d60b6105e283194092e021d010d80864042e022106388139409c6088f0445822cc0f32075d05c68319c128e082f026f80b0405920bb702d3818e419060499000d800640c76061b01478105405b90c8383668024c05d60c81031b80fe40546080703c081e8c0e72063f01c0812e4074a03b30019820940c7a015d00a481bcc02b10c81836b81e640eba06af04a78246412e2092104c18262c12620937049d81b34012602f703918252c12820491052980bac09f2087900978077c0376015d063981dd40ef607a3031f81bd418f607ef063f818f4177e08dd025f805040c860641022c811e408d50c7f831f831dc04da02530190831f40c8204870235431f60dea00db00d18241402ee016b046d825bc13450c7b831f81bd40d9a087900ae8021c037601df03f480fcc100e04ab0147831d418ee026d012980c8418f204d50243811aa18f3061b031f81bd40c8200db00d18241402ee01dd00b58236c1346069704b58256400be071f0040431de097e03cd03208036c0346017700eb431d6025e06a30366813340c7a0bbf0449823740282063b032181904082204790215431ce14a60723036b81abc05d60c11015181fbc098a03f70263818fc0dba06f50482806d40c8204cf004e8026408ae0be905f9431c618ca0221010b808640436021d024b82f1416c20b150175813ac09ba04d90405813a4120e090903b081e7404fe0b65036c8319c060204cf0634831bc0f2a05d902cb820e4100e06cd03bc8124c0e9604c501fb82dbc0bae06f500da804bc0376002e8637c2d8418ca021b010c8085c162a02eb02758136409ba080b02748241c16ca0c69013f81e7412120865011080874092e0bc5052982044059e0543025681b3418d60559006f831b4104e084f046c812ac0aba055703518006410e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4db04a3833f409da04ef02ba815dc0a7a053b04a78257412e6092304948262c1262093702c78252c12820593014c80b9c05d2050d02c6834141a420585040a80d8c06ca0d1902c381fbc12d201850078805d413320193049e8082c12de01b1068b8039c01c2057302c180acc1a460911048a804021a4704af020b808dc05ad0d2182758136c128e050d02c683414095e0cfd0276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc0b1e094b04a08164c0d460855007a803ac0b0e08090455826640fde0969049e825bc02fe01b100b48343403220915010580654033e0417068b8044c01c2080d02c181264056602d6868fc13b409de0577029e8222410aa086702c38228a1a3b) (ReplayFast.packedGroup 2 0x693c164c09ce04eb026d8251c19fa057d067d8160401ca04ed0277815d40aee053d029d8253c12ba09730491824a413160931049b8163c10aa00ef00758161c101208ab04cc825a4127a096f00d88015c1a1a0d17048a8245c03fe02010041801f419fe005d002d8009c0a0209cd00484349609d6))))
def a5 : List (Nat × Nat) := [(1602,0x1c407903c41cc0ad04e82000c804001a80c005001c), (1603,0xc90510248114089), (1604,0x38013c08003f81e40c205c01f007c034016), (1605,0x1e40da06a03241700b70500250124088), (1606,0xf807802000fe07903881a00b005001c00dc06002f), (1607,0x3c81b40c905c02dc16a0a004b0250124088), (1609,0x3c015008a04481c0090028), (1610,0x3801980a80388144050011), (1612,0x7f83841820bc05c02dc140040), (1613,0x2a013c08a044812005001e), (1614,0xb0038010007903081700a0020), (1615,0x33015008a0448130090028), (1616,0x1c009004001840b805802480c002200e), (1617,0x47813c037017807c034011), (1618,0x1f20f206d03501700b70500250124088), (1619,0x70027810007f03081600a002f010007c03400e), (1620,0x6cc1e00a803800e806c028), (1621,0x70027812008003f81840b805001800bc03e011), (1622,0x3fc1f20c105e02ec140040), (1623,0x6cc15009e01d00d805001e), (1624,0x11107802b815a08003881b80a003e01800bc05a00e), (1625,0x3c81b40c905c02dc16a0a004b0250124091), (1626,0x3811ac41b40d4), (1627,0x7f833c17c0a004f825812201e), (1628,0xa20490244114089), (1629,0x38013c08003081780b805001f007c034016), (1630,0x7202d015806a02200a8048014006), (1631,0x1c009004001840bc05002480c002200c), (1632,0x1c009e04001fc0c205c02800dc03e01a), (1633,0x9004001c40c205c02480c002200c), (1634,0xbf02000fe0710338178076037), (1635,0xcf06482dc15e096047022010e006), (1636,0x19e0c905b82bc142087), (1637,0x3c017408003f81f40e206c028013c07803b01b80c806001a), (1638,0x7802000fe071037019c0bc05002480ec06e030), (1639,0x3801980a804801c40a2028), (1640,0x13c09002800dc06002f00f806802200c), (1641,0x70027810007f03081600a003e010007c034016), (1642,0x38012008003081600a004f018007c02200c), (1643,0xfe078039819c0be05802bc14c08e), (1644,0x5c01e00e106c030016a0a804001b80a004d0248100060028), (1645,0x1dc0be05802bc14c08e), (1646,0x1600af051028013e09d04d824812208c), (1647,0x1e40ed073033415a0a2), (1648,0xe004802000c205c02480c002200e), (1649,0x47c1c009004001840b8050018008002200e), (1650,0x1da0e50678324142048), (1651,0xb0038010006102a814009a020), (1652,0xe407103781900b405602a00bc044012), (1653,0xe004f024010007f030814007c03000f806802200e), (1654,0x3b01d60e006e02e81180710300144074011), (1655,0x1fc0f0077839819c0ae), (1656,0x1fc0f807b83c81cc0b6), (1657,0x1cc0c705b02b814e0a2), (1658,0x3381980b6038814406c011), (1659,0x7141e00e0058028814009f0490244118088), (1660,0x5702780dc05e01f00c005e02a010007c02c00e), (1661,0x72e0da06b03500e606002700fe06f032010005e01c), (1662,0x38a0c004e019408001c), (1663,0x4d816c07601f00dc064026), (1665,0x7883981920b805b02c015c0a90510280122028), (1666,0xe283001380710288100038011), (1667,0x72e0e283c01cc0c005b027010007f037014008003201800bc05a01c), (1668,0x2b812006e02800f806002f013007c022008), (1669,0x1b40d606a01c20c00580280138091044012408001c), (1670,0xe006d03581a80ce019c092047), (1671,0x1e20ee076038419a0c806002c013808003f813c09204602000dc038011), (1672,0x1b40d606a01e40f107303001600af04e02000fe04902000dc038011), (1674,0x6d03581a807903c01cc0c005f02c015e09c04802000fe04902000dc06001c), (1675,0x3821ac43801b40d606a033817e07f035010007f03b01b80a803e), (1676,0x1b40d606a01920c004e013808001c), (1677,0x3ac19e0be05802bc15409f), (1678,0x3580fe07903981800be05802bc138090040010006e03401800b405001c), (1679,0x7141800b00578280138091044012408001c), (1680,0x6d03581a807f03c81e00e606002f815e0a604e024010004902000dc06001c), (1681,0x3ac19e0be05782a814c09f), (1682,0x3681ac0d403f81e40e606002f81620af054827010004001b80c005a01c), (1683,0x39706b03500fe073030016c0ae04e020009204001a00c005a01c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53b04a78257412e6092304948262c1262093702c78252c1282059306b181614102a036301b380d940b0e09e503f7825a401e2093f04cc8266c127a093904b3825bc1266069904c6824ac124a097504af825441ada0d6b00bf8062c12b6058906b2435b6095e0577029e8039c01c2057302c18357c056602db017081ffc051e0811024a8095404290d6b82c08164c036204ef0276820540b0e00f301b3815e40e96050d06b381624024a0d6901528131407f203fb02c68335c0b220861024c8072c032a080d043d435a60956028f048681aec0d3a0017007f826b401690d678286820540b0e00090277813b401e6036702bb816040af2053d020b835940b1a0d0500ba8064c03360195069a812ac00b20cdb0486808d21acb041703a5812bc099a03f9047980a940ff6028f016d8204404610d638286833f409da04ef036c815d40aee053d029d8253c12ba09730491824a413160931049b8163c1296094102c98222410aa00f5007581a8c0b0e08090455826640fde0969049e8259c12de069900d8835840996017f00c581c340e2a095b02c480ffc07420385021480fdc0b2206f500db8071c0226013702c5820b4072a0231011a820421ac3059300d8815dc0fde08890286812bc0a7a0d5d0073803840ae6058301598346c0b1200f700948357c10760cd702c6812ac02d209c304304357e045a02330408435760b2601b102bb81fbc0a1a06a30075803d4111206d906ab803dc0252050706ac8356c0b1a0169043080654033e09c30089812ac101a0cd7024c4356e0aee086901ff8343a1ab3059302c581bc4028e080f00f7808221aaf06a302bb814f40b12041701c2835540972013702c5820b407360395039a808c410210d55849f815d40aee053d029d8253c12ba09730491824a413160931049b826640b260d5302c6805a410c2020b00cf807d403de06fd04d281edc134206e903718044a1aa7058901c28164c099a03ff01d0810a4098a03f702c881bd4036e020d00e3807bc022604c1007e80e6a1aa3058f04a5825040af6058102708352c094a0d4f06a0835341a490d4f8252833f409da04ef02ba815dc0a7a053b04a78257412e6092304948262c1262093702c78164c09b604eb024d81e440f0e087f02b981ae401ce014b06a181614102a036301b2834640b0e09690090803c401e60999049e825bc0362018b068b807ec0412004d046e8204c004200250373804f413a50d4d867e813b409de057502bb814f40a76094f04ae825cc1246092904c5824c4126e058f04a5825040b0205930286834c40b0a081501b180d9c06ca0d1902c381fbc12d201250078803cc0012093f04cc8266c127a093904b7824cc03160d3b04c6816341256017504928064c12ea019504af800cc12a20011000b8242c121a072486a5c33f409da04ef02ba815dc0a7a053b04a78257412e6092304948262c1262093702c78252c1282057b02c08164c09c204db0275834f40afa00e5067d835040e8e0d470177816341a920585040a80d8c06ca0d1902c3825a4024600f100ba826640326093d0105825bc1a2e01b086a4c164c19fa0cfb0072813b409de057502bb814f40a76094f04ae825cc1246092904c5824c4126e04db02758215401d605870404822ac13320969049e825bc036200570686805a41a2e09bc86a3c13840af60d4102c9833f40afa0cfb02c08039409da04ef02ba815dc0a7a053b04a78257412e6092304948262c12620937026d813ac1a8a0585040a80d8c06ce0365068c8161c12d200f104cc824f412de01b1002b8345c03fe0201003e802d40932002902508217c0ae6027d04524351609da04ef02bb814f41112085506858161c0b1608a3042e815cc1a850d43869681b3a1a830593067e815f419f605810072813b409de057502bb814f40a76094f04ae825cc1246092904c5824c4126e04db0275814341a7e0585040a80d8c06ca0d1902c3825a4024a00f1000482664127a096f00d88015c1a710d3f82c9833f40afa0cfb0072813b409de057502bb814f40a76094f04ae825cc1246092904c5824c4126e04db02758215401d605870404822ac13320969049e825bc0362005706868345c122e01ff000e801f21a7b0cfd0276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc0b1e094b04a0816040b2604db0275834941a66050d069881614102a036301b380d941a32058703f7825a4024a00f10079800241332093d04b7806c403160d3b02c6805d40326020b068b8039c01c2057302c180acc1a360911048a804021a77053b029e815d40aee058f04a58250419fa0969049f8266c1272093304c6824ac124a097504af825440b02059300d881434095e094f04ae825cc1246092904c5824c4126e04db0275821a41a6e0d390073803840ae60583041d808b404660810869cc345c03ee0201069a434de09560059038d8336c121a0915011a434d6016a085b0360800ba1a6707470695434c60a1a0d150688434be0aea0577029e814ec129e095d04b98248c1252098b0498824dc0b1e094b04a0816040b260579026d8137409d604e704a3813bc09da0cfd0694834941a3a049b03a3834ac10fe04a503c881e1c0ae606b900738052c1a5a0585040a80d8c06ca0d1902c38048401e200f304cc824f412de01b100c5807bc03f6020900288013411ba08130352800940dce013d04e9434b60b26014b0073813ac09b60947067e813b409de057502bb814f40a76094f04ae825cc1246092904c5824c4126e0855007581bc40b0e0809045582664127a096f00d883434122e087300c58082403dd0d2b824d813ac09b609470276813bc0aee053d068f8161406ce0867012180e9c06f609108694c13ac09b604e704a3833f409da04ef02bf815d40aee053d029d8253c12ba09730491824a413160931049b8163c0b02059302be8039419f60d2702c28205406c60365068c8161c12d200f1007982664127a096f00d88015c1a2e01ff01008020c00fa0cff002e8016c004e09cd02c18024405e9) (ReplayFast.packedGroup 3 0x95102c08164c0362094f04ae825cc1246092904c5824c4126e09990286807bc03ea0d35026081bf400b209a5048681edc1342015302b98357c04ea076486b9c14341a0a0cfd0276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc0b1e094b04a08164c11120855007a803bc01d606a302c3820241156099903f7825a4127a093f04b78266c0362017f00b4824e410c20933010580654033e098d04958249412ea095f04a8835c401ce00e102b98160c05660d2302c4803dc13860113002c82034121a001103928242a1ae3093f04cc807bc03ea06fd04d281edc134206e903718044a1adf0579026e8160409c2057b069781b641aa204e903ce833f409da04ef02ba815dc0a7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93f04cc8266c127a093904b7824cc02fe098d00c9824ac0416019b00ca80684124a097504af825441aea00e70070815cc0b060d5f015980b5c1a4607ff02c4835dc1af20811024a8095404290d79839281d941216027500088130402350d77807f80404121a07650109435d60a76053d02ba815dc127e099b049c824cc131a092b0492825d412be) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9730491824a413160931049b8163c1296094102c9815e40a1a0d6f014c80ba40b1a0d0506b981614102a074b01b180d9c06ca058704f281fbc12d200f100798002402ea) (ReplayFast.packedGroup 0 0xd7b8257833f409da04ef02c0813840af60d2f036c815d40aee053d029d8253c12ba))))))
def a6 : List (Nat × Nat) := [(1684,0x1cb83581a807f03981800b6057027010004001a00c005a01c), (1687,0x6b01fc0f2073030017c0b604e020008003401800b405001c), (1690,0x13608802d812007602800f8070037018009802200c), (1704,0x1c50da06a01fc0f2073030017c0b605602a413808002000e006001c), (1705,0x1fc0f107703ac19a0c806002c015209c04001d80dc067028013809204001f00e0038008), (1707,0xe080fe07903ac1a80cd06403001600af054827010808003b01b80ce054027012408003e01c00b4038011), (1708,0xfe070030013808003b01b809e04902000f8038011), (1709,0x7903c41d60e407083341900c005802bc13808003f813c09204602000dc038011), (1711,0x15e0a204f824811e084), (1714,0xf1075833c1920be05c02c015e0a90510248108028), (1716,0xaa80b605782a414e08403b019c09e03e01c00dc022004), (1718,0x1d60c005f02c015e0a904e023010807f02000fc06e01c), (1719,0x1c507f03c81cc0c005f02d81600af056027012008002000c005001c), (1720,0x70435885f82900fe06a032010007f03b01b80d0054028012407c008), (1721,0x38a0fe07903981800be057829813809004001c409204001b80c005a01c), (1723,0xaa80a604f8238110084033813c08e004), (1724,0x2aa053819c0be050027c11c08704201b80a004f0230078022004), (1725,0x1c507f03c81cc0c005f02d815e0ac050027012008002000c005001c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b016c80ad4051e081086e9c06c409d604dd026d813841b7608b906de8373c095e0db906e881e540f2e051503688001c025206a30017807dc032a01ef00aa8165c046e02d7020a8177c02d2019086e8c13ac09ba04db0270836ec09de04ed0075806c411720dbd040481c140e12094b04a0825a4127e070b06dc81fbc1b9a054902a58145c129e06d10003804a40d4609190017825dc03ee0923068b824a4126e098b04984373e1222091500804373609d604db0270836ec117208090385813b409de00eb06868266c122a09390499826341256092504ba824741b8604ab002c81c441b8a0dcb02b48142c025a06d1000381a8c0322002f00ca4372e11720dc501c2813bc09da00ef0404812dc09b60dc904538357c113e08bd06918128c056a02b303fd8204404b2073d03b28084c0fc2038f01c58125c043d0dc986e38144c0b8a06d10003804a40d4601910017806521b8f01b103658055403de01f706c2821d40a12095486e2c105c095e04cd01748370419b6087d01fb81264046e0235040882db418d20543037a8220c0da10dc381c28105c036204eb06dd822e409da04ef06d3836fc098a010b00b4837040ad2053503688001c005e01f7005e807bc016a04c100a3805540942069102e280e7c0f120d5f045043706082e02e901ff80e8408510dbf80d882704138e09bd005a807bc0d8a01190089436f6095e04dd02758244c122e00fd02fb8175c0aba068b03f78105c06ee0811015a808c405ae02db014c436ee120e094686dcc160409c2057b069781b640aea0577029e814ec129e095d04b98248c1252098b0498824dc0b1e094b04a08164c0af204dd0277813b419fa0d510274836340afa00e506d28368c0936074706d88205406c6036702c3803c401e60999049e825bc0362018d002b836d40ae60787042e836dc1096058902c68048c02ea0d0700c98026c012e020b00cd8066400e601ef005a80174029a0151035d8274a1b6f0787024d80e9c113e02770123822921b6b00e5035c802d4040200c100f7801f402a6014f000f8008c13a50db381d381d1c0fde04cd01fc80bbc10860895015281fe419e60295039980e5a1b63074702c78252c12820cfd06d2825a40b26058102be8039409da04ef02ba815dc0a7a053b04a78257412e6092304948262c1262093702c28222410aa00ef00758161c10120999049e825bc0362018d002b836b401ee0daf02b981e1c10ba08a3017781634024e016900c88270a1b5f06b90014802d400fa00c086d6c16040b0a059300d88369c0a76053d02ba815dc127e099b049c824cc131a092b0492825d412be095103f78253c12ba09730491824a413160931049b81624070a03a306d48163402d20dab005a81aec0d7a06b90486826840ae6022301f080dcc07310dab81008045c13820d710081436a605de0d8e86d3c1b04020e0111005a827021b4b04ed0277822ac06ca058702c2821521b470cfd0276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc0b1e094b04a081fbc098e0da104eb825bc127a0d8902c28205406c6058704cc803c21b43057703f7814340b26058102be8039409da04ef036c8163c1296094102bd806c4031a005706cb815cc1b32081501b180d9c0b0e000906ce8367c024a001d003e80304010e0d3486cfc15cc0aee053d02c4822ec113e08bd01d28210c072a039303f280dac0f790d9d82bd816341a0a017506838064c0136009700cc822321b37074b01fc80e94108602a501c9833ca1b33057d02c08015c0b26018d00d88163c12960941067e825a40a1a00e50276813bc0aee053d02c2836441112085506c9816340b0e0589040480e14108603a106ca4365e0d720019005a801f401810d95845d8227c07290d938351800740252007d00608021c10b6003086c8c161410aa0587040481a8c09de04ed0075815d40aee053d029d8253c12ba09730491824a413160931049b8164c1a0a016904308082c033e0d7086c7c16240b0a057703f78133407fe084301d08354c0852010900818042c07ee09bf02c8806da1b1b0579026e8160409c2057b069781b641aa204e903ce813bc1afa07790252835fc093602e703c3821fc1b16028503f980a8a1b170cfd0276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc0b1e094b04a081fbc098e0d8704eb825bc127a0d8902c28205406c6058704cc803c21b130cfd0276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc10aa00ef00758161c117e099886c3c250419fa0969049f8164c0ae6014b02c08039c0af202e70276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc03620d8302c28205406c6036702c3803c401e6099b04cc824e4127a093304b3826340d32092b0492825d412be095106c2807bc02fe018b04ad816241ac90d85835c807ec0402004d0028802d40d4a00590485824340e490d8382c08164c0362057300a58039c05ce049b0257813b409de057502bb814ec0a7a088900778219c1b0201ef02658336c05b6028f015a820421b0306f1035c807ec04020209002680144016a0873035280164005609c886bfc35f4094a0cfd0276813bc0aea0577029e814ec129e095d04b98248c1252098b0498824dc0b1e094b04a0815ec0b02059302bc814341ade02990174816341a0a0d7302c28205406c6036701b28161c12d200f100798002402ea093f04cc8266c127a093904b7824cc02fe098d00c9824ac032a09250017800cc12ea069d024c8257c12a2090d0392822141216036d0008816221afb04af02bc813740b0204e102bd834bc0db20d51027481e7419fa04ed0277815d40aee053d029d8253c12ba09730491824a413160931049b8163c1296094102c9835ec093602e703a38347c0b0a081501b180d9c06ca0587043381fbc01e2085f01218212c133208a50435812e4076a037d01d381634127a02db02c580a8c0b12017504b78132c0ffa0147017e80bec0326033101058160c1989) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x38506f28152c0b3a05f306af8227c117a02b3012a8348c1a360811017881ce40742039c86f2c37741bc2012700b48377c032a09c302558378c0a260527069180aca1bc706d1000381a8c005d0de182b4819ac0b8a02b306ea8348c05310ddf80b4806421bbb0417026680ba41b8204c501fb8376c0a16051306ea4376e0da20007009481a8c005e011504e282244095605c702b68336c1abd0dd980d8813ac09ba04db0270836ec11720dbd06e782024096e0db906e9817dc0a5e05d702ae81b44000e07ef01c28375c114e0d5f044f822f41baa04a3014c8348c056a02b303fd82044043e0259024881cf40eca021303f080e3c07150dd782df81ae402aa001b00f78013403f50dd5820b812bc1abe) (ReplayFast.packedGroup 2 0x37b6036204eb026e8136c09c20dbb045c836f41b9e080906dc8376401ce00e106f5437ae1bd205f702eb815740b7e066303f783754056602990691437a6095e04e1026e813ac1a1a0de703ca81e5c0a2a059700948378c046e0195016b810540bbe0dde86f3c1fbc082e))))
def a7 : List (Nat × Nat) := [(1730,0xaa817f05b0278108076033817807c03801b808003e004), (1735,0x3f81e40f1073039019a0c806002c015209c04001d80dc067027011408003e01c0098038008), (1736,0x38207141fc0c8060027010007603881b80ce04001f00b4038011), (1737,0xb605702400ec06e027812407c03701800bc04c011), (1738,0x3c81dc0d4068033c1940a204f824810804e), (1739,0x5b02b80ec06e01f00e006e030017809803e011), (1740,0x38a0fe07903ac1c80c806002d815c09f04e024010006702000c005a01c), (1741,0x7903c41cc0e406f033c1920b805b02c015c0a9051023809c028), (1743,0xf207883901a80c906002f8138084027010003c01c), (1746,0x38a0e5060027008001c), (1747,0x7302d80ec06e033812408a03e01c00dc04c009), (1749,0x1c10d6213707f03981a80c804001fc0ec06e034019c0a804902280f804c008), (1751,0x5b02b80ec06e02780f807003701800bc04c01f), (1753,0x3c81e20e6072033c1920b805b02b81520a20488138050026), (1754,0x1fc0b605702000fe07603901b80a803801b80c005e026011007c024004), (1756,0x38a0fe07903981800be05b02b013808002000c005001c), (1757,0x3881c00d606a03380b6), (1758,0xe286d035819c07903981c80c806002f815e0840338138080028), (1760,0x7883ac1d00cf06682bc152070), (1763,0xb280fe06002d813c092048021010007f037019c09e04902000f8070037018007c03a004), (1767,0x1c50e006d03581a80ce03380ce04f), (1770,0x1d60cf05f02c015e0a9051027c124084), (1775,0x17007802000e206e0338140092030), (1777,0x8802400a004901800b403a011), (1779,0x7903981c80d406783341900c005f02bc1580a20480210100076037019c09e049023010007403001680a003c01d), (1782,0xda03f81e40e607203341900c005f02d815e0ac04e024010007f037019c08003801b80c005a028)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b903668393400b204ab020b812bc09de00eb0077822e41012070b03828392c12b60567034c8259c127a0999049b824c4131609290491825cc12360951048681c94046a090b016b80004001a04ad0159800dc0cd600cb004580354007e00c88726c02d41c9209b300874392e082e04af045c813b405d20dc10262839240956087d066d8204404690e49805a82704136601048723c24fc133601b103858158c0bb6099502b08253c1262091904c5825c41252092104918249c12e60989048d824bc12a2099304cc8387c1b0a015300a782684134a07b68722c136409d60579071e8390c10ca081507204390e09ca04e304458023c0afe0583040f439060aee07ef038281c241296094104b4806c409de04ed0404822e41b2200eb02c680bac1c7e00f706ac8356c0afa005706c9438fe0aee07ef035181c140e12094b04a0825a41b1e0d57002b815f21c7b04d9026e813ac09c20db906dd438ee0d460de30089804521c73059d02a18258c0b8a0951017482434051e0235066d438de095e05fb02b18176c0d1e05c103f780ba41abe02db016c80ad4051e0810871ac1a8c0da200b5005e826cc1bc601088719c06c41bf204e70274813ac09ba04db0270836ec11720809038281c241296094104b481c2c0e0e0db90276838ac0c2205f702978175c0aba055b034581b44000e07ef04a780e141232097104908249c13120949049b838c401ce00e102df8198c1baa02b3014c8348a1c6304170308803640aba05d70358838bc0b7e0237044f83754117a029902518348c008a04ad0159801e4019a007503318026c01910e2f8308803640d6206b9071681b84008601f9005f801e403ea00b702698022c01360663003880acc099203fc8716c1ae40d620999070f807e404020045005b8128c007a003b0046826940cc6045d015980c921c5704eb026e8136c09c20dbb06dc837e409ce06b1045c820240e0a070904a58250412d2093f0385813b409de00eb04cd824e41266098d04958381c1c4a055102a9817440bd2051d04be8253c0fde06a304b9824641236097104a8825ec1252098b0498824dc1c5205a100738389a1c5300eb0385817440aa2055304a78246412e2097b04948262c1262093704cc80e14082e04e70274808dc113e0dd506ca80e4405d204b901cf814140c2a09a900b48377c0de2019f00894389e0d4606d10277813b401d600ef00d8822e41012070b038481ae4114e0e1f00fb808041b0a09af005a8054c029e0109002c8274c11610e2582758137409b604e106dd813b41b720809045c837e409ce04ef00758381c0e0a070904a58250412d2093f04cd824e41266098d04958249401de06b10385803641c3605170285814540a12095303f7825d41236091d04b9825541246092904c5824c4126e0999049e8259c0d320e230073838821c470385020b814540a16070904a58144c046e089f06ea83654117a02990174812e4073e04a306918256c1bbe0533015a8065c0da6090b00228000a1c43070b028a8142c0a120953048d825cc1246092904c5824c4126e093f04cd824e41266098d04958249412ea091d04aa806c40d9606b9070e8256c1c3e020b06ef80424021a09ae870fc2664127e01f500f781bf402a609a504d081eda1c3b0385020b8133407420dc1026280fdc0a6e06f5043d80834136201ef034f81304121a0395011a4386e09d604dd026d813841b7604ed06dc8202411720df90273813bc01d60e0702578385401ce00e1070c812e4026e01390708808dc1c26079503cb8172c0bbe02e1017443866000e06d10273803640d6204e906f18011c008a004303568128c0df60e17011b822f4098203dd044f832fc0ac90e17838281c241296094104b481c2c0b2e0e0d02d981fbc124602b304948262c1262093704cc8269408ba0325019480be21c2b04eb026e8136c09c20dbb06dc837e409ce00d9027682024117204ef00758381c01de01b1035881c140e12094b04a0825a40e1604af07058383c09720137009c83844046e0e1303ca81e5c0b9605df017080ba21c27023703f78105c070a0d9501ca8159407b90e1182a18165c0b8605c503f7820b410d2038501ca808c4046a08108707c001c0da20de30700807dc008e093700f780114126204c103568128c13160929049183834046e08bc8706c150c0b2e094f04b9825821c1706a3000381b44036206b907048378c006e010904d7826dc03de00450025438260d7201b1038581c2403ee00bd0023826e403ea01ef005a802dc008a06e9037e801640d5e003904e94381e0e0a070904a58250412d2093f04cd806c40d62070b0257817ec0a62056302ed826540ac2061303f7824c4129e00d904c5824641252097104918248412e6092704c4824bc1326099907018039c01c2096104c78357c1c0a0139034780ba410750e05800381b441bc6004700228010c094606fb045e82694098203d704d4832fa1c07056302b08253c0bb605310257837fc12c20d5f0700804e40d1e0869017480b6c05b202b50147820421c030999049f8378c1bf601f7035e807d403de09a1037e81edc13490dff83518001c0da206b906fd80424135e09b904db807bc006e00450025437f6036e090e86fdc1a8c0da20de300fb8045413720d710087437e609d604dd026d813841b7608b906dc836f41b9e0df3030b8181c0a7205e7034681b44000e0129035181fbc1a1a002f00ca804541bee069306fa806021bef068d0351813341b8204c501fb822440d290df586ef81a4a1be704db0270813ac09ba0dbb045c836f41be2018a86f8c13ac09ba04db0270836ec11720dbd06e781c140e12094b04a0825a41b720ded02a9817440bd2051d030881fbc0da20def0073803840b42060f06ea80acc05320d2286f7c15440aa6070b02e8824fc09d604e106dd8202409de04ed00758266c1272093304c6824ac12fa0973048d82544129e091904b8825ec1252098b0498824dc01de051d0351804a403620dcf045c8345c1ad201f7043a800c40b42001106918242c0569) (ReplayFast.packedGroup 3 0xe530255801640a92054b04bc8246c12a2090d0392808d4121602d7000080034095a02b3001b817cc0196008b006a800fc01910e57835c820240d52009f005b8080403ea01ef037e8130402960153072a815941352094f048c825c41242092704c4824bc126a099704cf826ac0f6d0e5581c28105c102a04ed027781e3c073e03cb01f780e54073607d1011a814140f590e53836681ae409de04ed0075803bc0d4601b1038581c241c9a005907288133402720ddf01058066c032a09b500fa807bc016e002f037481bf40d5e000104e943946036206a3027681ae40d9a0e4d038d81c44070a0417040a8393c0f72072702b481eb407420dc101cd80fdc0982056d00f781bd410f6020c8727c1a8c09da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x95904b3824f41332093704988262c12520923048f824741cb60957007d80164002600b504d64396e0d9a06b90273813a40002000d001b80154017a00770029802dc0d4e009b004b801d21cb306cd035c812bc0e0a070904a58250412d2093f0404813bc09da00eb04cd824e41266098d04958249401de08b90351806c40e1607ef020b8395c1c9a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4e10275813741b7608b9040a836f409ce04e90277813b401d600ef040481a8c0e0a070904a58250412d201b1038381ae4114e06cd0723839640e52072b039681fb40a8a) (ReplayFast.packedGroup 0 0x1cbb))))))
def a8 : List (Nat × Nat) := [(1786,0xb803f81e00c004001f80dc0670280124080030), (1788,0x1b407f03c81cc0e406683201800be05b02bc15809c04802000ce04001c00dc060028), (1790,0x3b585e01f008003b01a00b0038), (1792,0xe086b107f035019009004001fc0ec06e02a014009204501f00e006e0300168074028011), (1798,0x179018009e020008803c012), (1801,0x3c81cc0e406a034019e0cd06002bc14409f042018009c040), (1807,0x3821ac42fc0fe06a02000fe076037015007c01f), (1817,0x3f81e40e607203341900c005f02d815e0ac04e024010007f037019c09c04001c00dc060028), (1818,0x2d8120076024811407c03801b80c005a02600e8058028011), (1819,0x1e40ee073039019c0c005f02bc108070027010005001e), (1820,0x16f01dc0cf06002f815e09e04201c008002800f004800c004), (1821,0x32012006802c014009204601800b403a011), (1822,0xfe07903981800be05b02b013808002000c005001c), (1825,0x3660c004e010006e01c), (1826,0x7f03c81cc0e4066830017c0b604e024010007f037019c09204001f00e006e03001680a0038011), (1827,0x70407f035019c0c005b027810808003f81b80ce054027010007c03801b808003e004), (1830,0x39816c076037019c09204501f00e006e0260100058028008), (1834,0x1c507583981c20de067833416a0af04e818009c035), (1835,0x1c1038a0fe075839819e0cd06002d816a0af051027410007f03b01b80a804e02000f807003701a808803e015), (1837,0x6d416c0ac04f02400ec03e01c00dc06002d00f8044016008), (1838,0xce03f81e40e607203341800be05b02bc15809d04802000fe06e033813809204001f00e006e03001680a003e011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20104a78387c1232093704b8824c412fe098b049443b061c8a04d907568087409d60eb5075e8219409ca04e3044581e640eba008f03f783acc055a0ebf03c283a741a36076301e780b1404cd0ebf82d2816cc103d0ebd840483aec0e5a05db02cb83a721d7704ef0276803ac01de08b90404820540d460eb703c283ae4046e0e9d073643ae60fde02ad0257806c40bf60563073180b8c1abe0635074a80b84098204ab00f783a5c04010eb7838581c140e12094b04a0825a4127e08090277813b401d6099b049c824cc131a092b0492825d40fde00ef045c806c40e0e05c107578105c0d7e06bb073243ad6095e01b10383813ac0d7206cd07588219409ca04e3044581e64011e07ef066f80ab41d660385020b80ff409a601f50100802d4095602df0171817b40be6081e8759c18d40cce081e8758c1ae4095e070503848252c1282096900d881c1c09de04ed0404822e4114e00ef00758391c1d5e079503cb8172c05c60817016f810521d5f04af03f78337c055a0385020b80ff409a601f50100802d4095602df016b80b8c0462023502a5820421d5b06a3038281c241296094104b4806c409ba04eb0270836ec09de04ed040a82024117200ef007583a2402520e8b075183a941d5605d28755c06c41d4a055702aa8253c123205a3049f8266c1272093304c6824ac13020129035181c2c1d060973048d825c412a2097f04948262c12620937075481c441cea00010008800d403ee011506b843aa60b4607850094803dc0d4601b10750805a402d6062f031883a9c03de02010103802d4023606bb024c824341af10ea782ab81304028e062d01d7827f409150ea5802b8364a1d4706a302758137409c20dbb0744804a41d1600f70277813b401d600ef045c82024102a01b103848252c0e0e0705074d81ca40e56072d03f6815140b2e095903c28259c127a0999049b824c41316092904918247c123a0e9f07508016412ae00010008800d403ee0195008a807bc10c2089102608051c0bbe05e302ee80ebc13fa048a8750c271c13820113005a81b121d3f05cb03ca81e4c098a016904038177c05d10e9d83c2808dc113e0275045e81da4049a07bc874dc1a8c09d604dd0270836ec1d1201290745803dc11720809040a812dc03620e9303c283a640eb607590736809e40932023702608046c03de0206874cc12bc0d4604eb026e813841b7601290745803dc09de04ed0075803bc0362070b038481c1c0e0a0d5f07418373c09d204e7074a8130403de01fd010080814040e020b01078046c023a0e97000b800440e220113043081b140dd200b703578022c013600a1004b8272c139e09d3046881c040df200730264805ec09aa01da874bc357c1d2a0785005a833fc094206bb0045809f4049a0249012581ef4102205f303e681cf4051e0212874ac1e1404ea08bd03b28092410210e93838581c140e12094b04a0825a4127e04eb026e813841b7608090277813b401d6099b049c824cc131a092b0492825d40fde06a30744804a41d1600ef045c820540362059d02a1815041c1a09630491825441252098b0498824dc1332093d04b381a641d1a04e902738141c1d2200590388824340e4a090b000080044006a01f7008a835c21d23070b02a0838341246092904c5824c4126e09990094803dc0d46093f00d883a3c016a085b035d81af4121a09a1039281edc121609a5000080044029a002f008d8047a1d1f070b02a0838341246092904c5824c4126e054303848252c04020dab00f7805a402d604c100a38256c0b8e05c303c780ebc13fa048a8746c373c1a2e0e6700fb8242c00020011001a43a2e0d7208a7036680554003608808744c1c140e12094b04a0825a4127e04eb026e813841b7608090277813b401d6099b049c824cc131a092b0077822e40d4601b10383839c41ce604e90273839e41d0a0729039581cb40fda054502e98256400ae0967049e82664126e093104c5824a41246091f048e83a1c00fa00c100438216c016a0037035d8000412ad0e8780078005412ad0e85838281c241296094104b4824fc1336093904998263412560925038581fbc12ea0e7d03c283a041d06075b03ac839b404f2023e8741c1e14113e08bb013b839ac04910e8183c2806c40e1605630315826540ac2005704988262c1252092304b98246c12a20e7f067f8022c011a066701998092c10410e7f81008030403de007d026081264002a0275048681d921cfb093f04cd824e4126601b103858168c0b82054302a08383412c6005701c28248c12a2092904c5824c4126e0999073d802d40d76090d03928242c0002000f002e821c410b50e7b81008030403ea01ef00418134c0dfa04c1002d826941322025301e280f021cf304e70277813b401de06a300d88229c1cb60e77002b8155c0ba60e74873bc1b340d7206a300d881c2c0e120d970726802d40aaa020100fa807bc0dfa0153065e8124401f6001304d6439d60e160057002c8155413020973048d825441216090d0392439ce1a1a09168738c13ac09ba04e106dd822e41012081506de813a409ce0e5d073781cb40bb60597044f81e14046e0277013a809340ed207bc8737c1c140e12094b04a0825a4127e08090277813b401d6099b049c824cc131a092b0492803bc11720815035181c2c0fde09750731839a40f0a023707368227c1cd602770124439b60eb60759013e439ae113e0811013a81d921cd304170277813b401de08b90404816740a860e670408812441cca06d502e1820b41ca90e67820b812bc056a0231016d80b5c05310e6582a08150c12c609510351824341c7207250266804e412160ddf000080654005d0e6383b081c140e12094b04a0825a4127e099b00d881c2c0bf6056304ca815840b82079d04a7824c40f0a0d5f048c8262c12e2092904908248c124e097304c48246c125e095104c98397c1cc200b506d5805a40d1e0e37043443986094206bb035e809d4121a09a1039e80a3c042607cc872fc12ac00b2071b048681cf40eca0783010981f2c0f5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe87003e807fc0182008700fa807bc016a085b001b81bf40d7606bd00008274a1d9f070503848252c12820969049f8266c1272093304c6824ac124a070b03f7825d41cfa0785076681d6c0eb205630736809e4047d0ecd83c2806c40e160e83031581584132a005704988262c1252092304b98246c12a20e7f005a8216c0d76090d03928242c0002000f002e821c21d9701b1027583b1c1d92086502728138c1116008f030c8188c103d0ec980d883b1c0aae05d30351813bc09da0809045c803bc01d60ec48763c015c1b2d0ec5849f8266c1272093304c6824ac0d9a01b1038583b0c00ae0e7502aa80004001a094f001b8246403ee0971070f825fc126e092904988262a1d8706b906cb802d40aaa) (ReplayFast.packedGroup 2 0x3b560f0a021d044f83a0c0ebe0ed301378099c04960339031943b4e0f0a04bf01e580f140f7a0769013a809e40932024b0670819a21da306a300d881c241296070b038381c1409de04ed0404822e401de00eb076781ca40e56072d03f6815140ba60959002b8259c127a0999049b824c41316092904918247c123a))))
def a9 : List (Nat × Nat) := [(1839,0x15501cc0ce06402e01520a004f825011c08403380dc04e004), (1840,0x36e1ac4aa80d405f02bc1520a004f823810805401b807802e004), (1841,0x3f81e40e6072035019c0c806002f816c0b5057828813a08404001fc0dc06702a013809204502000f80700370140078010004), (1842,0xb780ee067830017c0af04f0240108080037019c09204001800b405002000f004400c004), (1843,0x1d60cf05f02bc15208b), (1845,0x79035019e0be051028013e092047022810801e), (1846,0x17c0a004f824c11c01e), (1849,0x1c50e006d03581a80ce019c09c049), (1850,0x307030015c0a204902100ce04001b809c014004), (1853,0x70436d9980c6a13707f03341940c0057027410007f03b01b808003e01800bc05a026), (1855,0x155026e0fe05f02b814009f04202000fe07603700f806002f0130078022004), (1856,0x1ac81fc0e607203381800be05b02d415c0a204f827410808003f81b80ce04e02000f806e0350180078022004), (1857,0x1e40d406782f814409f04e824810801e), (1859,0xb28092045021810802f009004401e004), (1866,0xde05f028813e09d049023810801e), (1867,0x13607903501800be05b02bc14409f04e824810807602000f807003701a80a004c01e), (1870,0xf206a033c17c0af04f827412401e), (1871,0x6002bc1460690338124080028), (1872,0x3981900b603b01b80d0067028012408c03e01c00dc04c008), (1874,0xb605702400ec06e033813c09203e01b80c005e011), (1876,0x2aa03f81e40e606703341900c005f02d815c09d04202000fe06e033813c09204001f00e006e02e0130078022004), (1877,0x1c101fc0f2073035019a0c806002f816c0ae051027412008404001fc0dc06702a013c09204001f00e006e0300168078022004), (1878,0x19c07f03c81cc0e4066830017c0b6056027412008003f81b80ce04902000f807003701800b4050011), (1879,0x7f03c81cc0e406783341800be05b02bc15a0a204202000fe07603701a808003e01c00dc050016), (1880,0x1c50ce03f81e40e607203341800be05b02bc15a08003f81b80ce04e024810007c03801b80a004001f), (1881,0x6cc19c0c00270100074034), (1882,0x19c07f03c81cc0e4066830017c0b605782b410007f037019c09c04902000f807003701680a003e011), (1887,0x6cc18009e02000e806801e), (1888,0xfe07903981c80cd06002f816c0af04802000fe06e033813809204001f00e006e03001680a0038011), (1889,0xe080fe06a030016c0ae051024810007f03b01b80a804001f00e006e030013008803e011), (1891,0x5b02b80ec06e03380f807003701800bc03e011), (1893,0xe0819c07f03341800b605702b412008003f81b80ce04902000f807003701800b403e011), (1896,0x38a0fe07903981c80cd06002f816c0ae04e824010007f037019c09c04902000f807003701800b403c011), (1897,0x1e40de06e835019a0c005f027c13a092048020009204001d00c003c011), (1898,0xf206a033c19a0c005f02b414409f04e824812008002481000740340180078038011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70b049f803ac133609390499826341256092504ba803bc09fe02ad0257806c41db20129007b83b6c1abe0e950260807bc03ee020101018081c0416011b008e8005c00220edd025581c4405c20861017180b940bfd0edd86af81e140e160709074b802d41a6a0cff0355812840d7a006d0033813d4139a09d3013e802440e02070301258030a1db702ad0257804a40d4601b10385816740a820e0d04b180b8c124609510494835a4131602df04988103c126e05c500b48377c0416019f06b843b660d9a0155043a807bc03ed0ed78722813641d5a021d038281c241296094104b4813ac1d820ecb07688219409ca04e3044581e640eba008f075983afc0f0a0ed503b180f3c04de0267012580ce40c65) (ReplayFast.packedGroup 2 0x1dcf01ef0103808240236011d024c812d41dc50ee5827d81d741abe0e950260807bc040e0209008e812d41dc604f503d343b8e095e021d025b80e24071a04bf01e58204c077205fd033480bac10750ee180d883b64043a04ef027682054101208b9027f83b7c0f72075b03dd81d5c0eb2054303c2809bc04f203cb026080f9a1dbf))
def a10 : List (Nat × Nat) := [(1899,0x7f03c81cc0e4066830017c0b604802000fe06e033813809204001f00e006e03001680a0038011), (1900,0x7f024010007f03b01b809e04901f00c003e011), (1901,0xe085bc07f03ac1a80c806002f816c0af056827812408404001fc0dc06702a013c09204001f00e006e0300140078022004), (1904,0x7040e283f81e40eb066830017c0b605782b414409d04802000fe06e033813c09204001f00e006e03001680a0038011), (1906,0x3f81d80eb072035019a0c806002f81660af056828813e09d048021010007f03b01b80a004f023010007c03a01980b405001e), (1907,0xfe07603ac19c0cd06403101800be05782b413a09004001fc0ec06e02f014009e04602000f8074028)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s11 := by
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
  exact h11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newAll : ∀ j : Fin 191, wantedMask j.val=get4 s11 (outRef j.val/2) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have ne : wantedMask i=get4 s11 (outRef i/2) := newAll ⟨i,hi⟩
  rw [ne]
  exact good _
