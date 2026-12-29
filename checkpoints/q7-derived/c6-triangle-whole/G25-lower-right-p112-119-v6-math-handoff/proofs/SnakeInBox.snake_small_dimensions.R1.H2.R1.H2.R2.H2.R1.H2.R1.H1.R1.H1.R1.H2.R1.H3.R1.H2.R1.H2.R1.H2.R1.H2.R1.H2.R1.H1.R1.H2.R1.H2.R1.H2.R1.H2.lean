import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x314cc2a32c4cb232e0be542751f84b549ad3c6c9b81eb8de618b8eed1838fde1874ecd42086223b60fc33cd8f370af818117a895c165cadd16e49142f2c5ca24c0ab71f8c2b327602b127501781fb81751f885e910dc16010a41570a3c34a0d102870a10281091423808c8231053814b else (if page < 2 then 0x873a19f3fccff2553cffd5534f023c2d4ee3c20f0753ad6fc890622a88621db86e219e86a55452c0cb0259ad540260c99053916445384640536064354e22298674415113044f0d8836151e035f51c82cc54014f8094c25251b4250518818b0628187524c10888021f1875e1b586690d6 else 0x632d99f667599c65758b262c541d5079425508142750aa27989e227689b2256891222e889221c884a20887e21df86f21a24e4a27588b620787de1d086ed67d4bb52f859c52fc59cd71a89d226a88b220687da1ba481920e592d2054835210593570289a6253893e22b886620f88161f5)) else (if page < 4 then 0x46d91c746f51b746e1c3e7879ded79bde7179a19cf6739e726735e6d672de6a6729e3f658dde56581db977bdde26399df063958e4638dde46389c707215cf3718dc3570ddcff7341cc86705cd166f9ccc66edcca73259ba6565c316561c3970b58d170e98cf6339c3263358cc70bdc2e else (if page < 5 then 0x7481d16826dd1d826610082620f572b9cb672b606b72b206972d20e581a2061822da9057a95e457695e757a55e857895e5693a03280ba02d675d9d681f19d381de07665ae02b65aa02865a602363b58ec81218e980fe03e7511d4a7b31d417535ecf7509f367521ec97e352aa4add2af else 0x52953964d1d25f45650cc3d2ce1c3730ce630189e926488010d982cd096418c847a11f8486154848e156858dfe97faa14e7f2614d84421647e79f9f7eae10783e1f3e7d01f4883b1f3f7d1e0eb84edf157c5df138531eab829e0a68296145794de527969e5981c9e5881c61357651d9c))) else (if page < 9 then (if page < 7 then 0x2c7cb1e2c74a402888a2127c89f127b49ec221c87621a4868219c855215083220c482f20b480813b04df13784d0133c4cd12a44a7128c4a21244490123c48e122c47911e047611d447211c201e517d79a5e5d7925e157825dbd76a5d517275c6d70f5c0d6cb5a09674598d64f55414f0 else (if page < 8 then 0x66fd9a0666d8e863418b062d97673d28f48541d716386d4a438654a25bf56fe54189e659b48001ff9645591933b2bc0fe74b1525225ecef2476c78d372d3451e20dc64970787371524d45b116945a116736ec7780a24286053c14603fd0053d8cf513938e24388cb502d08b322cc4b30 else 0x6a05bc46f69bd96ea9bd326c5a827d64c3f1e64bc78180c976ea0ddf4909cf7535a15f79f608177dddfa813ddf984da137737e0807385ce081f9c497115c47839a04a6f520e77441ea07411f897425e9b7295e477259f327275e406fe1c16772dc107de1f217039f1a76f5c0567419c2)) else (if page < 11 then (if page < 10 then 0x57157053f5807f5719da801f5f0478f5c173134bc0663c66b0094024008801f0078018005c015004801153c55f1523915d59e167736d568b5a291ce41c0fbc3aa971d5c7c7752a908ec5b7d62711646815c4c0525df5fed56497965e3e2ac8aaa2a58a8e2a28a8229f8a2e28489f0037 else 0x6af1ac369b9a6869d97b45e758a76479d9f7a11a105edd7c45ee5e8366261085e5564e3ff0d994881beb13f59a23fa9bd66f4a08f4d2d93a4c2d2483fb5ba96700ee674f09b33c29e548ac115a60a9bc22a988ee776da836a25a805ee0032199e15c3149d8724e5a0b3f5d0d1779d325) else (if page < 12 then 0xff41bb0b5c1d51c681a144d5e9d7ea9f5d7a9590f6fb9d25748deb874a1c2a76160c10761abf67ddc507fc5fbf7499ac0648592c64a191f7779991798dce36b2dacd6b21a2583c5f717da9f6659d5cc27f5dfbe7f01c5564202095949ce773a1a6a69fe0c27c0033164ed912760d90c else 0x4c0264098c12e4661f776251f2d7cb989e62818a26051f2b7e159826261c2c625980c8344c6030e111a6e71893254caec1c5c7fc2faa09164f18a80748f91087524322d56884cc13272a10a7301140480014c9557b0d9b0c7c203080032748fd2470cf53674da43b30f1d5ef4441111)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x58555b34048aa523b4fbd3aad1cf41c52bc53415353ef9669584082638d0e35716dd0a4ca5f9d26e81860b18d7c6e898d37ab098543389764728d8148d42d537ecf2b2724f2e37f49cc1f60dfa1f54c8b3fb93597939f6f761116a63859942931ddf7e5a09d649d8d96a182604a10268 else (if page < 15 then 0x4ca99ef7699ae56b89ba46b6db9767b9b886f445592cbd6bf4d4862776a57e569ec08e16d54857539c8f69c1b8c17d062a73d49122569ba178459b56ec1a64088c0760ba91c500a008c71b1b9f0deda270a78169037c1688ae0c291791e33583035e7229cfc00b01a06b052f07609f63 else 0x30e9a6343507c243498f86ef1bb15f281cc25f440d0b3c3bc6ebc5a43d01bbf6b5962547d839165ecef932003b1081051114412b65af16b95af410413f96ba7350fd130655b17d79c9e5f50efa47d1f945d3848c5abdbde013dbdc7d6d6d36f75ae16b982248ac4d7e1c50c8c6f7c1a6)) else (if page < 17 then 0x5e98392108c5f06744b2b1ec8c841284ba32370a955a9d8b7418532e55b0cf479092dd15947c6463d1d94be591579056b16b9d5472eb4fb86ba08bb2df99c86710f5c40a9d4b7cf11c622bdc1c59258d547f849e71904b5121c8412108b2d7881c793db8e5a8285f19029c6614395b89 else (if page < 18 then 0x5bc11b405c098f6fec82e6b8dae06f9440f194dbe95d31f5415ecad35aed464310805641cd1d26eec32e4b20c43472da66671cf1c6a3da7769e537e0df00796e8dbab6e6d2a16eb88a25b6157b56343335944c391c6479a6e9da626f3cd875f4dbdb6240c8d5b41a032a145d66eb1ba0 else 0x5f7d7da695d7a85e8212564997b6637d08523f57ff5fed7600c89f6b0e25d196899d4f71887c10ea0c0d7419c5c31a0af91d0c5f510399c93335dae379c7b33c550fe18ad87f00052ac32160df320538b2ed8bb34c4cc7f4901e37769dd9e64bcc5118f931a507146f43a1ae90b91bd0))) else (if page < 22 then (if page < 20 then 0x4f15b952194b0923bc8834168fa75a39db05f21b916e4d5d64140e314734bbb6ee1bb72a9d7dd5631b925f3e13c6e50659607d7b55e9d8012ec9efb6e68bb1622d93d5f658895f31ddd60297fc5ff57de6f01bbe6955bc76f2194082e97ed62319d95f6d7cb342cd0c2c2cb0a82edede else (if page < 21 then 0xe75b8f6b717f95ef17e860152a75fe1bcd6f280505fe953364f980260ad8885fad7ef55c529e55f17c95f497d05f397cd498180601f91b53a9980055c9bc96ee97be5fb97ea5ff98096021574601deb239218042cfcb9e6960ce36b75ade6959adf1568a292a3c82227f483f5628a94 else 0x5fb157056390896f557aa6045f4641f0bce17c606a4a689b7251957d17cc08001acbcc5eb91b901ddb8d00e1b90195597418cdad96f05b8b6b604ba5cf84ff58e97a267818f45ec5e4c434006952c081e6b5c64f195c654196006c1331a2b5844c308148ccf747d81560792a04ce1bce)) else (if page < 24 then (if page < 23 then 0x6b69a655d15b8a624863265097a35e9191c69d17426f61bd730f4efd58f9b8e6229b965eb1a915ebcd835f457f33f5534d6e799df708d5d55fc54475eed1f55fc174f6ed5f026f2cbeb04391b26ec9bb66ee5bc56e619205fa5dcc1f9c39676ed2a827f89ee6e75433731dcdc5f091b3 else 0x64c8afa7771970626c92943557e77a9982972c18252b91d454895e646f316f41228c2b6e6609a6ecdbb4787065115c097a600cdcd2da170b6e9856941fc5db50e113f6f0dbad6ef5be7730113d6070bb56f190ee7ef0cd255cd9f66b919ed5e95a5443b17f26e95575508839304498fe) else (if page < 25 then 0x43657d844844fc143cc54333208e6b39eff50a036712e03d3310510843c10e143b451f514931c776541601c934f821122a604d5a901e8cca4c5d1143bf046c64753494d414de439dd751f1535d0020c49170c5d800e44a44361321489cb064ad05e015f44fb6f810fb3ba5e4f069d817 else 0x8af591450dd473808145644ecde95f0545344f10cf132cc6f30f99a3515046f5ef4cb7028c79f12944774398caf)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8b522d48b504a65fc22d48b522d48b510ee8b522d45fada6a71ddf2b8b51d3711ae2d483662d48b522d448ce2d48b517a446e5ade82622d44d60f224d5c5bd5eb91d48b522d4519d15e51214407bc11fa5f75ef18b518c670944f93fa86233e014414e24000158544a02a063d50dd449 else (if page < 2 then 0x82dda838b506657cb18a07ca8c3138819094361a667f29fcb31f62d48b50ee918ed95066522d445ee2d48b518008b5189b8b522d48b50c231ef62d452262d467b97ec5f7c67f11660b874f58b17d94fdd3c05e0647e62d4020c4fb11ba0f063217b066881168b522d484090e58b522d4 else 0x83757c48b517b7606dd5f7f65bd631299b68b51ebe17aa2d48b51d638b51c742ec22d48b522d48b522d43fc189a65399488b517e98b522d48b522d48b522d48b518985f9e2d48b522d45f822d48b522d48b522d45f79ba98b5182925457f88b522d484698146055d3c31497ee7cbce21)) else (if page < 4 then 0x8b522d48b51e768b517d85629cce74697ed730cf27566e2d48b51a855671c494aae2d4707d7b65b352b002397e371522d48b50c4d8b51c4b22b85dc8b522d48b50c4f7134d7d6bc62d4129e2d48b50c3b8b522d48b5165e6f9207132451958b522d48b504fa8b5119d71722d47349a79 else (if page < 5 then 0x6e862d48b50826280884084d216a52562d456648b92df4ba28b508db8b50a952a4e2d44f516b5713086441acf6641910352cb8fb18b5169c8b522d48b522d48b522d42a117d770edc4a7220ece8b522d48b522d457962d44165d5938f11df7589c5255f8c598b50cf524462d479e62d4 else 0x122a2d46d94e4e8b522d48b522d48b522d48b522d45afa2d48b516c88b522d48b522d45fa22d46078bad5b80b9d013cb2a84ccfc18b51a6c3395b216c89b09684a2d4827dcf369a5b348b51b2f6d3a2d48b522d48b51b258b51b668b522d46d922d48b51a1428a62d48b522d42a3a2d4))) else (if page < 9 then (if page < 7 then 0x8b522d48b517ce8b522d48b522d48b522d48b522d45b1e2d48b522d48b522d460062d48b522d48b522d48b522d48b522d48b522d48b522d45ff62d48b522d48b522d48b522d48b522d4605a2d48b522d460a18278b522d48b51583609a2d47af62d45b0a2d48b522d48b521698b522d4 else (if page < 8 then 0x8b500798b522d44ab507c8b522d45f897e149b22d4608407e739d1da3aa80565b2e2d48b522d48b522d460622d48b522d48b522d48b522d48b51c7556062d48b51d588b522d45b25d5e8b522d48b522d48b522d47f322d47ab16cc310a2d48b522d48b522d48b522d48b522d48b522d4 else 0x7091c5070988fb605d7c58b522d4604a2d4607d2c48b522d46e15fd8603975a7f5e2d47fea2d48b51fce8b50bb901418118b522d48b522d447262d4550a2d46ca0653653db3e2ec583a625e2d48b517fe600a2d48b522d48b522d48b515804aa95948b517da5f9a2d45f922d46a762d4)) else (if page < 11 then (if page < 10 then 0x5eedc825d362d48b5174f8b51c788b5189979fd7ca8b51e1760115e47cb46547f3e2d456617b25f952c752fca0367d89ee78360db5ee59841f944b88b522d48b50be95fe84c98b522d48b522d446e18038b522d48b522d48b522d48b522d48b522d48b522d48b522d4601d8a170de2d4 else 0x6a297526f5157f7eca2d45ece2d4709d8108b517bd8b51c5d8b51e0a690a2d45ef97b18b522d48b5159d8b517c06a997fb6bde2d48b51b158b522d42f299055f2daf98b522d48b522d48b51af48b517ff8b522d48b522d48b522d400e22d401de2d402022d420720ef83ae2d48b522d4) else (if page < 12 then 0x8b522d48b522d48b522d48b522d48b522d48b522d47bb9fd130a9c728b522d48b51e0b8b522d478322d48b5056d6070b675c69d1615990888b505d78b522d4518df448b522d4756df292ee1fb38b510f35609b4a68197b569910f28b5180674262d48b515848b5143104519138b51aff else 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4 else (if page < 15 then 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4 else 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4)) else (if page < 17 then 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4 else (if page < 18 then 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4 else 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4))) else (if page < 22 then (if page < 20 then 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4 else (if page < 21 then 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4 else 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4)) else (if page < 24 then (if page < 23 then 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4 else 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4) else (if page < 25 then 0x8b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4 else 0x22d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d48b522d4)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x50018008002080f807803801050018008002080f00700300104101e80c40430407e031010c101f80f4043fc08203f00fff02080fc05ffc08203f01bff02080fc0773a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c80353605b00f8070037019009802d3605b01d807c03801b80c804dc4082031008f102080c405304062029008f102080c405b0406202d008c101880b4053c4082031017c101880bc0230406202f014c101880bc05bb406202d015eb01d80b4057d80b405600bce029013801f08104042011c2041010806608084032011c204101080760808403a0118202100e80670810404201f8202100f80460808403e0198202100f8076100f806c02f6c07601b005db01d807c0376c03e01b005db01d80740375c06e017003d701b807c02fb807c02e007ae03700c805e080c40420119e02f00f803e780bc01e0079e02f008803e7804401e0079e011007802e680b402200db403a011006cd01680340176807401a00b9a011006802e480a403200992029008802648064022009a4032011004c9014802400f48064012007,0xcf30c8f0c2b0bfd0bcf0ba10b730b450b170ae90a850a2109bd095908f508c70899086b083d080f07e107b307850757072906fb06cd06a006720644061605e805ba058c055e0530050204d404a60479044b041d03ef03c1039303650338030a02dc02ae02800252022401f601c8019b016d0140011200e400b60088005b002d0000) else (if page < 2 then (0x5c423b71088fd036813405bc40da04d016fd03881b409bc40da06b016f103681ac09be40d2049014f903881a4053e40e2069024f9034819c053c40d2067014f1034819c093e40e2069033d84293610a0d8426f6108fd8423361088d7422ff40c205d026fd02e816c03b840ba05b00efd03081740b7840ba05b026f902c8124033e40c205900cf90308164093e40c205902be102c815c0934409e049008f1028813c0934409e04d008f1028813c09b4f0a0d3c2234e03701780a004f025011801d9e04f023803f3c09e04b007ed026811401b7409a045006ed02e813408b34096045006ed026812c08bac09e04b005eb02d813c097ac09e04d025e9024811401364092045004e902c812408b2408e045004e9024811c08b9c09e047003d7027811c00f3c092047003e7027812408f8a04902280168212da084a68211fa0846682111a0030010004101f00f0070030,0xa6f0a590a430a1509e709b9098b095d092f090108d308a508770849081b080507ef07d907c307ad079707810753072506f706c9069b066d063f061105e305b505870559052b04fd04e704d1046d043e040f03e103b303850357032902fb02cd029f02710243021501e701b9018b015d012f010100d200bc00a60090007a00640000) else (0x13e09904b821f3415a08d045e6827411a08bad04e8234117920a904c822724132089043d48264112087810388184083020790308106040f2071020c081fc0c20418103f81c40830207f03c8106fe17dbf85e6fe171bf8586fe14fbf8526fe141bf84eefe137bf84befe12dbf84a6fe11fbf8466fe111fe07b03b80fefa171be8506fa12dbe84a6fa11dbe8467e81ec0da05dfe07b02d80eff81ec0d603bfe07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc8506f212dbc84a6f2119fe07702b80dff81dc0ce037fe077033815fc81dc0ae037f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88536e2141b884dee212fb884b6e2129,0x845081607e707b80789075a072b06fc06cd069e066f0640061105e205cc05b605a0058a0574055e05480532051c050604f004da04c404ae0498046a0454043e0428041203fc03e603b8038a035c032e030002d202a4028e02780262024c0236022001f201c401960168013a010c00de00b0009a0084006e00580042002c00160000))) else (if page < 4 then (0x5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806d7e0b7053825ec415e0ad054df82c415e0a7bf05882bc1577e0bb05782aec415e0ad055f582ec15608beb05782ac117d60bb05782aeec15e0ab045f582ec15a0abbb05682ac117d60af05682aebc15a0ab045f883a41620a9b1054829c113720b1054829ea414e0a5044d882a414e0a5bf05b82bc14f620af054829f9c15e0a7043f382dc15e0a7b7057829c10fce0a9053821edc1520a7043f382bc1520a7af054829c10fc20a104e82678414209f04cf0828413e09da104f82741337e09f04d825efc14209f04bf0837414209dbf05d827c1374209f04e826f6c17609b045ed82ec13e09bdb04f826c117b60bb04e826eec13a09b045ed827c13a09bbb04f82741373e09d04d822ee4132097044ec8284132097a104c825c1137e0b704f825e8413e09904beb82dc12e087d705b827c12fae09f04b821edc13e097043eb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c132097,0xc830c2d0bd70b810b2b0ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x1fa0e106e8277841ba0cd04efe83841ba0cdfd06e836c13bfa0dd06d8337f41c20dd06df083741b60cd8083e41c20d9f906c8324133f20e106c8267841b20c904cfc83841b20c9d906b8324133f20d906b8327841b20d704cfc83841b20d7e106c835c193c20d10678327841a20cf066f703781a00cf065031811dde0df067813fbc19e0c7027e7832c11e04fef067832c09fde0d1067813f7c1a20cf027e8833c18e04fd1067832c09fba0cd0628237b41ba0cd062f683341960c5dd066832c18bd60cf065822f6c19e0cb045f5836c19e0cbcf066832c117d60cf066832f6c19e0cd065ec832418a089e906c832418ba20c90628227641a20c9062e4831c18a089e9064831c18bce0cf063821f5c19e0c7043f3835c19e0c7cf064831c10fce0cf064831f5c19e0c9063ff82fc15e09fff05f82dc13ffe0bf05b82befc16e0af04fff82fc17609fff05f82ec15f7e0bb057827ffc17e0bb05bdf82ec16e09fbf05d82dc15ffe0fb05f82eef81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403a,0xc5d0c2e0bff0bd00ba10b720b430b140ae40ab50a860a570a2809f909ca099b096c093d090e08df0889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000) else (0x63811efc07f7a03db901cd880c6bc05f5602ba7013d28096840433e01f9b00dcc80665c02f1a00d8b005c480261c00f0107c83c41c30107e83c41c30107e83e41c30107e83e41e30107f83f41c30107f83f41e30107f83f41f3fe0fb07b82fe020ff07b82fe020fd07a83b7f41f60ed05efe83ec1ea0ed8083f41f60dd8083fc1fa0fbfb075836c177fa0fb06d82eff41f60eb05dff83f41f60dbf907b83a41b3ee0e706b82dffc1ee0d705bff83dc1ce0b7ff07b839c1aff20f706b82dfe41ee0e705bfc83dc1ce0d7ff07c83dc1cf0107883a41630107883b4163e20ed07482c6020fd07883b7f41da0cd056fe83c41da0cdfd07683ac19be20ed0758337f41e20ed075fc83a41920a9f10748324153f20f107482a7e41d20e7054fc83a41ce0c9f1074839c153e20e90738327e41e20e9073f083641a20a18083841ba0a1,0x9fb09e609d109bc09a70992097d09680953093e0929091408ff08ea08d508c008ab089608810851082107f107c1079107610731070206d206a206730644061405e405b505860557052804f904ca049b046c043d040e03df03b003810351032102f202c2029302640235020601d701a80179014a011b00ec00bd008e005f00300000)))) else (if page < 9 then (if page < 7 then (0x5d02a013c03a014007ad815009e01b00a003d5c0a804f00b805001eba05b027007403600e5b02b01380360160072b815809c01700b00397409e04e00e803c01cb604f027006c01e00e56027813802c00f0072a013c09c0140078039740b604c00e806c018b6057026006c02e00c5d02b013003a0160062d815809801b00b00315c0ac04c00b8058018ba054026007402800c5b02a01300360140062e813c09801d00780316c09e04c00d803c018ac04f026005801e00c54027813002800f00627813809800f0070031740ae04800e805c010ba056024007402c0085702b012002e0160042e815009001d00a00215c0a804800b8050010ac05402400580280085d027812003a00f0042b813c09001700780215809e04800b003c010a804f024005001e0085d027012003a00e0042b813809001700700215809c04800b0038010a804e024005001c0084f027012001e00e0042e813009001d00600215c09804800b8030010ac04c024005801800854026012002800c00427813009000f0060021380980480070030010e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f681b7ac0d7d2069e7033f08187740bbb605bd902ceb815f3409b92049,0xdff0db60d6d0d240cdb0c920c490c000bb70b6e0b250adc0a930a4a0a0109b8096f092608dd0894084b080207b90770072706de0695064c060305ba0571052804df0496044d040403bb0372032902e00297024e020501bc01a60190017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x15609b045e582341173608d045e3829c10f4e097043cb822410f16087fa07903afb03580af681ac057b40d604bf606d035f7033809fb819c08fa40ce027d2067023f7034819f5819fd816c097740b601bf605d02df702b805ec815c02fdc0b2057b6057fa04101ec101e8076080f405b0407a03bf204101cc101c8066080e405304072037ea015ea025ea03df402be8097a80e7900af2025f4073d4067e80cf9019f6037019da029012f40320159600d005d600d005c7004801fc0120078a025002dd02d815c03a01b00bae816c0ac01d00d8059740ae05600e805c02cba05b02a00740360145d02b015003a01600a2d81580a801b00b0051740b604f00e806c01eb6057027806c02e00f5d02b013c03a016007ad815809e01b00b003d5c0ac04f00b805801e,0x92d090b08e908c708a508830861084c082b080a07e907c807a70786076507440723070206ee06cd06ac068b066a06490628061405f305d205b10590056f054e052d050c04f804e404d004bd04aa049604830470045d044904360423040303e303c403a3038303620344032302da0291024801ff01b6016d012400db009200490000) else (0x7702ec1600af053023bfc1f20f607903841be0b80497c83c81c20da06c824bf41e40e106e8358125fe0f206f835013e092ff079037c1a80cf0494e80f403e01e00ec05401aee05f02c015e0a60474001f20f407383841920b8a0030010004101f00c00416104001e40ec058010006402d6004001840b804f026808003fc50668326c008003081780b805001079037c1a80cf04f824a5c06e01f00c005e02a0135e00f207603a01c40b0038fd070835c19e0c904f82778a04d024fe83e41ebf60eb055f683ac197ce0c7053fb839c14fee0e7063f7839c14fee0e9073f5839f6c19609bfb06d832f7c1b609bdd06d826f741b60cbf706b825f5c18e097d906b825fdc1b20d7d906b831fc81b40d606a024b6c1affa0bd04efe82f415b7a0ad04efe82f41777a0bb04ede82ec15bf20b904cfc82e4153720a904cfc82e416f720b704cdc82dc153e80bc05c02c8148094f504afa8296f412bea0b9f5059d98256ec16e0b3ad054829674132095cb055822f2c13608b,0xba30b5a0af70aae0a650a1c09d3097c093308dc0885082107bd079a074306fa06a3064c05f605d305b1058f056d054b0529050704e504c304ae048c046a04480426040403e203c0039e037c035a031e030902e702c502a30281025f023d021b01f901d701b5019301710128011300fe00e900d400bf00aa00880066004400220000))) else (if page < 11 then (if page < 10 then (0x1d58e06071037819009fd58e060e403c81c40d4069eac7030b803901000710370140092030016d54042013c05e00f00275638183900fe06f032013f9c18e0b805802a414955010804f00f803c009f20f107703b01a00b0f1076039c1a00cf05802a76017009f04e826412d4006002000fe04101e00dc04140060020008203c01b808003fd40da066032c1150d03901680ac0540095ec04401200500180097701100480140060025b404401200500180095d011004801400600256404401200500180092b011004801400600249c04401200500180091b011004801400600243404401200500180090901100480140060024321f983401940500254301f983400a1f90f2418c046e806ea0b805900e00651708660dc02e45a21883700b9a60c8c14802493445d06f017a4c116c1bc05ec6c5f905b00db1b17e415c02ebf45d105600b2fd17441500289320ee07601b80d926c1d806cbe8128014b5057f04e0072d415fc130018e5870307201936d1ac41a8054b005550490240024010afc555049004bab1cb41d406aaa808a0420028009dac1f0078e28338181c5060013bb583f80fddac1f807cd60689d1065fc6c5fbbf45d3bf05d1b50581b4c57ff20743ba0d372217dd54043021000c004,0xe610e150dbc0d2f0ce30c8a0c410bf50bac0b560b0d0aa90a450a0909bf0975092b08e10897084d080307b9076f072506db068f065d062c05e105af057d054c051a04e804b604840452042003e103bc039803660334030202d002840252022001e101bc019901760151012c011400fc00e400cc00b4009c0084006d0056003f0000) else (0xc0050827813809804870030014209e04e02437817c0a004f825811dbc0a004f826812c08ede05f028013e09a0476402a013009004482132015009004482181098c0a604b0238110087b805802a414c0a40447402e01600a90530293f01da0ea0720330159d80bc05802b414808cac04e024011a08a0426602b01380900468213301580900468228109e00ed07503901980acea05d02b015608a8003f41f40ec06e76b08003e81ec0ee06f01fb6d8368124057eac70303e81b40cc02d96013407803001680a8049c505b80df5c18e0b805002641296c09001b0043281760ad04e8238117d58e0617007202000e206e028012408202dff07903841be0d40497903841be0d4067824bf41f20f107703a019e0cd8003f81f40dc06c02f016c09a03ef9074038419e0c906302238a0bb01dde010007d03c81d80d0038eac70303881b40cc045016f903841be0d404f824bb817c0b0057826c117d58e0617004001c40c804f02680c0053e20cf05f02bc1540a604fce817407a01f00ec05401aeac70307201e40d4069014c001e20ee0760340153c08d633605b015c08e03e01c00dc065e20e406a034419e0c50427f83e81f20f207082f816e092b4c09c00e5a604c0063b81d00e706b833c16e0a6ed07582c015e0a60477702f81600af055023bb817c0af055029811d9809c0480234114084aa800a0030012bf03401400920470220082031016804b5883ce800c0038810407c03c01c0083c41c20de06e03601410007903b01840bc05001b807c033780b005682a814808cb802000e206e027813406002da0030010004101f00ec070030f2075039016e0a9053df010007d03a01b00b803c,0x131c12d3128a124111f811af1166111d10d4108b10420ff90fb00f670f1e0ed50e8c0e500e130dba0d880d3c0ce50cc20c790c4a0c010b740b2b0ae20a8c0a1c09c609a3094c08f308aa086107e1078b073406db06910679061505bf055c0537051204bc0473042a03e10398036602e602ce026a022101b10168010400a000570000)) else (if page < 12 then (0x4b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c00800320140044600b0038010006402c01488014006002000880300115c0a804801c40820318003f41e80eb05d82b6000fd07a03c41d60bb8003e41ec0f406482e2000fd07a037019a0adb805002741320960446e02f014009d04d0253f81800bf05b02b813d800bf05d02d815c09efe06002fc1740b60577f030017e0ba05b027bd81bc0d806b831812d0007083781b80d00504001c20de06e03601a11802c008003201600470030014209c04c0243701780a004e8250119f00c005c82d81500988083f81f80f80700302000fd07a03b01b80bcfe06002fc1740ae04f70030014209e04c0243a01700a90530290111d00b805802a414c088e805c02c01520a40447402c01520a60520223d81dc0e8073831814d940aa04d023811808bfa07703b01d60ca0557e030017a0ba0560273c01800b105602a0121e00c005882b8158090c005882b81580a80487603701a00cd0650232000f907b03d01d00d88003e41ec0f407402e2000f907b03d01b00b8f907b03d01d00d805c5f010007d03d01b00b9f40de06e036c19409aff07d03d81dc0de05f7e83e81e80ec06e02f2000fd07d03d01b80bce006c83581a80c804c5c028013209604a02225006801800a404c008bc02000f20760340163801ba0da06a0330139f80dd06d035019809cde05f027c1340960477702c015e0aa053023a000f107703b01d00d0f107703b01d00d00584b00d803001680a8019d00d8068032418c088d805c02801320960444001c20de06c0340141b00b80500264128088,0x12a7125011f911a2114b10f4109d1054100a0fc00f760f2c0ee30e9a0e510e080dbf0d760d2d0ce30c990c4f0c060bbd0b740b2a0ae00a970a4e0a0509bc0973092a08e10898084f080607bd0774072b06e20698064e060405bb0571052804df0496044c040303ba0370032602dd0294024b020201b8016f012500dc009300490000) else (0x24c03601700a004e0069500e805c02c015802a3405a01d007803600a8b015806c01e00b801aec07803b81980ac0368003f41f40ec05cdb02781300970437f03e01ee0d605b7f03e01ee0e605b5b02b81500a70437302d81500a70437302d815c0a70437202b01500a50427c03dc1cc0d605b7f03f01f60ea05d6d02e813809b0456b02d813c0970436b02d813c09804beb02d81300970436a02701300950427e03e01ea0e406a4001e40ec07403081780b005001c00830010006102f01700a004101f00c00410007883b81d00d006002b81500900184001e40e106a033c19a0c104c824b8a0f2073033415e0ab049021ac0080030817809e0490100066740ba03f816c07c03b01900763004901c008003201600a5e010007903a015c070017b001f40c204f026810403f0007e83c41dc0e80678337e41ce0d8068033c192088cf064829812c08e044021e3005801c006402c0140045b00f806d035019009802ca401a00b005002481180117804001e40ec07402c00e2b007802c81580a804800c5f810007f03d01d80dc05ebe02000fa07a03a01b00797c04001f40f407402e00f2b807c03001740b405400e5700f806002e815009801c86013003801000680280090c02600b003800d005001210048014006001200600258010006102f01600a0020b002000c205e02e01600a12c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f008003c81d00d005801c5e010007903b01d00d0038a601b00b805002681280197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c0340142e008003881b80d00500185c010007103701b00a0030,0x1482143813ee13a4135a131012d31297125b121f11e311a7116b112f10f310b7107b103f10030fc70f8b0f4f0ed20e550dd70d660d020c9e0c3a0be30b8c0b350ade0a880a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x6b106b81680a9ac41a807f02f815009f7e416c0ae01b00bac08270039604130018ba60ac0165d305400a2fd82d806d7ec15c02ec6e0ba01d65f06401234483300997e015802cdb60da02d6b106b03500ac054afe09c04c00700317441580a801600a2fd02b015002c0147c03801b60d904c4001fa0f406d82ec13b7c04001f40f407902e00f2000fd07a03841b60bbe284e80f403e01e00ec06e01a9b02d80ec03e01c00dc0640079d02e80fe06b01f00f0076032005d7e049008e000f207083781a80d0064828013a092ee06f034019e0ca04b821ffc1fa0f107703a01a00adbc02000f2074038812403340060020008203b01b80c2f007f03c81c409203700cfb039c17c0b705902a406d2802480e00600290130092f008003c81d80e804901c440092030010004401c00cb881d80dc068033811804d7103d01b80d806b02500aae207a02f01700b604a00d5fc0f406e03601ac09402abf81d80dc068033811804d7f03d01780b805b025006afe07602f01600ae04600b5840ec06e034019c08c026b081d80bc05802b811802d6003f81c40c20580278082f808003e81d00c204d016df80fe076038818409e03e8003e41e80d806482a7f41f20f607883a0171f20e106f03701a00a0be02000fa07a02e00cfa01700b0054829010f780af05682a411808bba457f05b027006c01cf6078839c19e0c90537e83d01e20e106682eff41e20ee074038419bce0b805802a4148088b705802a4148099043f702f815e0aa054823a3403a00f007003600abd01f00f606a02d00ea5406a01d00b805600a,0x120b11d9118d114e1129110410df10ba10951070104b102610010fdc0fb70f780f390efa0ebb0e7f0e350dde0d940d300ccc0c5b0c360bb80b620b0c0ab50a5e0a0709b1095a090308ac085507fe07a7075006f906a2064b05f4059d054604ef0498044e040503bc0372032902e00294024b020201b90170012700de0094004a0000) else (if page < 15 then (0xbe01f40f40740360184079e40e106b02ec14009d0490233e41ce0b705802a4149c405782a8152092048c001f20f2070837019e0a00490247c81c20dd06b02741250007c83c81c20cd05c02641240918003e41e40e106803341700a004c824bc81ac0cd05d828013a0920467c83c81b40d405b82801320940497903841ba0d6066824abf0240021ab83880ee053024809c02e016007b5883800c17e04001fc0ce05702780fae008003881b80ce0490180047341780b005682a8149f20e706402c01520a404c0240109dc0bb05802bc15a09f0475540a7044010806e02f013c09a0450180080022004aa8110027812406002000e8047c81c20de06b033c1920c50500274132092022fd03781b80db06502ec13ff20c905802a4148099de05d82dc13e09a04c823be41e40bb05b827c13a0990494b00d804d01e00c005a024008dc010007f03881ac09a030008f0833c1760af04f8277000fe071037014009204502080c004001d00cd8010007f030815c0a002000cf903841b80d806a034013e09d0497602ec1600ad05502a6ec15a0a004e82501170007c83c81c20dc068033c140092f2070835017c0bb04f827412408eaa8049008802801355009e0110078012aa04400a004f02280c00400110067b02ec1700b7053027c06da807402e0158048014006002554088013c09a04501800a40400110026d83341760a004e8267e41e40da06c826412510027812406002000c804401de20eb06e033c19a08c88014009e030016808002200b88013c092030010004400f1002800c004001100700162005002780c0052020008801fb51c0e800c003f81040780380180082c008003f81840ae0490100047e41e20ee06802dc15e0a9d6205a02b0152f808003e81d009a04501e0037841bc0dc0678324140099fe07e03c01c20de06783341800a004ed601b008803c01700500180091002780c00400110060022000e106f03601a00c004f02601217c04001fc0fa06c02e00eff41c20de06c0340141fa0f907b03841b00b8,0x171416bd165a161115c71556150d149c141e13bb134b130212dd126a124511ee118a114110d1107b0fd40f6e0ed70e810e380de20d7f0d1b0cb70c6e0bd70b730b030aba0a710a00099009510912089f084907e70767071e06d50671062805c4056d051604b2049a043603d2037c034a02e60290021301b1015a00e9009200490000) else (0x7f03c018007f03881ac0bc05002080f8060020fa077039c1bc0dc06a034019e0ca04d024811d8008003f81d80dc05e02080f80780380185b02000fe076037017807c03801b80c802d8008003881b80d805002080f80780380187903b01d00d0066832418809904902301110007f83e41e40ee06f03501760af0497141e40f107083701b00d40680280125e40ee07202f815e0a9053824811c084aa8110042014009e0450180080022008c004001840bc05c028010407c03c00cc001fc0e206702f014007c030017803a800f006002000e80680280110070032d80bc05801f00dc04c02000f806401d0007c83c81c20de068033414009296047006002d015008003a01a008c001fc0e206b02f014007c030015c001fe0fa077035019e0be05b824b5019e0c105f027c12c092048eb106a01fc0f607903b81900a97e03f81e40e206e02f00f806f100278124060029010004401dca0cd06482e015209d049022ae008003881b80a004902080a6c008003f81840b004f02480823c05e01d808003e0160074a00f204901800a4048008fe057027812004101f8043f017409002080f4021b60be05e02ec1640aa01d7c83c81c20d4068033418209f0490182000f9079038419a0c1058028013c09d04902440c10007c83c81c20cf06682801240609601b008a03c01800b400b740ae048010407e0370084001f20f2070837819a0c104902440c1740ae05602ac137e00c004001c40dc050026810407c03801800b700100071037013c09a04101c00c005a020d6206102f815009ffe0fd07c83d81920b8f907a039c1920b704cf101dc0b0057824811c084b803c01000710370184092041014df810007f038819c0bc03e01bfe83d01d60dc06682ef5883c00e17403880f20490078038010dda1c407f03e41e409203f01f00c1c407e83e41e40f104957e04900dc0320170050013880fd07c83c81c2092fd07c83a01c20c905c6b103501980c9c407f83e41e40e10497101e20cf0578280124091e203c81e00af05682481235500520190050027ab9ac758808f58804ec008003881840b805b0278083880ff07c83c81e2092a0038018008003201600a004401c008,0x18c718301799170f168515fb157114f3147513f8137812fb127e12021185111410a310330fc20f5f0ef90e950e310dce0d6a0d060caf0c580c020bb90b630ae60a4109d00979092308a5086907d20748070906c00677062005af054b050204dd0484041103c7036e032402db02a9025f020801b10172015a0142012a00c6007c0000))) else (if page < 17 then (0xe202c015e0a604f824810c08488013c092041014808002200eaa81100278114060020008803e5007102480e0052024008fe83b81d60cf05d82b41177e03880c1049024405001e9b02d808203b01b809802d6003f81f40c204f0268082b015009e048009403c010aaa0f2078027812407000f5d22aa83c01300920380062e915541e009c04901c00395541e40f007002480e0060cf06482bc152096047021f1b15541e00ae04901c005d7c03f81f40e807103580f35815541fc0ce04901f809d5541fc0c804901f8090022f9077039c19e0c905b82a6fc07f03e81b80bc04101dc700fa04d0100074028011e284d80ec04101d80dc02d8d8aaa0cc05b0248098036bc01fc0fa07902c00e006f7c04001fc0fa07403600efa01b00a9053026412c088f6077039c19e0c905b82a6aa83f01c009203e0183880f105782b4124091be01f40f40710308136aa83f013c09203e007aaa83f815809203f00b3880f205782b4124091aaa0c804c0248090018aaa0c804f024809001eeb06682c015a0a4045dd82c015a0a404e822eaa82b815809201700b2aa830015c09202000bbe41ae0cf06482dc13ff20f407383601920b7f906b82ec16e09f01b555060026012404000c7c83241520a604c825af007f03c81a00c2057b7054828013a099043de00fe07d03c812406f74813809000e00432416e09f04e8266e9027812001e0085d204c0240030010aaa09e04c007803174813c09800f0062d382a013c02800f6682ec15e0ad054f0836c17609d04cda705b02b006c02cb4e0b605400d8051fa0fa078838419be40ba05b02cfab1c0caa817e08f03f81c808404001fc0c805702780f804001f0025f81fc08003f81f40dc06402f015007c037011004bf018008003f81f40f406e02f017008203e0187903901ac0d406403141780a004f8274128092,0x14f81494143013ca1373131d12c4126d121611c01167110e10b5105c10060fad0f560efd0ea40e4e0df70da00d490cf00c990c420bec0b960b4a0b000ab60a6a0a1e09d40988093c08f308aa085e081207c90780073706eb06a20658060f05c50586054a050b04cc048d044e040f03d303970358031902dd02ae01d3012e00970000) else (if page < 18 then (0x197c38a0658003e41ec0f206f03681a80b805b82b815009904900da3005801c0080032014003eb103c81680b2019f405e02dc1640ad0548252e416e09e0140078031d00bb05c02b41520a40490247e41e40e1066830413e092048fc835c1700a004f8264129ac425c07b03b81b80c803e01800bc01dc407c83c81c20c004900475c1920b805b8280132094d5e0f006d03581a80920384001f20f4073831c1711802c012408201d00c804758858010006102a013c0920450100077f81f20e1067831418209e04c82480c197c18a04c0240117f01f20f0060824808203001058004902400e206e02680dc06002f014808003e01200880300098d0afc13609704a016c0ae054024810806e027811407c03801b80c005f0007c83d81de0e705f02e016e0368003fc1f20f2077035019e0bb057824a5807d02680f006002d0148032000fe07d03a01b80bc04d01f00eefe08003881b80c205e0248114060020f907382f816e0b205480db8a0f2077033417c0b705802bc12408ecd05e02ec1600ad052022e740ba03f81f407c03c01d80c8055ee0e705f02c015e08eee075836817c0b0057827013608ed906b82f814009f0477f02e815c09e02080fe2007102480c0040019008803ac0024812002f00f804801e0048003c81c20de06c035818209d0494001e40e106c035019e0c9050024a000f2070835019e0c90608264125c507c83c81a80be05e02ec16e0ae056027c12408a01d4001fe0f907903841a80d00668280125fc0ae04f026008203f00c75638183981c80660327903b81a80cf066832413e092047013bc81dc0d406783341920af04f824809d3a09602e80f404101e00ec05e02d00675638185e01c807f03c81c40d406402c6001fc0e206702f014008203e0180082000f207603a016007002000c80580291807c83d81d00b803c01d404001900b7141f20eb06a02ec16e0ad04f824bdc1c00d405f028013e096049023a000ff07d83e41d60de06a02f81250007903b01d00d00300148098049dc0e705f02ec1600af0490238109fe0fd07703b41ce0e106f0374125d00bb05c02b41520a4049024410dc007f03d01d80e206102e013c041c0cba055507902480d40660327903581a80cd05d828013a08ce004e02480d4066032018003955022004f02480c005a020008fc83c41c20d40678324140092e203c819a0af050027c13a092,0x1b051ae01a2e19d71998194218f91896183317dd175d170616b01657160d15b6153614b9147a14171349126111f01172110e109e10200fca0f4c0ef60e850e3c0dcc0d830d3a0cd60c700bff0b8e0b1d0a6b09ed0997094b08ce085107d3075306d6065905db056a04fa0489041903a9033902c9025901f30190012d00c700640000) else (0x19e0af049023c1095e092048823c109a00cd05802a4140092048823aec13e09b0430212481140860427903a81cc0e4f807803901900b805802a4148088c505802a414009f049024411808a0427141fc0f806b02f81760b805b827c10f7e815809002080c405f7e0150098049024010005002080f807001e00e80677819e0be05d82dc14009f04902137819e0c105d828013e09904902135881ce000e206e028013407803001680900190007e83e41ec0d805c44009e04d018008003a0110074001fa0f4078833413bfa0ec06d834019e0cd0467e83781b80db06502ec13ffa0db050027c13a099b603f81e40e206e02f00f8070037019005af017007c03b010007c03a014007580258080030817809a04501e00c005a0290104001fa0f406682b413bc20dc05e0274134099a003000f206102080f8078020be02000fa074036013403b0007d03c813408202d01000740292c03e813407803001680900230007b03881b80d605001f00c005e00ef2072033c1600af05682981177481300900308104043fa0eb05e02c015e0ad0524d816c07601f00ec0700370134d816c07601f00dc04c016bf81e80dc06b027813405a02aeac7030b8039010007903881b809e04d01875638185c01c808003c81c40dc04d01800472f871410b97c38a0e5fa05f02ec15409a01d6b10b002000f207103081780a805002680832f87141abac42c008003e81840bc05402801240417e41fc0b6057010407f7401fe0f206f835012401eba009e049021003d7c04001f40f40790268114079ac42c008003c81840a804f0248082f008003e81e40d005801c7b03b81ce0cf06482bc153a20c906282e01600a90526483141700b00548298149d00b805802b4152088c004001fc0ec06e02f010407c03c01c0082c008003c81840bc0490208047ab1c0c2f80e404001fc0fa07403901980c804d01e5f010007d03c81b00b8041eac7030b8039010007903881b80a004f026812c08bfc0ec07103701b00c205002780f80610007e83841bc0c9060824812310028010406002900c80440190007e83e41d80e806a0324182092,0x180d17d11795173216f616c71698162815ab152d14e1143a13ca135a134212c5127b121711cd1177112110d8104e0fdf0f470efd0eb40e500df90d890d250ca80c450bf90ba30b3f0ae80a8409f7096a0945092008d7084a082507a50759070006c1065d05ea0593053d04e70491044803be035a02b3025c01b5013900d500710000)))) else (if page < 22 then (if page < 20 then (0xaaa0f2078030012407002070836019e0c505f02ec17009f04c824aaa82a01300920140062aa82a013c028011007ae8026003155415c0980170062aa838015c09203000baaa838015809203000b358033813c09203f81840bfe40e607203341760b00568293b816e0af05682a41320920470213e41c20cd05e0274132092f907903841760b704f82641259e0c906382ec15a09d049021009f5c09e04901fc0c205f02a00bafd17441e20cd06482ec17009201600a2000f907503a01c80be05b82bc06d74013c01ef207883341760b705782b4125dc0cf06282ec16e0b005782b412574013801caf04f824811e084ee06f03701a00cf06682f817609f04e824809de40e106c02ec16e09f04c824bc81e20e405f02bc1520920470213e41e40f107503a7c81c20d805f02dc13e0990497f03f01f20c0008c001e40f1074035019e0c505802137817c0a004f825812408904277039817c0b605782a813e0920430213f01e40dd06a033c1980be050027c124084f206f035019e0be050027c13208e042007a000f907903c41dc0e40680334161fe0fd07c83c81dc0e406f035019a0bf04c824bc81bc0db066827c13a099049023810801ead049024411a086c5054824812208a044cf824812208f0427602ec1600ad049023010de40ee07202f81600af054824811c084eac72d07b03c81dc0ea074039018c0a6f207203781a00cf065031815e09204279035019e0be050027c13a09204279035019e0c105f027c13a09204267827c12408f0424001fe0fd07a833c17c0b70494001fe0e406a033c17c0b70496803341600a004c824812208eff07c83c81c80d4067830417c092ff07c83b81c80de06a030417c092c90548248114089f207883bc1c80cff106783341520a004902441099a0ad049023410da00cd054828012409104702333c1240910478213b817c0af05682a412408e0425d02d3808ae916a40456a413c02200f5d22d3827804401eff07903bc1c80cff2077839019e0af,0x16ac165315d6158a153e151914da148e144213e91386131612c0125d11ed118a110a1099107410110fa10f7c0f400ea90e460dd60d9a0d370cfb0c8a0c270baa0b200a960a25098e090408c8087f084307ed077006f0067306030593055704f3048f042c03bc034c031002d40271023501d201960133010e00e900b70078003c0000) else (if page < 21 then (0x2000e206e02e814009a045018008002200ee283c81c20de067832416e0a004e8264125f20f207083581a80cf0500274124091dc05d82dc1520a004e8264124084e806282dc1600a90490244114084bb05b82741320920488213c81c80b705782ac14e09204277031417c0bb05802bc15a09201d7101aa0c105002741340990490212000ff07c83c81dc0e406f035017c092ff07c83c81c80e106f035019e0be0495d004c024806e02200b8028009bc0cf05f02ec14009f04c8248109a2438a0cf06082f815e0a90490133241240910450227c81c80cf05d82bc15a0a604f8248109c407902b41520a4049024410c085f106682ec1600ad049023010d920c105802bc15a09d04902441099e0cd05802b41400920488213b81bc0cf0650318124091042013bb817c0bc05d82c015e0ad049023c10803af207703901bc0d4068033c192092047013bc81bc0d406782f81760a004f824811c084f2077039017c0bb05802bc12408e0427903b81c80c105f02bc15a0920470213c81dc0e406082f815e0a90490238109e40e4067830417c0af054824811c084e285f81820bc05d82e016e09204202000fe06e02f00f8075e40e4067830417c0af0548248109e00ae04902400e001f0078013fc1f20f207203781a80c105f02dc124036aaa0fc05402480f8028f206a033c17c0b7050027c124084f207703901bc0d40678324124091042013bfc1f20f207703901c20d406082f8125c5079033c19a0be05b82c015e092d006782c014009204882301099e0c905802b414009204882133c19a0c105802a413a0920488213e41920bb05c02c015a0a904e8248109e40e406782f81760b00578248109e40e406782f81760b00578248109e40e406f034019e0cd05f02c015e092042013bc81c80cf06082f81600af0568248109fa0f2076839815b55415c0a804900b8051e40e406782f815e0aa053024810955415809e016007bc81e009e04901c00d4066032007b401920b005682801240910475d004e0260124061010e802b41520a004f8248123e20cd054828013e092048e802b41520a0049024411dc20cd05682a413e092048dd00480042b013809203501980c802c00e7903c013809203801a80cc06400e5d0060828412401c00c5d0060828412401e00e5d0060828412401e00c7703b01bc0dc06d834019e0cd049024009d5541e40f004e02480e001c,0x1b161a8c1a011984191418a4184e17eb177b170a168c160f15a9153914c6148a140d139c133912c9126611f6116c10e210580fdb0f5e0ee10e640da50d350cd20c480bfc0b8c0b020a850a1409b1094e08de086107f1078106ea066d063105e50575053604c60463041703c1036b031502bf029a023701c7017b012f00e300590000) else (0x1c80d406783141600a90500248122084aa80f207703901bc0d4068033c18a092047021009dac0cba1c507903c419e09f049013a6c0b603f819c07c03801b80c805ff60df06b0350125c406f83581a80c1050027c13409604a824810e084f206a033c17c0a004f82641090007f83e81dc0de05bdc0100079038813c092030017e002000dc061027810407c030017809803f2c03600f005a02a0120046000ff07c83d01ce0d8064f5639682f81760af04d01fc0fa07b01d4e80fe06b01f00f007602f00d5402000f204901c00c005202000ceb032e87141e40ee06f034019e092047013a5806b02680f006002d0120046c0027812409002780bc01e004eac7032aa04b80dc06401f00dc06002f0070012e802ec16e092048821008202100ff903681a80cf053028013e09d04c824811c0880427b02f816e0a604b00dae815501e40d406782f81760a0049021002200f0027101e409f04e826412574014209204880dc044017005001c009c407903841760b804e82641250007f03e41ae0c906002dc023b00b80500264128092046822afd02b01500410188047c81a80bb05b8274132092048c001fe0fd07d03c81e20e406a02f816e092f2070035017c0bb05b827c13a0990496b82ec16e0a004e8264124091ba40bc05d82dc13c09a04901840820210086b10e202480f807803876b079035019e0bf050027c13a099049024008203900865f0e28157c81b40d4067828013e09d04c824811c08604268033c18a0b0050024812208cd405e02dc14809d04c824812208c0445e027c13a09904902441180890424001fe0fd07c83c81dc0de06b831415340060018408203e01d80e0061d58e0655409701b80c804101f00bc05200e0027f034019e0b0050026412409104701f8098048aaa0fe05e02ec16e09a04902440fc01c00c5e02ec16e09d04d0264124091f907903c41a80cf06283001600a90420046020f90788300023c407f03e41e40f10600248023fc0f907a8300023d58e0655406002000dc06402080f807603801800bc01c004c6c17006a031417e0bb05802bc12408003881b80a003601600a0021d00e406a033018a0b005782b415209204882375883e00c205a02c8153c81840bc058028010407c03c01800832f87141980c8ba409e04e01840820218003fc1fa0f406d8276000fd07903c41c80d4067832418a0bf057829c109e20ee07603a01c80d40678314160084ec06282f81760b205802b413e09204300eb5887141fa0e6072037819e0be04f825810007903b01c40c204f02080f6000ff07e83c81dc0e406f035017c092,0x1d651ce81c411bce1b5d1b211a7c1a1919cf196b18e1188a183317b3174f16df165215ee158814ee147b13d7138e12e7129d121d11b9115510f210a610430fb80f3b0ed80e4b0dff0d4b0d260c8f0c2c0baf0b3f0ac10a5d09c3092c089f083c07b20775071106d50614053904a2045603da03a8035c0312026d01f00166007e0000))) else (if page < 24 then (if page < 23 then (0x3880f2060027c132092048f101fc0f006702c015e0ad04f824811dcfc3880fe07c83c818009203f01f00e1e40c005f02dc14009f04c8258125c407c836017c0b7050027c132096049021ab81580a802080c4023800bc05702b41540a70520240118089f206b02e014009f04d826412c0920430213880fa05e028013e0960490218109f20e7068033c1920990446f02dc14009f04d023aaa83e01e40f004901e00e1da8aaa1c507903681ac092ed45550e283541258008003f81d80dc05e02080f8060020d6207103501a408a029cbe1c502d015b880f206e03681820a90500274132092f106683041760ad049023010dc4079038413e0990496783341400920488230110084b705782a4124091047e7832415a0a004e82481220880424001c40dc06802800e00600290130093c81dc0e405f02dc1600af0490238109e40f1072033c17c0b70578248122084cbe17006282000e206e036013c08a030016eb10bf02000fe07d03701900bc05402780fa000fd07c83c81c20d40678334132092e283f81e40ec070835c19a0ca06002fc16c09e0490238119c507b02e016e0b2053025a000f1070836419e0cd0568248122084027f141f00f106783341800ad0540248122084e283e41e20ec072034019e0b0020f8833c19a0c505682a41240910450212000fe07903a01b80d005e01f00dfb81a00be05802bc14009204882138183c00e1c407983a01600ad054824bf41e20ee0740340161fe0fa07b03c81c80d406782f8125ac438809203f818409e04100ff1409a005d405f02dc15e0a004f824811c08701b7101e40ec07202c015a0a90497101e40f105682a4125c407903c415e0ad0494001fa0f4079037c1ac0d405e024b880ec07402c015a0a904c824bc81d40c905c02dc1520a60520223c41c20b705482901400990490244109920c505c02c015a0a90535d0060828413c09201b807002f10028013406002d010004401dc80c505602a014b0007e03c41dc0ea074031417c0bb05802bc12403aba010006082f81700b004900780399782000c105f02e01600ae04900e805c01e00e4001f20f2070834019a0c104c824bb583f81f8081020e582e813809bfe07e03ec17409bf107703b01c80dc06a03401940c505802a4118084be05c02dc1640b0054829010e036,0x1a1e19c7194918c9185917ce17851708167e160d15b7156e151514bc147d140013b41382130412a1125711f411ab113b10be10410fc40f370eaa0e2c0d6d0d160c8b0c000b8f0b120aa20a320a0d09b6096d08fd0897087407f70793074906ff068e062a05ba053d04e70481041d03e1033c02c9022f01be017f0150011400700000) else (0x39c1920b805802bc152088b002000c205e02c014003bec0ee07383641920c50535e02e81600ae056829011808ac905c02d81600ae05682a4132086a0046018008002c010406e02000f8066800c0030810407c03c01c00c38a0fe07e83e41e20ee07403841a80cf0480212000fd07c83ac1c20cd056fc83c41d20d406603141090007c83d01e20c904cc001fa0f907883b81d00d4068033c1900c50424b00d804d01e00c005a02900ef703841a00cf065031815e09fa002fc14208002080f8078038fa07703b01d60cf06682aa000ff07e83c81c80d406782f812597c38a06a0335d206d835019e0cd04c824010801e00e00435785041b40d606a024810007f03881bc0c205f02800f00700300107e83ec1f20d905d82641250007e83b01d60db066eb032e83f41f20f407903901600ad054824b5819741fa0f907a039c1600ad054824bf41f20f207202c015e0ad054fe83e41e40f1072035019e0c506002c0108011ed45d00e204601e0098049018407c03001780a404001d00c8046f008003c81d80e806101c0067880ee05802bc13e0920425fa2e882b0150025ba011c060828412407d02d80ec03d7e01dc0cf06082f816e0af04901e40e2069e203d81d80cd06082b415209f0495d02aa071023c118060828412405801f007002c011e204b81f80f8079830412408003e81e40e206e030814006002fd5e0f3078038012408003e81e40c205e01d80e0040011ff07c83c81e20e4070835019a0c10490107c015c0ac04801040630007f83f41f20f2072035019a0c505f02f01700928003fc1f20f2070835019e0cd050024b8a0ff07c83c81c80de06a030417c0b70496c03241700a90500264129c507d02f81780bb055026bc015c0a804801040630007c83c81e20d4067832418a0b00425d008003fc1f20f207703901a80be049007a000fd07a03c81be0d906a02f0125c507f83e41c80ce066032018209d04902400820308003f41f20eb06e02f2e902781300900208087fc1e40e406a033c192092048821009db60bc050027412808cff07e83e41e00e407003641980c806082a0124091f207083581820a004e825012408c8003fc1f80f9079035017c09f04d824810c084d906683141600a004c82541240910477f83e419a0c105682a41240910388104061fe0f2072030415e0a90490244109fe0f206f83741b20d404f024aaa03c81c80de06a034019e0c5057824810804ebf012807903b81820be05782a812408e04201a00ca041880140092041014808002200eaa81c405682a4124091002e802c015a0a004f8248122088,0x1d5a1d041cad1c571bf41b841b061aa21a0a19b3195d1913187b181717b4175016fa1689165715ca14ef1499144f13c2134212df1248117a111610bf1080100d0f800f0f0e680d9c0ce80c5e0c150b700af20a670a1109ba097108f3086607f50750070606ba063d05f4055004e0044803cb034102d1026e01d4012000bc00630000)) else (if page < 25 then (0x197c38a0ba04f02400e2068030810407c0380187f83c81dc0e405b82c015e08e04265f0e283fc1fa0ba0540278120068030810407c037018e5f0e283fc1fa0ba05b02b013c090034018408203e0188042e815809002080f402197c38a14007e83b816004101f00f00700209e04c02400c2041010c001fa0f907903841bc0da06783372f87142000fd07883b81d20c005702b012197c38a10007e83c41dc0cf05865f0e2835019e08f03881063c0b905702a412005e02080b803e0100076b106682b815a09e048010405c02100865f2aa071429c11e037014009e04901f00ec04001f00765f0e283f019e0710308104060020cbe1c50b802000e206e02e81640a0030cbe17006282000fa071032013c08a030d6210107e83901c20d403881900a804f024810407c030cbe1c508003841bc0d006682800e20410186b10bf03901a80ae04f02400fe079032015009e04100865f06081075885f01a807f03e81e40ee0640308150079c507b02f81700b7059029b5885e01c20d906a032410007f03e81500835c09e048021009e02e008003c009ac42fc0d404001fc0fa06e032015009e03ecbe1c508003f01c20da06c033c19997c38a17f04001fc0fa07903880f0071e40d406782f81760a004f82132f87140c2051027d70278138084027807803800f0025d2079035019e0be05002401080610208086fe10007c83c41a80c505c021010007d03601840bc05002680f32f87142e008003c81c40dc0610185c010007903881b80a0041014ec035c1700a804800a003c01c00c0043d81d00de06c035c1920c606282e016c0b0057029c14009e0446b10bf03901a807f03c81900a804f02080fb5885f81c80d404001fc0f206402a013c07dac42f00d606a02000fe0790340150093ac41c80d404001fc0f2071032015009e04d01f00c2000fd07903841a80cf06483141417809b02d810007903b01a007c03801b805b5885f81a808003f81e40dc06402f015007dac405c01e008003c0140060026b107202000f207103201840bc0540278134060020d62110057027813004f02680c005c02000f00472f87141f0080038818409e0410180080023ac425004901c00d806002e014809001e00a0040013e41ae0ae04800e806c02e00f00435885f01c80d404001fc0fa07903881900a804d02281040780380185f82f808003f81f40f2076037016c07997c38a17104001fc0fa0790388124078038e283f81c00be05d82dc15c0a804802000fe061027810406c03001700a404001efd06d82f81760b204f80eb2f87142c00f804001e40c205e0280104040011b081840a004f022810406c03001700a404001e00c8046aa82b812002e00849dc0100071035813c09a0308003c81d80e206c02c013c0600298003e41e80e106482a6c014007003001000640280110070022000f207883b81a80d006282c0152084,0x20811fe71f771ec31e021db91d2c1ce31c721be51b7f1b261a9b1a1b196718f4187417f4174016b315ff15da154d14f6146913f9136c12f91279121611d7116710da100e0f9b0f370eba0def0d620cd50c550bae0b3d0ab20a2509bf0918087e07f1074a06da05ff058104f403f4039e030402520213020b01b4014400fa007e0000) else (0x6b132f87142000ff07e83c81d00e6020ec028013209604465f0e283fc122041d6210107f83f40ce06403081680ae054028013c09a0458003f41e40e106f034019e0c906383172f87141fe0fc020f8039c14e09004381040637809b02d810007903a015c07c03801b809bc81c80de068033c1940c905782a813408c04265f0e283fc19a041f207803a81c80b70538240082031ed61780a004041fe0c0038819c08203e01b80c3c01ce0ac053824008203101600a002197c38a0fc05b02400e2061024810407c020cbe1c503e81c408203e0180083781b60b7050027c11c08bcbe1c507f83a4083e40de06a033c17c0a004f824011c08400e0060021dc0de06b834019e0ca055026811c08c0426d833413c0900308104074021eb06002ac13c09004001c40dc06803381840bc05c028013c09404602080f807402200f0012000c205e02e014009e04101f007c034016eb055827812003a0170078021fe0d705f827c12e090017006002197c38a0ba05b0278120071034018408203e0185001800ba05b02781200800308104060021,0xc6b0beb0baf0b700abc0a3e09ff09a9091e0887084807d8073e06c1063405ce057805390495040b03a8028201f801950125008b0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1626 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8893 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x20000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000001a004014000000000000000000000000000000000000000020000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8894 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8894 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8894 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8894 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8894 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8894 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8894 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8894 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8894 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8894 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8894 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8894 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8894 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8894 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8894 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8894 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8894 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8894 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8894 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8894 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8894 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8894 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8894 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8894 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8894 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 26, refAt (1600+i.val)<8894 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1626) : refAt i<8894 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8894, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1626) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8894, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1626
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19900cdc18d40337076500cdc179c0337012b00cdc1ec40337065500cdc30ec033706f305464065e1816019782888065e13060197810f8065e08ea0197812c8065e0a560197859a8065e0176019782558065e0f16019782248065e0946019785408065e05fa019781918065e0e36019782188065e0dfe019781578065e09ce019782ad8065e07e6019781fe8065e0806019782008065e040e019780ce8065e04ce019782c38065e0bba019780bb8065e05ca019780c48065e0306019780cd8065e032e01d183d780746116a01d1824f807460eca01d180b6807460f6201d1806680746005e01d1860480746184a01d1808483202005f00610017c018c005f03410017c0d34005f002f0644406761816019d815780676043e019d82888067608ea019d84c1806761502019d80ce80746185a01d1812f807460e0e01d180d981772033b032300cec14ac033b071b00cec1444033b098300cec0abc033b055b00cec081c033b021f00cec1e2c033b044900cec12ac033b09ad00cec1bfc033b0b3500cec02ec033b02fd00cec1d94033b07b100cec0334033b017100cec067403a30c7300e8c194c03a3078500e8c018403a3006300e8c327c03a300e100e8c036c03a3076900e8c153c03a305e300e8c19cc03a3048900e8c246403a305dd00e8c205403a3032f00e8c0c1c17e9019d829580676166a019d83b28067602e2019d837f80676019a019d83d8806760176019d817e806760e36019d8288806760436019d810c806760cda019d855680676093e019d80ce807460af201d1821c807460b0e01d180eb8074603a601d180e280746085a050880e2c0f14038b052b00e2c2cd4038b017100e2c1ec4038b00bb00e2c1e2c038b04ff00e2c2ed4038b0c2500e2c1ed4038b004700e2c01140661019d8176806760baa019d832980676085e019d817b80676176a019d82038142202df0c0b00b7c328402df0a8f00b7c315c02df049d00b7c32cc02df021f00b7c112402df0ca900b7c24bc02df049300b7c125402df051100b7c24a402df047500b7c260c02df0a8100b7c0bf402df0caf00b7c1ba402df0c9300b7c0c8c02df08ff00b7c14ac02df04ab00b7c126c02df0ab700b7c24c402df032900b7c1c6c02df078b00b7c149c02df0b3100b7c163402df02f700b7c07c402df025300b7c1bfc02df02af00b7c26b402df055b00b7c2a2402df020700b7c0b1c02df02c500b7c194402df084b00b7c075c02df0aad00b7c074402df01c500b7c075402df080900b7c178c02df058700b7c127c02df097700b7c105c02df09a500b7c10e402df025f00b7c196402df076500b7c067402df07b100b7c311402df016f0363c03340d8f05790363c0bb40ca5025386058094e03e2025381948094e125e025384988094e18ae0253824e8094e1252025382938094e1942025385478094e19660253810f8094e1952025382498094e092a025382888094e08ea025384c18094e1502025386578094e1926025381918094e0936025382958094e0e36025382198094e0572025382ad8094e15e2025382288094e054e025383638094e0b0e0253836d8094e185a0253823c8094e15220253812982db6047a0b6d84bb82db60ae20b6d80d98197215230c0b0548c0964152309ab0548c1694152309a50548c178c152301a502bf41b1e181606c7824981b1e092a06c7829581b1e0e3606c7865981b1e0a2206c7849481b1e18ae06c7824e81b1e08ea06c7819181b1e125e06c784c181b1e195206c7815c81b1e0ab606c7815381b1e093e06c781e281b1e063606c7818481b1e03e206c7864981b1e065206c7849881b1e0a4e06c782c681b1e062a06c7859881b1e05ee06c7836382a4619420a91854782a46043e0a91854082a4605fa0a91865782a460dd20a91824d82a46156e0a91819382a4604660a9185b682a4604b20a9184d282a460e0e0a9183b282a460f620a91862282a4602de0a91854982a4618e60a9185488195216db0c0b05b6c0ca416db0ca105b6c2a3c16db023305b6c124c16db049505b6c14ac16db071b05b6c32cc16db051105b6c24a416db0c5705b6c127416db047505b6c0c8c16db092f05b6c260c16db0ca905b6c0ae416db055b05b6c0a9c16db049f05b6c0f1416db031b05b6c0c2416db01f105b6c324c16db093105b6c149c16db058d05b6c0c5416db0b3105b6c0bdc16db06c705b6c2a0416db02fd05b6c32bc16db06e905b6c126c16db0ab705b6c0c9c16db023d05b6c10fc16db099905b6c176416db065105b6c1d9416db021b05b6c1ec416db0c4505b6c05bc16db0a9305b6c31cc16db0a91032a407c6181601f18249807c6092a01f18288807c6125e01f1862b807c6093a01f184c1807c6065201f18498807c6125201f18293807c6195201f18649807c6166201f1817b807c6194201f18547807c6196601f1810f807c6089201f1823a807c6150201f18657807c611fe01f18295807c6095601f183c5807c616da01f180ba807c602ee01f184bb807c60ca201f180f8832d613560cb584d6832d6047a0cb58157810ca16db0c0b05b6c324c16db032905b6c24bc16db093105b6c315c16db049d05b6c24a416db052705b6c124c16db049505b6c144416db098305b6c163416db031505b6c32a416db0b3105b6c0bdc16db06c705b6c328416db0a8f05b6c32cc16db021f05b6c11d416db0a8105b6c0bf416db0caf05b6c1ba416db032305b6c126c16db0ab705b6c0c9c16db052b05b6c1c6c16db058705b6c2db4196b0307065ac09ac196b0267065ac127c196b0765065ac10cc196b03c5065ac1ec4196b0c45065ac05bc196b02b9065ac156c196b031b065ac2a44196b0655065ac18d4196b003b065ac011c196b0127065ac0204196b03c9065ac31dc196b021301a142a4602de0a9181e282a4607720a9181dd82a4606320a918548832d617e60cb58545832d6008e0cb58020832d601160cb58070832d606760cb5830f832d6015a06148659c32a419670c930659c124c196704950659c14441965) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x19782168065e125e019782498065e092a019782888065e12520197862b8065e093a0197823a8065e1306019785408065e036a0197810d8065e0426019782958065e02de0197859a8065e1942019785478065e0652019784988065e156e0197847f8065e0936019786498065e0dd2019786578065e1966019786358065e02da0197812e8065e0eca019780b88065e0f62019781248065e0176019783c58065e09fe0197810f8065e0892019782558065e12ee019781fb8065e031a019784d68065e0866019783718065e059a019780628065e0b4a019781858065e04f20197830f8065e0a2e019780878065e187a0197817b8065e17520197820382fe202db0c0b00b6c14ac02db0b3500b6c02ec02db078b00b6c13fc02db021f00b6c112402db051100b6c11d402db098300b6c2a0402db032300b6c1c6c02db025900b6c065c02db043300b6c0ae402db023d00b6c10fc02db044700b6c156c02db0af100b6c25dc02db055d00b6c0c6c02db045100b6c0a9c02db056100b6c127c02db042d00b6c05b40333059f00ccc104c0333040f00ccc10540333031900ccc06640337019b00cec30b4033b05d900cec08cc033b057100cec06cc0cb9019b82958066e0e36019b824f8066e078a019b81848066e0eca019b836d8066e0f62019b85498066e0caa019b82c38066e05da019b86398066e07ea057880ccc05b4033303c500ccc05d40333058700ccc15c4033305c700ccc0c1c0333026b00ccc05fc0333) (ReplayFast.packedGroup 0 0x19786058065e1952))))
def a0 : List (Nat × Nat) := [(23,0x5d02a013c09004001c40c205e02e016c0a004f02080f8062016), (182,0x1ac42000ff07e83c01d00e707203501a00cf066032418a0c0048023810806402a013c09a041), (183,0xcbe1c508003fc1e2041), (203,0xcbe1c508003fc15a09f04b82280f2041), (226,0x35883c01c80c005702b013009003c81900c2054027813408203e), (1625,0xcbe1c508003fc1cc041)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f80b6805be079e016f8371805be043a016f81338177202db0c5700b6c126c02db049300b6c328402db06e900b6c125402db052b00b6c32a402db009300b6c0b4402db0b3500b6c02ec02db02d300b6c1d9402db071b00b6c0b3c02db049f00b6c0c9402db0caf00b6c2a3c02db0c9300b6c144402db092f00b6c127402db098300b6c23fc02db0ab700b6c0c9c02db078b00b6c2d7c02db0cad00b6c1e5402db08ab00b6c087c02db05bf00b6c0bc402db010700b6c0bdc02db0ba900b6c2ed402db0ca700b6c107c17ed010780798041e0f62010781e28041e0176010782958041e0f160107827f8041e1812010786128041e0fee01078083805b60256016d8023805b60772016d86528153a01270c0b0049c32bc01270ca90049c328401270a8f0049c124c012706e90049c324c012704950049c1444012709290049c315c0127049d0049c11d40127092f0049c260c012703230049c126c012708ff0049c2adc012709310049c0ca40127052b0049c1c6c01270a810049c32cc0127021f0049c05bc01270b350049c31ac0127016d0049c09740127022f0049c08b4012707650049c1ec4012701710049c06640127049f0049c065c0127019d0049c086c012701b30049c10cc012702b90049c156c012704510049c024c036b084d00dac32c4036b05f300dac0bb41849009386058024e09260093824a8024e0a22009384948024e18ae0093824e8024e08ea009381918024e0a560093838d8024e125e009384c18024e1952009386598024e1942009385478024e043e009381948024e12620093855b8024e11fe0093824d8024e1926009383748024e195e009380b78024e166a009386358024e02da009381168024e032e009380ce8024e0366009382198024e0572009382ad8024e06360093812e8024e0eca009380cc8024e093e009383718024e018a009385408024e0436009380b88024e0f62009381248024e0176009383c58024e09fe009385958024e05ca009380bf8024e036a009382d28024e06160093830f8024e021e009383538024e187a009380498074600ae01d1803180746181a048080d9c060c0335019d860580676032e019d824980676092a019d8295806760e36019d865080676151e019d8654806761966019d81948067618ae019d849880676156e019d84978067611fe019d8494806760936019d824e806761926019d837480676195e019d80b780676166a019d86358067602da019d8116806760332019d824f8067604ba019d83b280676043e019d82888067608ea019d84c1806761502019d80ce806ce0366019a80cec302c033b019700cec124c033b049500cec14ac033b071b00cec3284033b0a8f00cec32a4033b0cb300cec0ca4033b0c5700cec24c4033b0ab700cec24bc033b08ff00cec24a4033b049b00cec1274033b0c9300cec1ba4033b0caf00cec05bc033b0b3500cec31ac033b016d00cec08b4033b019900cec127c033b03c500cec0974033b076500cec05c4033b07b100cec08bc033b00bb00cec1444033b047500cec260c033b0a8100cec0bf4033b043300cec0744033b0c2500cec24ac033b019d00e9c0bdc03a700e100e9c0ee418e901d1817680746007601d1802380746008201d1819b80746151601d1820280746081e058080d9c0b940367017100d9c1ec4036700bb00d9c14ac036704ab00d9c1e2c0367044900d9c128c036702fd00d9c14440367098300d9c0c8c0367071b00d9c1bfc036702af00d9c0624036700cd00d9c156c0367020700d9c178c0367091900d9c00bc03670c0900d9c30940367010906404065e1816019782498065e092a019782958065e0e36019786508065e151e019786548065e1966019781948065e18ae019784988065e156e019784978065e11fe019784948065e09360197824e8065e1926019783748065e195e019780b78065e166a019786358065e02da019781168065e03320197824f8065e078a0197812e8065e0eca019780b88065e0f620197805d8065e043e019782248065e0a220197823a8065e1306019785408065e05fa019782558065e0f16019780cb806ce18e601b38612806ce125601b3817b806ce01c201b3863a806ce077201b380ce806ce055e01b380cd806ce135a01b380fa806ce194e067280cec302c033b032300cec14ac033b071b00cec1444033b043300cec1b8c033b02b900cec0314033b055b00cec0c6c0ca9019786058065e09260197824a8065e0a560197838d8065e1942019785478065e1952019786598065e06520197862b8065e12620197855b8065e125e0197847f8065e12520197824d8065e093a019786498065e0dd2019786578065e02de0197859a8065e18d6019780b68065e045a019780cc8065e093e019781e28065e04ba019783b28065e02e2019783d88065e045e0197805d8065e043e019782888065e08ea019784c18065e15020197817e8065e06460197810d8065e038a019780cb80676085a019d80cd806760866019d8371806760572019d8062806760ab6019d818d8067608a2019d80ce806ce0c7a01b3818c806ce12ee01b3832a806ce034e01b38176815e2033b02b900cec2a2c033b059f00cec1754033b044102bc4066e055e05dc80ccc116415d1019786058065e1952019784978065e09260197824a8065e0a22019784948065e18ae0197824e8065e08ea019784c18065e15020197810c8065e0436019781098065e0a56019780b78065e166a019786508065e151e019781948065e12620197855b8065e11fe0197824d8065e1926019783748065e195e019786598065e18d6019780b68065e04ba019783b28065e02e2019783d88065e0956019783c58065e0892019782518065e01e60197805d8065e09fe0197817e8065e078a019780e28065e032e019981f9806660cb60199837f80666019a019980cc8066e184a019b83fb8066e008e019b80228066e078e033480ccc086c0333021300ccc05c4033302fd00ccc015c0333006300ccc32140333035300ccc0f1c0fd5) (ReplayFast.packedGroup 3 0x16f83c5805be02de01718597805c60af6017182c8805c605da01718612805c6125601718070805c602e201758219805d60dc601758184805d6034e01758656805d612ee01758455805d6194e017580ba818f202e3052b00b8c2cd402e3006300b8c0bdc02e3057b00b8c06dc02e302ed00b8c0c6c02e3059100b8c144402e3049d00b8c260c02e3049b00b8c10c402e302af00b8c0acc02e3097500b8c2a0c02e3054f00b8c230402e3094b00b8c1eec02e30ba900b8c2ed402e3097900b8c05cc02e3041f00b8c101c0b85016f8605805be0126016f8650805be151e016f8249805be092a016f8288805be1252016f862b805be093a016f823a805be156e016f817e805be0596016f810d805be0432))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16f824a805be156e016f862b805be0936016f8654805be0126016f8169805be0eca016f83d8805be1942016f8374805be0a56016f8168805be166a016f805d805be1252016f824e805be18d6016f838d805be059e016f824f805be0582016f8192805be195e016f8547805be1926016f8288805be08ea016f847f805be125e016f8498805be064e) (ReplayFast.packedGroup 0 0x16f8605805be0926))))
def a1 : List (Nat × Nat) := [(73,0x65f0e284001fe041), (131,0x1ac41c80c005b024010007903881ac0c806102b815009e04d02080f8060026), (182,0xcbe1c507f83d816c0ae04c816808203e), (183,0x197c38a0ff04f826412c041), (204,0x4001fe0fd07c839c1b00c9), (205,0x3fc1ce0de06c035c18c096), (217,0x7f839c1bc0d806b831813e099)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf824f8037e064a00df818d8037e059600df83328037e087a00df806f8041e0af6010782c88041e035a05d4806fc1ec401bf00bb006fc31cc01bf0c25006fc018401bf0063006fc0d0401bf032f006fc142c0a9d002f8605800be0926002f824a800be156e002f862b800be0936002f8654800be0126002f8169800be0eca002f83d8800be0a56002f838d800be059e002f824f800be078a002f8494800be093a002f8168800be166a002f8635800be0f16002f847f800be09fe002f8160800be064a002f8657800be1942002f8547800be0dd2002f8649800be0a22002f8497800be1306002f8254800be1262002f8193800be02de002f80178037e165e00df818d8037e01be010783718041e0e26010781578041e087a010781338041e0566010780668041e1156010780728041e020e0119861280466187a011981768046602020119809580466188201198658804660c220119816f8046602ee011981dd804660c3206f28083c0184020f00630083c153c020f0107008cc0d040233003b008cc11a4023303c5008cc038402330129008cc1844023303b902744041e18160107817b8041e02ee0107820f8041e135e0107848982ed201bf0c0b006fc14ac01bf02d1006fc2cd401bf00bb006fc0b4c01bf0765006fc1c6c01bf02cf006fc127c01bf0325006fc1e2c01bf03cf006fc156401bf00c5006fc32b401bf0795006fc22ac01bf0451006fc0ac401bf00df0083c0bdc020f00610083c015c020f00630083c230c020f034b0083c05dc020f041f02e24037e0f6200df805d8037e181200df86128037e021200df80878037e05da00df801d8037e008e00df80208037e190200df830f8037e066e00df82148037e061600df82028037e034a05e68017c302c005f016f0017c124c005f04950017c2adc005f0c570017c126c005f0ca90017c024c005f02d30017c1d94005f07b10017c14ac005f071b0017c0b3c005f049f0017c0f14005f0ca10017c1ba4005f02d10017c2cd4005f00bb0017c0c94005f0caf0017c2a3c005f0c930017c1444005f09290017c1274005f04750017c24bc005f09830017c23fc005f03270017c1e2c005f02fd0017c0b2c005f002f006fc05c401bf0433006fc1b8c01bf0309006fc32b401bf0795006fc22ac01bf0313006fc087c01bf05bf006fc037c020f0c9f0083c212c020f020d0083c3094020f0c7f0083c00ec020f00470083c03bc068100df86058037e194200df85478037e18ae00df824e8037e092600df824a8037e0a5600df84978037e11fe00df83c58037e064e00df855b8037e093600df83748037e195200df80498037e05a600df83b28037e05a200df859a8037e017600df82888037e125200df823a8037e059600df80178037e02e200df82198037e061200df83718037e195a00df84558037e043e00df86498037e130600df82df8037e05e200df83ca8037e05fa00df80b78037e0f6200df838d8037e059e00df824f8037e078a00df81928037e195e00df80b68037e042200df848c8037e020e00df80308037e00c600df81a68037e068200df82a78037e007600df808c8037e127600df806f824aa02e3021d00b8c099c0bb9002f8605800be0126002f8165800be05fa002f80b7800be0926002f824a800be156e002f862b800be0936002f8654800be05a6002f83b2800be0f62002f8295800be0e36002f8167800be093e002f81e2800be1942002f8374800be05a2002f859a800be0176002f8494800be093a002f8635800be0f16002f847f800be09fe002f8192800be195e002f8547800be1926002f8288800be08ea002f8497800be1306002f8498800be0652002f8193800be05ca002f80b8800be030e002f80c4800be12ee002f8017805d612ea01758455805d601ca017580ba8065e032e019d82f18067610ee019d85da80676184a019d83da806760076019d802380d0a032f02fd00cbc24a4032f0c5700cbc1274032f049300cbc1254032f052b00cbc32a4032f009300cbc0b44032f0b3500cbc31ac032f02d300cbc1d94032f0caf00cbc1444032f092f00cbc260c032f021100cbc079c032f0c8300cbc0bdc0b1d01758605805d6065201758650805d6151e01758249805d6092a01758288805d6125e0175862b805d6093a017584c1805d6125201758295805d6195201758049805d605a20175859a805d618d601758193805d6156e0175847f805d6093601758649805d60dd2017580b7805d602e20175810e805d608ea01758498805d6030e017584bb805d6195e01758192805d605a60175838d805d6059e0175824f805d6059601758172805d6031201758017805d612ea0175811f805d604b201758117805d60f1601758455805d601ca0175817e805d60eca01758335805d60cd20175820f805d6039a01758108805d6122601758641805d600c60c788017c099c005f021d0017c1bfc005f07650017c1ec4005f052b0017c2cd4005f05110017c260c005f05bf0017c00bc02eb05e300bac19b402eb017500cbc05dc032f02ed00cbc15f4032f058700cbc3094032f024900cbc15341769002f8295800be0956002f83c5800be0892002f8251800be019a002f817e800be0f62002f805d800be0a22002f84c1800be0422002f848c800be005e019786048065e184a019780848320202eb026700bac1ec402eb066d00bac05dc02eb041f00bac2eb402eb0c3700bac101402eb02f700bac309402eb003b00bac011c02eb0041019b405c6181601718165805c60a5601718168805c6166a0171805d805c605a6017183b2805c60a22017184c1805c60f1601718219805c60dc601718184805c6195a01718455805c6043e017182df805c607ee017180fa8197a02df0c0b00b7c24a402df0c5700b7c127402df049300b7c125402df052b00b7c32a402df009300b7c0b4402df0b3500b7c31ac02df051100b7c11d402df093100b7c0bac02df016f00b8c060c02e3019300b8c060402e3043300b8c26fc02e3030900b8c0bf402e302cb00b8c086c02d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdf81688037e166a00df86358037e05a600df83b28037e0e3600df81678037e093e00df81608037e195e00df86508037e0dd200df82888037e08ea00df84978037e130600df824d8037e11fe00df855b8037e061e00df80728037e01be010782d18041e05fa010780838046600c6011982f9804660a9e0119810d8046604220c7a8083c124c020f04950083c2adc020f0c570083c126c020f0ca90083c024c020f02d30083c1d94020f07b10083c14ac020f078b0083c23fc020f02d10083c2cd4020f04ff0083c1c6c020f02cf0083c127c020f03250083c32bc020f0ca10083c1ba4020f092f0083c3094020f0c3d0083c011c020f01090083c04ac020f0c9d02a74037e0eca00df82958037e0e36) (ReplayFast.packedGroup 2 0x20f0c0b0083c0bf4020f07890083c1e1c020f00610083c018c020f05f30083c1bcc020f032f0083c153c020f021b0083c2624020f093f0083c2074020f00c90083c122c020f07e50083c129c09e500df86058037e005e00df84948037e18ae00df824e8037e092600df824a8037e0a5600df86548037e0126))))
def a2 : List (Nat × Nat) := [(23,0x65f0e283fc132041), (111,0x197c38a0ff05b02a00ce041), (131,0x6b107f82fc16c0a804c024010807903881840bc04f02080c404c004), (184,0x3d81bc0d70678324132096)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71b0064c1264019308ff0064c24bc0193078b0064c13dc01930ab70064c1bf4019303270064c0ca4019301690064c3114019303330064c1bbc0193048f0064c24fc019301170064c057c019300c9006ec0c6c01bb03c3006ec038401bb0107006ec0d4c01bb0093006ec127c01bb0a0f006ec123401bb0317006ec037c01bb02f7006ec16d401bb046d006ec01f401bb0425006ec1f2401bb00dd008cc0f2c02330c47008cc06b40679011782498045e092a011783a18045e0c96011782328045e0e26011780668237201bf0c0b006fc124c01bf0495006fc14ac01bf071b006fc024c01bf049f006fc108401bf0333006fc0f0c01bf06ef006fc123c01bf093f006fc0c3401bf002f006fc126401bf0169006fc0c5c01bf0929006fc2adc01bf0c57006fc126c01bf06fd006fc23fc01bf092f006fc1e2c01bf04f7006fc127401bf0931006fc144401bf00e1006fc036c01bf015f006fc032401bf031b006fc041c01bf0353006fc037c022f07c9008bc143c022f046d008bc0f2c022f0bb5008bc0cf4022f0a2f008bc101c022f0a8f008bc1d7413d9010781e38041e00de007e806fc302c01bf0c57006fc127401bf0493006fc125401bf0511006fc24a401bf0463006fc108401bf0333006fc0f0c01bf0a0f006fc123401bf052b006fc1c6c01bf002f006fc126401bf0169006fc31ac01bf0317006fc24bc01bf0931006fc0d4c01bf0c47006fc175401bf0427006fc067c01bf0591006fc0b9401bf00dd006fc143c01bf046d006fc0edc01bf0bb5006fc191c01bf0a2f037540376181600dd821080376124a00dd803880376081200dd839880376105a00dd8100803760a0600dd815f810ca01930c0b0064c0c3401930a0f0064c1234019301690064c1a84019306310064c1f24019309250064c01bc0193031f0064c28f4019303530064c1754019304090064c109c0193019f01004024e0dde009382478024e127e009381998024e141e009382468024e09260093824a8024e0a560093838d8024e005e0093824c8024e02d20093818b8024e12520093855b8024e18ae0093824d8024e0dfa0093847f8024e125e009383c58024e09ee009382888024e0192009383528024e02be009380878024e02520093862c8024e18520093861e8024e1146009384928024e00de009380388024e05ee009382f98024e176a009381ee8024e0626009382818024e0832009381a98024e080e009384558024e0ada0093822581cc2005f0c0b0017c315c005f049d0017c126c005f09290017c23fc005f092f0017c2adc005f09310017c124c005f04950017c14ac005f071b0017c1e2c005f05110017c260c005f0ca10017c1ba4005f0a8f0017c2cac005f0ca90017c32bc005f00930017c0c94005f02d10017c0b3c005f02d30017c0b04005f0b350017c127c005f07650017c31ac005f00bb0017c0f14005f07b10017c00bc01bb00df006ec041c01bb02f7006ec015c01bb0063006ec0374022f0b2f008bc26bc022f031b008bc0ccc022f0c0d008bc0324022f0045008bc1954022f092b008bc0ef4022f00db008bc04a4022f046b008bc23ec022f05f9008bc165c022f02e5008bc1204022f02df008bc0394022f0221008bc15c4022f0451045540376092600dd824a803760a5600dd865480376012600dd816880376166a00dd80838037600c600dd802b8037605ee00dd806f80376005e00dd855b8037618ae00dd824d8037605a600dd83b2803760f6200dd838d80376059e00dd824f80376078a00dd8650803760dd200dd805d80376064a00dd865780376165600dd854780376192600dd828880376125e00dd824e80376130600dd847f80376126200dd83c58037605fa00dd816580376023200dd84958037601c200dd806d8037601ba011780948045e18ea011781db8045e0772011781e38045e02da011780b78045e04220117810b8045e12320117819a8045e0a9e011784558045e022e0bc880b7c1ec402df03c500b7c071402df034500b7c0ccc02df0c0d00b7c313c02df040700b7c032402df08fb00b7c31a402df06970240405b60426016d810d80d4a02330045008cc31cc0233021b01994041e1816010780178041e09260107824a8041e156e0107862b8041e0936010786548041e0126010781698041e0eca010783d88041e0a560107838d8041e059e0107824f8041e078a010784948041e093a010781688041e166a010786358041e0f160107847f8041e09fe010781928041e195e010786508041e0dd2010782888041e08ea010784978041e1262010786128041e187a010781768041e008e010780208041e008a010786398041e0212010786488041e04260107817e8041e15560334806fc302c01bf002f006fc124c01bf0495006fc2adc01bf0c57006fc126c01bf0ca9006fc024c01bf02d3006fc1d9401bf07b1006fc24a401bf049d006fc14ac01bf02d1006fc2cd401bf0c6b006fc1c6c01bf02cf006fc127c01bf0325006fc32bc01bf0ca1006fc1ba401bf0511006fc24bc01bf0983006fc23fc01bf0931006fc037c020f0107008cc3094023302ed008cc31cc02330219051e4041e05ee0107863e817ca01bf0c0b006fc00bc01bf0929006fc315c01bf049d006fc124c01bf0495006fc14ac01bf0ca9006fc024c01bf02d1006fc2cd401bf0c6b006fc0b4c01bf0765006fc1c6c01bf02cf006fc127c01bf02c1006fc0c9401bf0caf006fc328401bf06e9006fc2cac01bf0a8f006fc324c01bf0511006fc24bc01bf0983006fc126c01bf08ff006fc2adc01bf0931006fc1e2c01bf00df0083c1e54020f08ab0083c03cc020f021f0083c041c02330b2f008cc0c6c023302af008cc1b8c023300c5008cc046402db02f700b6c230c0be5011983d880466184a01198603804660de6093e8083c1ec4020f03c50083c02ec020f052b0083c1e2c020f04ff0083c0c94020f02fd0083c0b2c020f05bf0083c0bc4020f0107008cc3094023307f7008cc011c02330045008cc31cc023303c7008cc084c0669) (ReplayFast.packedGroup 3 0xac1019e4037e05da0c40806ec124c01bb0495006ec14ac01bb071b006ec00bc01bb0499006ec05a401bb0317006ec315c01bb049b006ec23fc01bb092f006ec1e2c01bb04f7006ec0ca401bb0327006ec1ea401bb0535046e4032618ae00c9824d80326188a00c9837780326091e00c9850780326092600c9824a803260a5600c9838d80326005e00c9824c8032602d200c9818b80326125200c9855b803260dfa00c9847f80326125e00c983c58032609ee00c9819480326064e00c9819980326127e00c9808b80326021e00c9806480376096e00dd85d4803760f5200dd829a82372019304930064c1254019305110064c315c019309310064c24a40193049b0064c12740193002f0064c14ac0193))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x493008cc125402330511008cc24c402330929008cc315c0233049d008cc1bbc0233048f008cc037c023300c9008cc0c3402330a0f008cc12340233052b008cc1c6c0233002f008cc126402330169008cc0c5c023304b7008cc2ea4023303c1008cc037402330109008cc01f402330107008cc11b4023303cb008cc0d4c023307c9008cc24940233) (ReplayFast.packedGroup 0 0x8cc302c0233))))
def a3 : List (Nat × Nat) := [(23,0x32f87141fe041), (73,0x197c38a0ae04c02400f2071030810405c010), (100,0x197c38a0be0570260120071030810405c010), (110,0x32f87142e00710308104060029), (111,0xba40f206a033c17c0900420184082021), (131,0xa0030010007f02080ec070020), (139,0x65f0b0031410007f03081780a80500278114040019), (140,0x197c38a0be05702a0120071030810405c010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f58375807d6062201f5841b807d6133205c080f8c124c03e3049500f8c14ac03e3071b00f8c153c03e303bf00f8c075403e3049f00f8c00bc03e30a0f00f8c123403e3092500f8c24a403e30ab700f8c315c03e3049b00f8c126403e306fd00f8c23fc03e3092f00f8c1e2c03e304f700f8c1f5c03e301d700f8c125c03e3016100f8c045403e300c900f8c1d9403e3016900f8c127403e302ed00f8c008c03e306eb00f8c2a3c03e300bf00f8c152c03e301f101a74008e1816002380b18008e02aa002382a78008e0a22002382a38008e04ba002383818008e060e002381358008e04be0023831a8008e0666002383718008e0756002382948008e004606aa80f8c0bb403e3002f00f8c283c03e3048d00f8c249403e3092900f8c124c03e3049500f8c2adc03e30c5700f8c126c03e3052b00f8c1c6c03e3049900f8c1bf403e3054f00f8c23fc03e3092f00f8c1e2c03e304f700f8c075403e3049f00f8c1f5c03e3016300f8c127403e3093100f8c0ca403e3032700f8c144403e3030300f8c319c03e308dd00f8c2bcc03e306c101994075e092601d7824a8075e0a5601d7838d8075e005e01d7824c8075e02d201d781e68312203ab0c0b00eac153c03ab03bf00eac00bc03ab0a0f00eac123403ab092500eac24a403ab049300eac125403ab051100eac315c03ab049d00eac032403ab076500eac151c03ab06ef00eac123c03ab052b00eac1c6c03ab049900eac05a403ab0c6b00eac0c5c03ab0ab700eac126c03ab06fd00eac23fc03ab092f00eac1e2c03ab04f700eac24c403ab078900eac1e1c03ab01cd00eac0bb403ab01d100eac074c03ab049700eac201403ab015900eac020403ab02f700eac17cc03ab0bb500eac101c03ab01d500ebc319c03af025b00ebc1c3403af0c4700ebc15dc03af016d00ebc1a6c03af0273033040756181601d582108075605da01d5849480756092601d5824a807560a2201d5862b80756093a01d582a380756126201d5819480756151e01d5848b807560ea201d5834d8075613820b9c80e9c302c03a7049300e9c125403a7076500e9c24a403a7032900e9c144403a702d700e9c1efc03a70c2d05474074618ae01d1824e80746125201d1819480746092601d1824a807460a5601d1838d807460a2201d181e680746079201d181e580746092e01d181a780746067a01d1822c8074605ae01d184a780746185a0a8e80e6c302c039b002f00e6c283c039b048d00e6c2494039b054f00e6c24a4039b049300e6c1254039b0ab700e6c315c039b049b00e6c14ac039b071b00e6c1264039b06fd00e6c23fc039b092f00e6c1e2c039b04f700e6c1444039b01b500e6c125c039b045900e6c0b5c039b01c500e6c0f1c039b03c900e6c0f2c039b035300e6c0d3c039b033d00e6c1b54039b05f100e6c253c039b043300e6c11ec039b097500e6c2a3c039b02a900e6c0a2c0b5d01c581df8071609d601c584888071602b201c5808e80716023e01c58305807160f2a01c5809981c4a036b052b00dac1c6c036b049900dac1e24036b078700dac0f34036b080500dac056409d501a5818b80696125201a5824980696092a01a5855b8069618ae01a5824d806960a5601a5838d80696005e01a5824c806960dfa01a583ff8069611420bdc80b6c101c02db042100b6c20e402db023900b6c25d402db028d00b6c13d402db056d00b6c113404b101198295804660f160119827b8046602e60119834b804660d16011982b7804660622011984558046605e20119808e804660f4e0119804781aba01930c0b0064c1bbc0193048f0064c303401930a0f0064c1234019304930064c12540193052b0064c1c6c0193002f0064c1264019301690064c0c5c019309290064c2adc01930c570064c126c019306fd0064c23fc0193092f0064c1e2c019304f70064c1274019309310064c0ca4019303270064c144401930c450064c0324023300df008cc046402db041f00b6c05b4034b02f700d2c2ed4034b040700d2c065c034b054f00d2c2494034b019d00d2c127c034b075100d2c1bac034b0a8f00d2c3264034b042d00d2c1164034b029d00d2c1d7c034b056900d2c091c034b099300d2c1684034b017300d2c115c034b068b04ba406760926019d824a806760fae019d80af806761256019d848e82372032f040700cbc107c032f0c4500cbc24a4032f049300cbc1254032f0ab700cbc1bf4032f08ff00cbc14ac032f092f00cbc1e2c032f04f700cbc24c4032f032900cbc0c9c032f071b00cbc1a24032f018700cbc127c032f00e300cbc0c04032f017700cbc2454032f08dd00cbc244c032f068b00cbc0bc4032f0b2b00cbc24ac032f031100cbc22ac032f048100cbc0444032f009503544038e092600e3824a8038e0a5600e3838d8038e093e00e3818b8038e0dd600e384b98038e011a00e3848e8038e01da00e380638038e05be00e382408038e01c601978048818da030f0c0b00c3c24c4030f040700c3c1a24030f097700c3c24bc030f049300c3c1254030f051100c3c1d44030f077b00c3c2a3c030f083904ba405d6181601758203805d6125e01758498805d609260175824a805d60a560175838d805d60a22017581df805d6078a017582a7805d6093e01758344805d60ef6017583a8805d612ee017584ba805d610720a8e80b6c302c02db049300b6c125402db051100b6c24c402db092900b6c315c02db049d00b6c1bbc02db048f00b6c037c02db00c900b6c126c02db0c4500b6c0c3402db0a0f00b6c123402db052b00b6c1c6c02db002f00b6c126402db016900b6c31ac02db0ab700b6c1bf402db08ff00b6c24bc02db078b00b6c13dc02db016f00b6c11b402db016d00bac1f2402eb092500bac01bc02eb007100bac0f1402eb046300bac0d4c02eb049f00bac1d3c02eb082d00bac06a40865016f8070805be0212016f8232805be18c2062080b6c302c02db0a0f00b6c123402db010700b6c11b402db071900b6c0d4c02db07c900b6c249402db03cb00b6c2b040679) (ReplayFast.packedGroup 3 0x31700f8c30cc03e3015900f8c11b403e3010700f8c143c03e302f700f8c17cc03e30bb500f8c0d4c03e303cb00f8c101c03e3041900f8c102403e3033d00f8c2c0403e3083704bb40756181601d5850780756091a01d5824980756092a01d58295807560e3601d5801780756093201d580b480756062e01d5849480756156e01d5862b80756093601d5837e8075611fe01d58497807560f1601d5827b807560a9e01d5849280756077e01d580ea807c6093e01f183eb807c6022a01f180ac807c602aa01f180b1807c603e201f580e2807d616c601f58083807d6075201f581dc807d6079601f5817b807d60be601f585da807d606a601f58032807d60d7601f58308807d6067a01f58203807d605e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8ff0103c24bc040f078b0103c13dc040f03290103c0c9c040f07190103c0424040f09350103c2374040f00bf03a2407d6181601f58212807d6081201f582a9807d6065201f5817b807d60be601f58203807d6083201f5847b807d6160201f5832b807d612ee01f58542807d612f201f580ef807d6058a0baa80f8c302c03e303c500f8c05a403e3) (ReplayFast.packedGroup 1 0x103c0f2c040f03c50103c124c040f04950103c14ac040f071b0103c00bc040f04990103c05a4040f0c570103c126c040f))))
def a4 : List (Nat × Nat) := [(17,0x35885fc1fa0e106a033c1920b6057028012008003c81d80bc05401f00e005c010), (100,0xcbe1c505f02b8120071030810405c010), (113,0x32f95501f00e406403141700b0054829010c08404001c40c2054028013c08a020), (140,0x6b107202e01600a9052026410e08003f81c40c805e027812407c037), (182,0x7c83c81c80de068033c19a0b005682a411c08b), (183,0x197c38a14104001c40dc06102f0140060020), (186,0xcbe1c505802b41520990480104072010), (195,0x32f87141f20b705802b4152099), (203,0xcbe5540e282dc1600ad054826410007f038818409e020), (206,0x32f831410007f03c81c40dc06102f01500a004f02280f806e020), (210,0x32f87140e205002080f8060020), (218,0x6b107f030010007d03701900bc05402080f806e020), (226,0x6b106002000fe06e03201780a804101f00f006e020), (230,0x32f87141f20e105b02b812008002080b8040010), (232,0x197c38a0f907082b814009002080f405c010), (233,0x197c38a0fd07c833c140060), (234,0xcbe1c505f02d815c090038810405c010), (235,0x32f87142fe07d03c81c4082038), (248,0x6b107203501800be05b82b812008403f81e40e206402a013c08203e01b00b8040010), (250,0x1c507c03901a80be05d82dc15c0ad04f82501200840388104074031), (259,0x65f0e281e40e2041018008003a019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d300fac00ec03eb004100fac07c403eb04a700fac13e403eb07e900fac250c0f2901f18605807c60f1201f18288807c6091601f1837c807c61352098680f4c302c03d3049300f4c125403d3052b00f4c1c6c03d3002f00f4c126403d300c900f4c01cc03d3005700f4c0c9c03d3032900f4c315c03d3049b00f4c02ec03d301a500f4c0bb403d3016900f4c24a403d3049d00f4c31ac03d30ab700f4c1bf403d308ff00f4c24bc03d3078b00f4c13dc03d3093100f4c1e2403d306eb00f4c237403d30b2b00f4c06c403d301e900f8c058403e3010500f8c182c03e3060d00f8c23b403e30add00f8c007c03e309870245407a6092601e9824a807a60a5601e9838d807a6156e01e98497807a611fe01e98494807a600ae01e98017807a6093201e98039807a618ae01e9824d807a602d201e98617807a6093e01e983c5807a609ee01e9837e807a6064e01e98194807a6017601e980ea807a6083a01e98595807a6034a01e98176807a6093a01e98498807a618be01e98604807a60c0601e9829a807a6092e01e985ee807a607c601e980e9807a60fd201e98576807a6008201e98639807a6188601e981a0807a6080a01e9813782eb203ab007300eac015c03ab016900eac153c03ab03bf00eac028403ab060d00eac1fec03ab015500eac058403ab03a900eac2be403ab0c0903ca40286023a00a1808f802860f2a00a1838980286026600a183ef80286014201d58079807560d62060a80d8c302c0363016900d8c1bf40363051100d8c118c03630a3d00d8c15ec0363054f00d8c0b94036300bf00d8c04740363011f00d8c1e540363071300d8c04cc036307df00d8c0284036300f300d8c1ac40c1500bf81df802fe0ff200bf81d481fea017700bf005dc02ec11b900c9860580326092600c9824a803260a5600c9838d80326005e00c9824c8032602d200c9849480326156e00c9862b80326093600c9837e8032611fe00c98497803260f1600c9827b80326093a00c98498803260a2200c98064806c60eca01b180ea806c60aa601b180f8806c6093e01b1820e806c6036201e98175807a6147a01e98176807a6037601e980dc807a6066601e9819e807a6078601e981d0807a6079601e980f4807d6092e01f58108807d600de01f58083807d6122201f580fa8084e010a021381838084e04c2021382fb8084e07aa06e28108c302c042302d70108c1164042303530108c3074042306d50219407a6181601e980d8807a6092601e9824a807a6019201e983b2807a60a2201e980ea807a6126201e9862b807a6093a01e98494807a6147a01e980dc807a6067a01e981e5807a6037601e98199807a6078601e98176807a605d601e98295807a60e3601e980f8807a6093e01e982a9807a60a8e01e98017807a6093201e980b4807a618d601e9818b807a6156e01e9824d807a60dfa01e9847f807a6125e01e983c5807a609ee01e98194807a6064e01e98106807a600de01e981a9807a6183a01e98204807a6086601e980d4807a60b2201e980c5807a612ee01e980e8807a612ea01e98465807a6175201e9838c807a602120c5e80e8c0afc03a301e90496406c603aa01b18249806c6092a01b18295806c60e3601b180f8806c6093e01b1820e806c6019201b183b2806c6005e01b1824c806c602d201b1818b806c6125201b1855b806c618ae01b1824d806c60dfa01b1847f806c6125e01b183c5806c609ee01b1824e806c6068a01b183e4806c6036201d1819e80746079601d1801a8074603a2021181368084603ea021181e0808460696021181088084e092e0213864b8084e05ee021380c382ed204230c0b0108c09b4042309290108c124c042304950108c1444042304590108c0b5c04230b470108c1a7c151d01f58295807d60e3601f58106807d6122201f5824b807d60636070080e8c0d1403a3033d00e8c00d403a3002f00e8c1f2403a30c5700e8c0ccc03a3057f00e8c0f0c03a101b18605806c6005e01b183e4806c603aa01b18249806c6092a01b18295806c60e3601b180f8806c6093e01b1820e806c60aa601b18494806c60a2201b1862b806c6093a01b18064806c60eca01b182a3806c60dde01b18247806c6093201b180b4806c618d601b1818b806c6156e01b1824d806c60dfa01b1847f806c6125e01b183c5806c609ee01b18194806c603ea01b18199806c6173a01b181e1806c603a201b180d880846041a0211824b8084608b20211816b80846085e021182e680846173e021184ba808460556021182378084611ca021182d58084611aa021185478084605060211812180962041b03cd0106c2d24041b0159003f40746092601d1824a807460eca01d1849480746156e01d1862b80746093601d18295807460e3601d1801780746093201d1837e8074611fe01d18497807460f1601d1827b80746093a01d180e88083603a6020d803f80836092e020d80ac82d2203eb0c0b00fac24a403eb049300fac125403eb051100fac127403eb076500fac151c03eb01bd00fac29f403eb01d300fac1c34151d01f18605807c603aa01f18494807c6092601f1824a807c60a2201f1862b807c6093a01f18064807c60eca01f182a3807c60dde01f18247807c60a5601f1838d807c6005e01f1824c807c602d201f1824d807c611fe01f18497807c6156e01f18498807c6078a01f180f8807d605da01f5851e807d6068a01f5862c807d6173a01f5801a807d602c601f580eb807d6083601f5819e807d6092e01f5813f807d6085e01f5853e807d6129a01f58202807d60ba601f58375807d607f601f58564807d601da01f58131830c203e30c0b00f8c0c7403e301d500f8c154c03e3049300f8c125403e300c900f8c1d9403e3031700f8c14ac03e3071b00f8c00bc03e3049900f8c315c03e3049d00f8c126c03e3092900f8c23fc03e3092f00f8c2adc03e3093100f8c144403e301f100fac1f2403eb006f00fac28f403eb035300fac06ec03eb01b900fac0ccc03eb065900fac0cf403eb020700fac07d41769) (ReplayFast.packedGroup 3 0xc98498803260f0e00c98064807a600ae01e98039807a6034a01e98176807a603d201f58046807d603ea021180a98084602be021180b08084615de0211862f808460c060211824f80846092e0211804d8084601ce021180e98084617fa021183ca808460076021180f8808460fbe021182538084609f205fe80fac302c03eb032700fac0ca403eb01e900fac023403eb049300fac125403eb052b00fac1c6c03eb002f00fac126403eb00c900fac01cc03eb005700fac315c03eb049b00fac02ec03eb01a500fac0bb403eb016900fac24a403eb0ab700fac1bf403eb08ff00fac24bc03eb078b00fac13dc03eb049d00fac24c403eb078700fac313403eb0c2900fac182c03eb049700fac127c03eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8ff00f4c1e2c03d304f700f4c24c403d3060100f4c037403d306f300f4c263403d306f500f4c03e403d304fb046e40326181600c9819380326065200c9862b80326093600c9805d80326092600c9824a803260a5600c9838d80326005e00c9824c8032602d200c9849480326156e00c9837e8032611fe00c98497803260f1600c9827b80326093a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x49d00f4c124c03d3049500f4c144403d3098100f4c0c9c03d3032900f4c126c03d300bb00f4c14ac03d3071b00f4c00bc03d3049900f4c05a403d3092900f4c31ac03d3) (ReplayFast.packedGroup 0 0xf4c302c03d3092f00f4c315c03d3))))))
def a5 : List (Nat × Nat) := [(80,0x1ac410007f03b81c40dc06402f01500a004f02680f806e030), (93,0xcbe0c5038814409e045), (95,0x6002d810007f03b01b80bc04101f00dc060016), (100,0x32f871417c0ae04801c4082010), (216,0xd620d4067830017c0a004f824011c08403f81c40dc06402a014009e04d02080f8060010), (232,0x3ac1b60be05d826811603a), (234,0x358830016c09003f81c40dc06402f01500a004f026810405e010), (244,0xcbe5d30e285c017c0af0388184082030), (248,0x6b12c0835019e0be050021003c01c), (262,0xd620c004001fc0fa06e03201780a804f02080f8070020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4930001c1254000705110001c0324000709810001c0c9c000703290001c126c000700bb0001c14ac0007071b0001c00bc000704990001c05a4000709290001c31ac00070ab70001c1bf4000708ff0001c1e2c000704f70001c12ac000709310001c00440007051b0001c2884000702f70001c000c03b7097500edc128c03b701c900edc153c03b7007100edc029403b7016100edc317c03b7060300edc302403b7049700edc237403b700ed00edc074c093d00a5824980296092a00a58295802960e3600a5824c80296125200a5847f80296156e00a583c4802960f0e00a5840280296185200a5824b8029603a6049e8001c302c000709310001c124c000704950001c0c9c0007092f0001c23fc0007052b0001c1c6c0007002f0001c126400070c570001c126c0007078b0001c13dc000709290001c2adc000706fd0001c127400070c6b0001c0ca4000700bb0001c0324000705110001c1d94000705470001c0294000700110001c2884000709810001c146c000702f70001c076c000709770001c0b84000702f10001c0c5c000705b70001c05a4000704490001c22ac0007066b0001c28f40007081d0001c0d040007048f0001c0f04000700e90001c1244000706030001c2d44000701090001c0404000703b50001c0e5c000705990001c0204000705150001c1e340007006f0001c000c0423032d0108c1bb4042306eb0108c29f40423070f0108c1094042308770108c1024042304670108c1f140b2501db80b48076e0f1601db82958076e0a2201db80e58076e038e01db81fb8076e12ea01db84558076e0a9e01db82bd8076e062601db808e8076e00e201db81a08076e16c201db83068076e02c206028008c302c0023092f0008c315c0023049d0008c124c002304950008c1444002300c90008c2604002309290008c31ac002309310008c004403b701eb00edc076c042301dd0108c11c4042309770108c072c12e90011860580046014a001184948004609260011824a800460a220011862b80046093a001183b2800460a8e00118497800460192001184c08004618d60011818b800461262001182db8004603ea0011840e800460362001080fac302c03eb047100fac15ec03eb057700fac0fdc03eb053704bb40296181600a5849480296092600a5824a802960a2200a5862b80296093a00a583b2802960a8e00a5849780296019200a584c0802960a5600a5838d80296005e00a5824c8029602d200a5863580296156e00a5824d802960dfa00a5847f802960f1600a5827b80296126200a584d780296131a00a583438029605ee00a5800880296147a00a58623802960af600a582bb802960a9e00a581728029607fe00a5803880296017e00a582af80296023a00a5818981e52002302f30008c124c002304950008c1d94002303270008c0ca400230c570008c126c002300bb0008c14ac0023071b0008c00bc002304990008c05a4002303170008c23fc0023092f0008c1e2c002304f70008c0d0c002303c90008c0044014b006f0052c029403eb08dd00fac141c03eb07b500fac03e403eb010300fac0ebc0c3900a5860580296092600a5824a802960a5600a5838d80296005e00a5824c8029600de00a58494802960a2200a5862b80296093a00a582a380296064e00a5819480296093600a5805d8029602d200a5855b802960dfa00a5847f80296125e00a583c58029609ee00a581808029609f600a585478029602c200a5812d8029618b600a5842c8029618ba04968008c20740023048f0008c1244002303c90008c0bcc002302f50008c124c002304950008c14ac0023071b0008c00bc002304990008c05a400230c570008c126c002308ff0008c24bc0023078b0008c13dc002304ab0008c1274002309310008c0ca4002303270008c1bb400230c870008c078c002304a30008c03d400230b4b0008c0424002301030008c04ac002301450008c16240023061d0008c1ef4002303af0008c0eec002304a10008c0204002308610008c0044014b00a500fac125c03eb08dd00fac1ad403eb01d300fac051c03eb06bb024f40286181600a184978028618ae00a1824e80286092600a1824a802860a2200a1806480286130200a184948028618d600a1818b802860a5600a1838d80286005e00a1824c80286126200a1806f80286008200a1824780286092200a180d880286014201f58037807d600e201f58376807d60a9e01f58515807d6188e01f58639807d6066e01f58202807d603ea021182db808460d0e021184128084603c6097680fac302c03eb0a2b00fac07ac03eb073d00fac288403eb01c704bb406c6181601b1817b806c600c201b184d781bca014304930050c1254014305110050c24c4014309290050c315c0143049d0050c037c0143048f0050c12440143092f0050c0324014309810050c0c9c014303290050c126c014300bb0050c14ac0143071b0050c00bc014304990050c05a401430ab70050c1bf4014308ff0050c1e2c014304f70050c12a4014301e90050c058401430c4d0050c182c0143060d0050c125c014300a100d8c0c040363008d00d8c2a3c036301b100fac1e5403eb013300fac04d403eb06e500fac1bb403eb0c470646406c6181601b1818f806c602d201b1837e806c60f1201b18288806c6061e01b1808e806c6023601b181f2806c607be01b184ba806c60a9e01b18389806c6046e01b1814c806c6147a01b1809b806c607b601b181eb806c6191605ba8050c124c014304950050c14ac0143071b0050c2adc014308ff0050c24a401430c570050c126c0143002f0050c1264014306fd0050c24bc0143078b0050c13dc014301690050c0324014305110050c24c40143049d0050c037c014301e90050c058401430c290050c127c01430c4d0050c125c014304590050c1834014300410050c0c9c014303290050c02ec01430c6b0050c1bac014308dd0050c06c4014300a100fac31cc03eb033700fac153c03eb042300fac101403eb08e900fac1eb403eb06e300fac1d8c1155) (ReplayFast.packedGroup 3 0x3d00e24004618160011824980046092a00118288800461262001184978004612520011862b80046093a001186358004601920011800880286064e00a1819480286093600a1805d802860a5600a1838d80286005e00a1824c8028602d200a1855b802860dfa00a18050807a6034a01e98631807a600de01e98038807a60a9e01e9851e807a6103a01e981a3807a603d2020382048080e021e0203808b8080e065a0203820d8080e03b6020385398080e03c6020380ff8080e030a097680edc302c03b7042900edc102403b70a2100edc080c03b701c900edc0aec12e9001186058004613020011817b8004600c2001184d780046068200118231807d200070c0b0001c24bc00070c570001c12740007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4950001c14ac0007071b0001c00bc000704990001c05a4000709290001c2adc00070c570001c126c000706fd0001c23fc0007092f0001c1e2c000704f70001c1274000709310001c1e24000707870001c1444000700110001c000c014304a70050c122c014301f10050c261c014303cb0050c28f401430af30050c153c014306f70050c01c40143) (ReplayFast.packedGroup 0 0x70c0b0001c124c0007))))
def a6 : List (Nat × Nat) := [(1,0x65f0e282f8140090038810403c010), (82,0x32f87142fc0fe067828010006e030017807c037), (216,0x174c1e40ee07202f815e08e04201c4082031), (237,0x3f41e40e406782f81760b705782a810803a), (250,0xee06f02f81600af050027c11c084)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1817680286008e00a180368028602c200a1842c80286185200a1824b8028603a6049e801cc00fc007303cb038c4004600c6001181938004606520011862b8004609360011805d8004609260011824a800460a560011838d80046005e0011824c8004600720011803a8069200070c0b0001c0c9c000703290001c315c0007049b0001c02ec000704930001c12540007052b0001c1c6c0007002f0001c1264000701690001c24a40007049d0001c31ac000703170001c23fc0007092f0001c1e2c000704f70001c24c4000705110001c0324000709810001c0044000700750001c01bc000700710001c153c00070b4f0001c0bdc000700030050c0eb4014303b50050c0f34014303c90050c125c014300a10074c07cc01d301eb0074c288401d301db0074c0bc401d301c90074c0d3401d308ab0074c03a416a100a18605802860a9e00a185a7802860b6e00a181a880286068600a183f780286083200a1820480286182600a180ff80286031e04328001c302c000704930001c1254000705110001c03240007092f0001c315c0007049d0001c2604000709310001c24a400070c6b0001c14ac0007071b0001c00bc000704990001c0044000700710001c153c00070b4f0001c0bdc0007006f0001c01d4000700030050c0bb4014303270050c0ca40143049b0050c02ec014301690050c0c5c014308ff0050c1e2c014304f70050c0284036301e900d8c1c640363010900d8c317c0363060300d8c02940363049700d8c0c44036301db00d8c29cc036301eb00d8c0794036301e300d8c16dc0363034300d8c25d40363097700d8c1064036301b100f8c147c12dd01e98605807a60a2201e9824e807a6130201e982a7807a6169e01e98295807a60e3601e981e0807a6078a01e9824f807a6036201e982db807a6068201e9844d807a614c201e980e4825d20363040900d8c1a1c036308cb00d8c079412e900a1860580286092600a1824a802860a2200a1806480286125e00a1862b80286093a00a184c080286126200a184948028618d600a18295802860e3600a1801780286093200a180088028600e200a182a780286169e00a1817b8028600de00a1803a80286000600a1817680286141e00a183b480286064e00a1819480286093600a1805d8028602d200a1847f802860f1600a1827b80286156e00a183c480286068e00a1837680286092200a1824780286131200a18050806c6131a01b18343806c606a201b18179806c6014a01b18084806c6020601b18087806c60e3201b181d7806c6078601b182aa806c6103601b1846e806c6036e01b180dd806c6095e01b1847081d92014b00bb0052c124c014b04950052c1e2c014b052b0052c141c014b04fb046e40286181600a1817b8028602d200a1818b802860f1600a18295802860a2200a182db80286096e00a180f580286078200a18510802860e3200a180e480286021200a184558028601d206028008c302c002300030008c0bb40023092f0008c315c0023049d0008c124c002304950008c1444002300c90008c2604002303270008c0ca40023049b0008c02ec0023052b0008c1c6c0023002f0008c1264002301690008c24a400230c6b0008c2adc002306fd0008c23fc0023078b0008c13dc002309310008c0694002302f70008c0184002309af0008c28b400230b4f0008c0d340023054f0008c0f1c0389000386058000e125e0003862b8000e093a000382498000e092a000382888000e0192000384c08000e064e000381948000e09360003805d8000e0a560003838d8000e005e0003824c8000e02d2000384948000e18d60003855b8000e0dfa0003847f8000e0f160003827b8000e1262000380018004600ea0011800880286034a00a1817b8028600c200a184d780286145a00a185a780286069a00a182a780286078e01c48008c302c002304930008c12540023052b0008c1c6c0023002f0008c1264002300030008c01d40023092f0008c315c0023049d0008c1444002300c90008c2604002301690008c24a400230c6b0008c2adc0023049b0008c1bf4002308ff0008c1e2c002304f70008c24c40023003b0008c004401430b4f0050c0bdc0143006d0050c058401430c4d0050c30a4014304970050c074c093d006d8193801b60652006d805d801b611fe006d8249801b6092a006d8295801b6125e006d83c5801b609ee006d8494801b6156e006d838d801b618be006d8301801b6092e006d80e9801b6093e006d8617801b601da08dc8008c302c002300030008c00d40023003b0008c124c002304950008c14ac0023071b0008c00bc002304990008c01d4002302eb0008c24bc00230c570008c1274002305110008c0324002309810008c05a4002309290008c31ac00230ab70008c126c002306fd0008c23fc0023078b0008c13dc002309310008c153c002303bf0008c0294002301590008c0554002301570008c0584002300110036c2e7400db08210036c028400db00810036c0bdc00db00610036c26bc00db051b0036c28b400db04710036c0bcc00db034d0036c0bc400db03a50036c21cc00db0033003640286181600a1849480286092600a1824a802860a2200a1862b80286093a00a183b2802860a8e00a1819380286065200a1824d80286017600a18295802860e3600a1801780286093200a180b48028611fe00a18497802860f1600a1827b8028600f600a181e6802860c0600a1824b8028603a600a1813f80286093e00a183878028601da06ea8008c302c00230c570008c12740023002f0008c126c002308ff0008c124c002304950008c14ac0023092f0008c1e2c0023071b0008c1264002304f70008c24a400230ab70008c1bf4002301690008c0294002301610008c0564002303bf0008c1444002309810008c0c9c002303290008c02ec00230c6b0008c24c40023048f0008c06c4002304910008c1b0c002300810008c317c002306030008c1bb4002303c90008c125c00230a2b0008c1bd4002301d30008c07cc0023049f0008c03bc0de5) (ReplayFast.packedGroup 4 0x787006dc023401b70735006dc129401b70489006dc1e2401b70017006dc006401b704e3006dc134401b7001b006dc028401b70011006dc24a401b7049d006dc31ac01b70ab7006dc1bf401b70931006dc144401b701a5006dc01c401b700e9006dc17d401b702df006dc188c01b702e7006dc0f0c01b70149006dc1d9401b7016f006dc045c01b7088d006dc1c6401b700db00d8c0c7c0363068300d8c0edc036303cf00d8c0c24036306e300d8c0874036301b100f4c0bec03d3026500f4c168403d3058700f4c165403d3024900f4c093c03d309a900f4c16ec03d30a1f00f4c0774184501b18605806c605ce01b182ea806c60b9201b180d6806c608c601b182c8806c605ca01b182fb806c6060e01b180c7806c6087a01b182d4806c60842080c80a4c302c0293054700a4c0b5c0293025d00a4c32ac0a8100e980a4803a601b200e98318803a608ca00e9818f803a60eca00e9816b803a60cea07968046c0ca4011b03270046c2cac011b008d046e4025e09260097824a8025e012e00e981f0803a611ba00e983a481e52019300fd0064c04340193087b0064c1ccc019307ed0064c1c7c019307590064c2374019300990064c1cdc0193039f005a4028600c600a1819380286065200a1862b80286093600a1805d80286092600a1824a802860a5600a1838d80286005e00a1824c8028602d200a1849480286156e00a1837e8028611fe00a18497802860f1600a1827b80286093a00a1803780286034a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc570055c126c015700030055c018c0157002f0055c1264015701690055c317c015704970055c24bc0157078b0055c13dc015708dd0055c24cc0157049f0055c1164015700bb0055c180c015707490055c2f74015703df0055c12ac015704a30055c0c44015706010055c02ac01b700af006dc0c5401b70535006dc029401b706eb006dc119c01b7) (ReplayFast.packedGroup 1 0x1570c0b0055c124c015704950055c14ac0157071b0055c0c9c015703290055c23fc0157))))
def a7 : List (Nat × Nat) := [(1,0x197c38a0be04801c4082010), (8,0xcbe1c5038810403e011), (28,0xa003000fe04101c00c003a011), (54,0x32f87142e00cf05002000fe071030013c07c030), (70,0x197c38a005), (75,0x32f85c018a08003f81c40d20640238114060011), (80,0xcbe1c50388104076011), (82,0x197c2e00e406282000e206e027811406002d), (85,0xcbe1c50b802f8120071024010404000f), (100,0x65f2aa05c418a08403701780a004f02280c0040011), (164,0x1fa0f907903a01c20d4067832418a088)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9290003c1274000f0c6b0003c0234000f0ab70003c1bf4000f08ff0003c24bc000f078b0003c13dc000f05110003c03fc000f01610003c03f4000f01030003c043c000f00070077c0f0c01df03c10077c03a401df07170077c188401df04650077c1b8c01df07130077c0c1c01df009d0077c0c2c01df03d70077c17d401df06310077c0b8c01df031b0077c19dc01df030f0077c25d401df02370077c0a6401df07a50077c16c401df06ed0077c093401df024b0077c124401df04bd0077c177401df048f0077c063c130900e98605803a608b200e98249803a6092a00e983c3803a6094a00e98494803a6125e00e98288803a60eca00e980e9803a60a8e00e9816b803a604f600e985a3803a618e200e982f5803a6103200e984fa803a613f600e98184803a60daa00e980dc803a6130200e98343803a60cf600e981b3803a60dc200e9817981f82000f0c0b0003c043c000f00fd0003c0424000f04590003c018c000f05110003c1c64000f00390003c0f24000f06250003c17d4000f00070074c027401d306a50074c1d9401d305470074c0b5c01d3027b0074c2d1c01d30c710074c17ac01d306e10074c1b6406cd00e5822d80396011a00e5824980396092a00e583c3803960f1200e5826b8039609aa00e5826e80396014200e580088039600c600e5819380396065200e5862b80396093600e5805d803960a5600e5838d80396005e00e5824c8039602d200e5849480396156e00e5837e8039611fe00e58497803960f1600e5827b80396078a00e58076803960c0600e580848039602c200e5808080396021e00e5809580396007200e5861980396121e00e58618803960d0a00e58038803960dfe00e58066803960c5200e5835980396028e00e58099803960d7600e585ee80396077600e5835b8039610f2067e8066c0f14019b04930066c1254019b052b0066c1c6c019b002f0066c1264019b01690066c0f34182d00ab8001802ae00c600ab8249802ae092a00ab8295802ae0e3600ab8017802ae093200ab80b4802ae125200ab847f802ae125e00ab855b802ae065200ab8193802ae0dd600ab846e802ae015600cd80848033602c200cd807e80336021e00cd80a280336019a00e5824f80396078a00e58072803a6092e00e981e68306a01cb0c0b0072c315c01cb04930072c125401cb052b0072c1c6c01cb002f0072c126401cb00630072c042401cb049f0072c0f1401cb00390072c1e1c01cb049b0072c023401cb07350072c129401cb00110072c127401cb09290072c24c401cb05110072c039401d302ed0074c011c01d300430074c1d9401d305470074c097401d307030074c09ac01d308190074c26a40dc100e5860580396064200e5800880396014200e5862b80396093600e5800b80396011a00e5824980396092a00e583c3803960f1200e5800c8039609aa00e58295803960e3600e5801780396093200e5803180396021200e5824f80396078a00e5801c803960d0a00e5855b80396125e00e5847f80396125200e580b480396185e00e5809580396021600e582338039609b200e5826e803960e6a00e5800d80396093a00e5805980396016200e5819380396065200e5805d803960dfa00e583c58039609ee00e58254803960a2200e58610803960f6600e5838c803960eca00e5833e8039605f600e581d480396076a00e581db80396077200e582a38039604ba00e580748039603d200e580a3803960c2200e5822f8039609fa00e58072803be060e00ef8099803be115600ef8381803be01de01eb81f4807ae0bb201eb8315807ae043e01eb8209807ae081e01eb820a807ae081a01eb8164807ae096201eb8259807ae090601eb8260807ae098601eb8263807ae090a01eb8264807ae090e01eb8265807ae099a01eb8267807ae098a01eb8128807ae096a04be80f4c058403d3063100f4c044403d3079500f4c03cc0d6900ef8605803be0eca00ef812e803be064200ef818b803be0f1600ef83c4803be0a5600ef818f803be028e00ef82d0803be0c2200ef822f803be062a00ef8188803be01de01e9827e807a601ca01e98189807a6026601e98455807a60ac201e9847c807a60c5601e9810f807a60c1e01e982c3807a605c601e980f4807ae13f201eb80dd827ea03d30c0b00f4c05dc03d3099900f4c1a5413e901b18605806c60df601b18406806c61302098c8074c04ac01d3078b0074c14ac01d3030b0074c09d401d306e50074c1acc01d301470074c04cc01d304fd030840336181600cd837580336092600cd824a803360f0e00cd862b80336093600cd8046803360e6a00cd825280336091200cd83c480336002e00cd800c8033609c600cd826d80336014200cd80088033600c600cd819380336065200cd805d803360a5600cd838d80336005e00cd824c8033602d200cd849480336156e00cd837e80336095200cd824e8033611fe00cd8497803360a2200cd84e48033608b200cd806d80336034a00cd803880336019a00e983b2803a60a8e00e98134803a605ae00e9812e803a6180a00e982ec803a608f200e9813f803a6159600e98406803a60de200e981e0803a6091e00e9801c81a4a019b0c0b0066c0c84019b04590066c0c74019b08dd0066c1bac019b04930066c1254019b07890066c262c019b048d0066c14ac019b078b0066c13dc019b01170066c1884019b04650066c0c1c019b06330066c0c2c019b00cd0074c02b401d305590074c0f4401d305f50074c18c401d302df0074c1a0c01d303dd0074c22ac01d3082f0074c18fc01d306f10074c12f401d3024d0074c092401d3048f0074c1bb401d3095904c24036e18ae00db80178036e139200db824e8036e05da00db80238074a015703290055c0c9c015708dd0055c000c015700630055c124c015704950055c14ac0157071b0055c00bc015704990055c05a401570c570055c126c015708ff0055c24bc0157078b0055c13dc0157049d0055c317c015709330055c125c0157049f0055c02ac01b702ed006dc011c03a5) (ReplayFast.packedGroup 4 0x783c58001e09ee000782548001e1262000783c48001e0f0e000782888001e0162000780598001e00360007800b8001e0e6a0007800c8001e094a000782708001e09a60007826a8001e09be000782448001e1316000782468001e0156000781808001e08b6000785478001e01ca0007824f8001e13920007806d8001e0642000780d28001e00e2000780038026e0c02009b83018026e014a009b83e88026e0ec2009b818a8026e0c72009b81888026e013e009b804d80366115600d981f48036601b2010b80d88203a01b3052b006cc1c6c01b3049f006cc116401b3041d006cc0aac01b300d90085c16a4021705ad0085c09c40ec90101860580406091a010182488040609760101825b804060972010184c08263201b30c0b006cc116401b30301006cc0c3401b30621006cc233401b300d90080c18c4020305f50080c0c6c020306770080c0b8c020305a90080c0c14020305590080c1674020302770080c256c0203024f0080c03bc020306ed0080c10a4020302bd02d0403be181600ef8246803be092200ef825e803be097600ef825b803be13d604b88003c302c000f04930003c1254000f052b0003c1c6c000f002f0003c1264000f00630003c0c9c000f03290003c315c000f049b0003c02ec000f049f0003c036c000f01a50003c01c4000f09c90003c1164000f03010003c2a3c000f045b0003c1e24000f07870003c1294000f04890003c262c000f048d0003c0284000f00110003c05a4000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7805d8001e09260007824a8001e0a560007838d8001e005e0007824c8001e02d2000784948001e093a000786358001e011a0007855b8001e0dfa0007847f8001e125e) (ReplayFast.packedGroup 0 0x786058001e0006000780508001e00c6000781938001e06520007862b8001e0936))))
def a8 : List (Nat × Nat) := [(3,0x197c38a0be04801c408200f), (102,0x32f87142e207d03c81c4092041), (109,0xcbe1c507c8104042011), (116,0xcbe5550e284b023811a07e83e419e0cd05f02380c003a01800b805002000f006002200a), (119,0xc6c5d1077026411c08401b00b8058028), (128,0x18d8ba20f2072033c17c08e04200b8058028), (244,0x6b10b882000fe07a03c81c40dc06402f013409402a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x118295800460e3600118017800460932001180b48004605da001180018004605fa0011855b80046125e0011847f800461252001186198004602c2001180368004600f60011802e8004600ae001181e28004603ae0011824b8004602c6001180ab800460a22001183b2800460a8e0011800380046064e001181948004601760011863580046062e00118046800460dfa001183c58004609ee001184988004606020011822d8004601da00118547800460c0a001186188004604b600118182800460dfe0011838180046060e001181318004608720011821a80046114600118309800460b2e00118189800460266001180518004607da001181de8004607560011808a800460a9e0011864f8004600220017829f801aa0023054f0008c0044002f0037000bc0cd4002f02090199400461816001180ae8004602b600118176800460f120011800680046007a001180088005e016a0017831b8005e05be001781cc8005e0ae2001786138005e05c209768008c302c002303010008c052c002300990008c02440023063b0008c19e40023070b0008c035c002302e10008c18a4002309770008c1ab4002305710008c0ba4002305750008c15e4002303450008c0d1c0023081301a140036066a000d819680036041e03328003c0c9c000f03290003c315c000f049b0003c02ec000f04930003c1254000f052b0003c1c6c000f002f0003c1264000f01690003c1274000f09290003c23fc000f092f0003c2adc000f00630003c0694000f02ed0003c011c000f00db0003c01b4000f049f0003c05841865000381938000e06520003862b8000e09360003805d8000e12520003824e8000e18d6000380468000e09260003824a8000e156e000382958000e0e36000380178000e09320003837e8000e11fe000384978000e0f160003827b8000e1262000383c48000e0f0e000380018001e00c6000780088001e01420007800380036002e000d807f8003601fa000d808180036021a000d808780036001a0019818080066151e0019800c8006e093e001b84e48006e01b6001b80d28006e170a001b82fe8006e0d72001b80648006e1176001b83908006e00e6001b804c8006e013a001b805a8006e0d4a001b81cf8006e09aa00e8800cc302c0033000d000cc0c0400330a8f000cc005c0033012b000cc043c003300fd000cc058400330109000cc028400330011000cc018c00330327000cc0ca400330c57000cc126c003300bb000cc124c00330495000cc14ac0033071b000cc00bc00330499000cc05a400330929000cc127400330c6b000cc2adc003306fd000cc23fc0033092f000cc24c400330511000cc0f14003300ed000cc033400330c33000cc243c00330c31000cc125c00330071000cc1d9400330547000cc096c00330019000dc17f400370719000dc0274003703b9030940066181600198176800660086001983818006604c60019845f80066086e0019821c80066115a001981ad8006606ba0019856a8006614e601da8006c302c001b00170006c0514001b012b0006c040c001b01610006c0284001b00110006c018c001b04930006c1254001b052b0006c1c6c001b002f0006c1264001b01690006c24a4001b0c570006c1274001b0c6b0006c2adc001b049b0006c1bf4001b08ff0006c24bc001b078b0006c13dc001b09310006c0ca4001b03270006c1444001b06eb0006c2374001b00190006c127c001b03c50006c30bc001b00730006c01c4001b000d000dc0bb400370047000dc010c00370077000dc1d9400370c1b000dc151c0037025d000dc125c00370703000dc0c1c00370233000dc09ac0037025f000dc228c00370521000dc27dc003706e3000dc0f74003700f3000dc044c003708ab000dc18c40037045f000dc301c003703ef000dc0eec00370aeb000dc0404003706ed000dc311c00370815000dc22b40037035b000dc23d400370359000dc07cc17fd000d824980036092a000d8295800360e36000d8017800360932000d855b80036125e000d847f800361252000d8031800360652000d81938003611ba000d862b800360936000d80b4800360032000d824f80036185e000d803980036078a000d837580036002e000d809580036021a000d807e800360212000d8050800360176000d8046800360dfa000d83c58003609ee000d824e800360f12000d83c380036162a000d8610800360bfa000d82fd800360e32000d83b28003605be000d805480036001a001b81dc8006e04ba001b805a8006e05fe001b81cd8006e09b2001b833e8006e03d2001b80a38006e0c22001b822f8006e0622001b81838161a00330c0b000cc0ca400330327000cc2374003306eb000cc005c0033010f000cc03f4003300a1000cc018c00330c57000cc126c003300bb000cc124c00330495000cc14ac0033071b000cc00bc00330499000cc05a400330929000cc2adc003306fd000cc23fc0033092f000cc1e2c003304f7000cc127400330511000cc272400330459000cc036c003301a5000cc2c54003305fd000cc29fc0033095f000cc01c4003302df000cc119400330765000cc151c00330269000cc0b5c0033025d000cc18fc003305d9000cc25d400330479000cc09fc00330acb000cc0ddc003305f101bc4005e00c6001781938005e06520017862b8005e09360017805d8005e09260017824a8005e0a560017838d8005e005e0017824c8005e02d2001784948005e156e0017837e8005e11fe001784978005e0f160017827b8005e0c02001783018005e012e0017800b8006611ba001980538006612660019805780066016a0019824f80066016e0019806d817ea002f0327000bc0ca4002f08ff000bc124c002f0495000bc14ac002f071b000bc00bc002f0499000bc05a4002f0063000bc315c002f049b000bc02ec002f092f000bc1e2c002f04f7000bc180c002f0097000bc1804002f0929000bc2adc002f06fd000bc1d84002f009f000bc03b4002f0795000bc127c002f03eb000bc036c002f00b5000bc02dc0bf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5110008c315c0023049d0008c1d94002305470008c0bb4002300030008c0bf4002300070008c0c9c002303290008c126c002300bb0008c14ac0023071b0008c00bc002304990008c05a400230c6b0008c0c5c0023008d0008c2adc002306fd0008c23fc0023092f0008c1e2c002304f70008c0f1400230c330008c0584002301630008c075c0023006d0008c30ec002304970008c0bdc002300570008c017400230011000bc1bac002f08dd000bc0974002f0909000bc1c0c002f0307000bc08cc002f0231000bc09ac002f025f000bc228c002f06e3000bc0f74002f00f3000bc044c002f08ab000bc117c002f03ab000bc005c003300190011c153c0047001b0011c0d3c0047034b0011c10641225001b810a8006e0412001b81a38006e006e0334800cc302c0033052b000cc1c6c00330499000cc144400330547000cc097400330703000cc097c003306e3000cc044c00330155000cc0c7400330329000cc154c00330065000cc19c400330023000cc0bc40033098105fd4005e06260017803d8005e02ba001780ab8005e02aa001781768005e05fa001782958005e0e360017824c8005e093a0017824d8005e0a220017829f8005e026a001780348005e0d9e001783588005e05d2001781798005e002e001982a7800660ff200198368800660a520019801980066184e00b4800bc0bdc002f0c9f000bc2dac002f05cb000bc26040b1d001186058004618ae0011824d80046093a0011824980046092a) (ReplayFast.packedGroup 0 0x230c0b0008c24a4002304930008c12540023))))
def a9 : List (Nat × Nat) := [(1,0xcbe1c505f02400e2041), (3,0xcbe1c5038810407c011), (6,0x5f826012003a0170078030010), (8,0x32f87141200790388180082021), (13,0xbf05b82bc13009002080e8042010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52b0008c1c6c0023002f0008c1264002301690008c24a400230c570008c127400230c6b0008c0c5c00230ab70008c126c002306fd0008c23fc0023092f0008c1e2c002304f70008c12a4002309310008c0ca4002303270008c1444002307650008c151c00230011000bc127c002f01d3000bc125c002f0b49000bc055c002f0161000bc0594002f0c5f000bc0174002f0017000cc154c003300190019c00f4006700330031c1bd400c704b90031c124400c70063003bc1ba400ef0a8f003bc03dc00ef025d003bc150c00ef069b003bc1bfc00ef06e5003bc0c2c00ef0775003bc10fc00ef0441003bc1c1400ef0565003bc328c00ef01ed03764018e1816006382958018e0e360063824b8018e05fa0063824c8018e093a006381948018e0a220063812d8018e0e1a0063834d8018e1042006381858018e0ed6006381238018e0482006381228018e0dfe006385a28018e025e006381078018e0d320063832481bb2007b0c0b001ec0064007b0327001ec0ca4007b08ff001ec315c007b049b001ec124c007b0495001ec14ac007b071b001ec1274007b02ed001ec0044007b049f001ec074c007b0497001ec00bc007b0499001ec05a4007b0ab7001ec24bc007b078b001ec13dc007b0003001ec0bf4007b0929001ec1bf4007b0b49001ec0584007b0c5f001ec0184007b0511001ec1d94007b0547001ec001c007b0317001ec24c4007b06f3001ec018c007b0467001ec096c007b07bf001ec1c34007b069b001ec09c4007b0821001ec1dac007b0241001ec00f400ef09ab003bc0cbc00ef0225003bc10ec00ef057306584018e1816006381938018e06520063847f8018e18ae0063824d8018e09260063824a8018e0a560063838d8018e093a006381768018e00220063824f8018e03a60063824b8018e005e0063824c8018e02d20063855b8018e125e006383c58018e09ee006380018018e05fa006384948018e0dfa006385a48018e02c20063862f8018e00c2006380038018e141e0063825b8018e0922006383798018e0032006380b28018e0a22006383b28018e0a8e006383748018e151e0063807b8018e04ba006382a18018e0d360063837f8018e0616006383ba8018e0e0a006384108018e0dda0063801a8018e041e03408019c302c006703270019c0ca4006708ff0019c126c00670ab70019c124c006704950019c14ac0067092f0019c1e2c0067071b0019c1264006704f70019c0bf4006709290019c1bf400670b490019c058400670c5f0019c0bdc006705110019c1274006705470019c12a4006709310019c1084006700230019c1ba400670a8f0019c03dc0067025d0019c0a4c006705430019c1a6c006709130019c1b940067022b0019c10fc1355002386058008e13020023812d8008e02da002384098008e0d36002384bb8008e0bbe002383b58008e04820023811282f9200370407000dc14fc00370813000dc00340037075105474006618160019800b800660aa6001981938006606520019847f8006618ae0019824d8006609260019824a800660a560019838d80066093a001981768006600220019824f8006603a60019824b80066005e0019824c8006602d20019855b80066125e001983c58006609ee001980018006605fa00198494800660dfa001985a48006602c20019862f8006600ba0019802b8006600c20019817b800660a22001983b2800660a8e001980038006618d60019818b8006612620019837780066069e001981a5800660bca001982f080066091e0019820380066035e001982bc800660032001b819e8006e007a001b840d8006e02fe001b83a88006e12ee001b85478006e03be001b811c8006e02fa05bc800cc302c00330421000cc24a400330493000cc125400330511000cc127400330547000cc24c40033070d000cc28bc151d001786058005e064e001781948005e11fe0017862b8005e0936001782498005e092a001782958005e0e360017824e8005e05da001780088005e093e001780e98005e092e001780178005e0932001780b48005e156e001784978005e0f160017827b8005e00060017817e8005e12520017837e8005e1692001780b08005e18be0017802e8005e00ae001780308005e05ee001780b28005e079a001782888005e0eca001782a38005e000e001786358005e062e001782558005e1262001782a78005e002e001981d58006610c200198251800660032001b83778006e069e001b81a58006e091e001b80c38006e1036001b85ce8006e007a001b81058006e067a001b81a98006e0e1a001b846781ba200330c0b000cc0bb400330a0f000cc260400330215000cc073c0033058f000cc0774003301e7000cc1b7c00330343000cc1bd400330977000cc00d400330b9d000cc20941041001780018005e05fa001780038005e0a9e001781938005e06520017847f8005e18ae0017824d8005e09260017824a8005e0a560017838d8005e093a001781768005e00220017824f8005e03a60017824b8005e005e0017824c8005e02d20017855b8005e125e001783c58005e09ee001784948005e0dfa001785a48005e02c20017862f8005e00ba0017802b8005e00c20017817b8005e02ae001781e68005e141e001786358005e1262001782888005e002e001984c0800660412001980e7800660b1e0019817980066118a0019800d800660dda00ee800bc302c002f0327000bc0ca4002f08ff000bc315c002f049b000bc124c002f0495000bc14ac002f071b000bc1274002f02ed000bc0044002f049f000bc074c002f0497000bc00bc002f0499000bc05a4002f0ab7000bc24bc002f078b000bc13dc002f0003000bc0bf4002f0929000bc1bf4002f0b49000bc0584002f0c5f000bc0174002f0057000bc0184002f02f7000bc055c002f03cd000bc1444002f0765000bc151c002f0007000bc283c002f048d000bc31ac002f06ef000bc12ec002f034f000bc0d2c002f048f000bc061c002f0b9d000bc082c002f0b6b000bc1bb4002f02e9000bc04c400d1) (ReplayFast.packedGroup 3 0x3c10019c31340067061d0019c0c6c006709630019c125c006707df0019c02b4006704590019c2f740067061f0019c1d8c006703070019c1b8c006705a90019c0a4c18710019817e8006602d20019800c800ce083a0033810a800ce103a0033819b800ce065a003381a1800ce04de00338202800ce002e003385d6800ce078206f2800cc283c003302fd000cc05a40033054f000cc0efc00330017000cc12e400330343000cc0cec00330331000cc12440033020f000cc108c0033026f000cc1014003304ed000cc1bb4003308ef000cc0b94003303a5000cc1b8c0033011f03fc4005e062e0017802e81ed200230c0b0008c0bb4002300030008c0bf4002300070008c283c002304930008c12540023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30019c0bf4006700070019c0c9c006703290019c315c0067049b0019c02ec006704930019c12540067052b0019c1c6c0067002f0019c1264006701690019c24a400670ab70019c1bf4006708ff0019c24bc0067078b0019c13dc006703c90019c141c006700f90019c005c006701610019c040c0067010f0019c241c006702f90019c0ebc0067) (ReplayFast.packedGroup 0 0x6700110019c0114006700410019c00ec0067))))
def a10 : List (Nat × Nat) := [(8,0x197c38a0900388180082021), (11,0x18008003881b80a004d02080f807002d), (12,0xd620f906a03241800bf05782b014009003f81c40dc05e02a014009a04100f0070030010), (13,0xcbe1c507c82fc1760b005782b41520900170078030010), (17,0x3f81f20f207203841bc0cf06683141800bf05b02c015e0ad054828011c084), (25,0x197c38a0f906482400e204d02080c005a021)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9784bb8025e012e0099811c8026602fa0099804880266011e00998208802660bc20099864a81db2012f003d004bc108c012f0011004bc0104012f02ed004bc000c012f02fd004bc001c012f0327004bc0ca4012f0c57004bc126c012f00bb004bc24a4012f0493004bc1254012f0ab7004bc14ac012f071b004bc00bc012f0499004bc1bf4012f08ff004bc24bc012f078b004bc13dc012f06e9004bc2a3c012f026f004bc05dc012f0bad004bc1614012f0405004bc0654012f01d5019e4024e0846009380bf8024e02e6009382bc8024e0b36009382c28024e035e009382058024e0bc2009380e18024e16860093815b8171a01230c0b0048c108c0123049d0048c118c012309770048c264c012302390048c023c012305e10048c154c012301810048c2dac01230c950048c2dc4012303ff0048c1ca40123076d0048c0ab401230cb10048c102c01230b7300fc4023e035e008f80ef816f200ef0c0b003bc101c00ef0423003bc0bf400ef0929003bc124c00ef0495003bc2adc00ef049b003bc14ac00ef071b003bc126400ef06fd003bc23fc00ef092f003bc24c400ef0187003bc1d4400ef054f003bc178400ef06eb003bc2a3c00ef0425003bc231c00ef011904bb4018e18160063817b8018e00ae006382f98018e067a006381998018e0842006382038018e0856006382028018e0ea20063847782002007b0c0b001ec0064007b0011001ec0114007b0041001ec00ec007b02ed001ec000c007b02fd001ec001c007b0327001ec0ca4007b0c57001ec126c007b00bb001ec124c007b0495001ec14ac007b071b001ec00bc007b0499001ec05a4007b0929001ec1274007b0c6b001ec0c5c007b008d001ec23fc007b092f001ec1e2c007b04f7001ec12ac007b0ab7001ec12a4007b0931001ec1444007b049f001ec0f14007b0c33001ec0554007b0157001ec0584007b01d7001ec30ec007b0c3d001ec125c007b02f7001ec015c007b007b001ec00f400c705f30031c024c00c703450031c0cf400c7041f0031c255c00c704330031c2ad400c701830031c05cc0bd1003d8605800f6085a003d83b4800f60912003d8295800f60e36003d824c800f6093a003d8288800f61302003d801e8018e065a0063840a8018e13d6006382038018e0bbe0063849e8018e08fe006380e0825d2007b0c0b001ec1444007b0981001ec10b4007b052b001ec1c6c007b049f001ec0f14007b02fd001ec1e2c007b0787001ec0854007b075b001ec153c007b0115001ec00f400c7032f0031c003400c706f70031c101c00c703a50031c129c00c7093d0031c1b4400c704a30031c1b3c0a29003d8605800f60a56003d838d800f6093e003d82a7800f6022a003d8288800f61302003d83ad800f6078a003d83c3800f6007a0063837c8018e06720063819f8018e094e006381d28018e10aa006383688018e05ca0063800e81202007b0c0b001ec2604007b075b001ec118c007b0957001ec2ad4007b0433001ec1b94007b018d001ec15e4007b02e9001ec0074007b034d001ec04dc0da5001d820380076083e001d80b98007610ca0972800cc302c00330011000cc011400330041000cc00ec003302ed000cc000c003302fd000cc001c00330a0f000cc0c9c00330329000cc315c0033049b000cc02ec00330493000cc12540033052b000cc1c6c0033002f000cc126400330169000cc24a40033049d000cc31ac00330317000cc23fc0033092f000cc1e2c003304f7000cc2adc00330931000cc144400330019000ec127c003b03c5000ec30cc003b0161000ec075c003b0c3b000ec30f4003b0497000ec0174003b0bb5000ec0d0c003b033b000ec0cc4003b06df000ec255c003b0ab5000ec06fc003b0173056b400660022001980228006600820019801d8006605da001980018006605fa0019800380066064e001981948006618ae0019824d8006601760019824980066092a00198295800660e3600198017800660932001980b48006612520019824e8006618d60019804680066156e0019837e8006611fe00198497800660f160019827b80066095600198498800660f1200198288800660032001d81818007611ba001d8019800760792001d802e8007609f6001d80848007602c2001d808180076020a001d808680076021e001d85f9800760c1a001d830580076189a001d81d780076077e001d818d80076063e001d824b800760a9e001d801e80076003a0063829d8018e01ea006380738018e011e006383b18018e07ce006382518018e0dc6006383898018e046e0063809b8018e07b6006381eb8018e016a0063830f8018e060e00638031801de0b7600778179801de191600778230801de042a0c1c8031c153c00c709810031c095c00c702550031c307400c705dd0031c13e400c701950031c06241031001d824980076092a001d83c58007611fe001d829580076125e001d8255800761252001d855b800760dfa001d8193800760652001d805d8007609ee001d81818007611ba001d827d800760206001d838d8007602c2001d862680076092e001d801e800760c16001d818f80076021a001d80468007612ca001d83c4800760f0e001d8288800760c2a001d830e8007605e6001d83ef80076073a001d85ee800760946001d831380076011e001d83b18007617c2001d82698007609ca001d8371800761302001d809b8007607b6001d860e80076003a00b4801ec0c54007b0299001ec1874007b07df0251400ce1816003381a1800ce067600338198800ce08c600338211800ce137200338202800ce11de0432800cc004400330045000cc01040033003b000cc0bb400330003000cc0bf400330007000cc0c9c00330329000cc315c0033049b000cc02ec00330317000cc24a400330493000cc125400330ab7000cc14ac0033071b000cc00bc00330499000cc1bf4003308ff000cc24bc0033078b000cc13dc003306e9000cc2a3c003300190019c2ed400670033001ec0d3c007b0343001ec0cc4007b01d5001ec207c0675) (ReplayFast.packedGroup 4 0x6386058018e007a0063800c8018e0022006380228018e0082006381768018e00060063817e8018e000e006381938018e06520063862b8018e09360063805d8018e09260063824a8018e0a560063838d8018e005e0063824c8018e02d2006380468018e12520063855b8018e0dfa0063847f8018e125e006383c58018e09ee006384988018e0f0e006382888018e00c60097804b8027e0666009f837b8027e094e009f827c8027e0fd2009f83ca8027e1286009f83ef8027e0c16009f80a9817fa012f0c0b004bc124c012f0495004bc1444012f0329004bc24bc012f0929004bc000c012f02fd004bc001c012f02ed004bc0044012f0041004bc0114012f0019004bc00f4012f0063004bc315c012f049d004bc118c012f052b004bc1c6c012f002f004bc1264012f0169004bc31ac012f008d004bc2adc012f049b004bc1bf4012f08ff004bc1e2c012f04f7004bc24c4012f0097004fc0264013f020b004fc2dac013f009b004fc1014013f01a103b64026e1816009b83c58026e0f0e009b82958026e067a009b837c8026e0672009b819f8026e094e009b81e08026e09f20a98804cc0bf40133052b004cc1c6c01330499004cc153c013305e1004cc06bc01330579004cc0b9401330183004cc02fc0133011f03714025e18160097862b8025e093a009782498025e092a009782888025e1252009782318025e007a0097800c8025e05da009780018025e18d6009780178025e1262009782038025e0126))
def a11 : List (Nat × Nat) := [(12,0x197c38a0ac04801c4082021), (14,0x7c03c01c80cf05802bc15a0a904c825811c087), (25,0x3e41e40d406783341580a0048023810802c00f0070030010), (30,0x197c38a0f804801c4082021), (49,0x32f871415c09f04801c4082021), (59,0x197c38a0fe07c830017e0b005702b415209904802000e2010), (71,0x6502fc1760ad04f823811808b), (72,0x7141fc0f9079035019a0c005f82f015c0ad052028013e099048023810c084), (73,0x38a0fe07c83781800bf05702a41480a004f826411c087), (76,0x35883f81bc0d406002fc16c0ae050027c13209004702000dc05e02a0104060010), (77,0xd620c005d02b815009c048021010006e032013c08203e0180070020004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19849780066093a0019828880066062e001985d48006613020019817b800660ed200198244800660a560019838d80066005e0019824c8006602d2001984948006618d60019804680066156e0019837e8006611fe001983c58006609ee00198498800660032001b83768006e078e001b80838006e038a001b80438006e02b2001b82a78006e0c16001b810a8006e026e001b840a8006e100e0b5e800cc302c00330787000cc1e24003306f3000cc26240033048b000cc129c00330769000cc1224003302fd000cc05a40033078b000cc14ac0033020f000cc08240033047f000cc20540033054f000cc0bc4003301c5000cc027c003303a9000cc055400330067000cc019400330025000cc047400330481000cc072c1155001186058004600060011817e80046064e001181948004618ae0011824d8004601760011800680046034a0011802b8004605ee001180038004609260011824a800460a560011838d80046005e0011824c8004602d20011849480046093a0011863580046011a0011855b800460dfa0011847f80046125e001183c58004609ee00118498800460a220011800880066093e001981e2800661866001981068006602b2001980a68006602c60019824b8006600fe00198083800660752001981dc8006607960019800c8006e08c6001b800d800f6042a003d8107800f60a9e003d84aa800f6067e003d80ce800f6022a003d8322800f60eca003d835d800f60dc6003d822e81baa003702fd000dc02ec00370493000dc125400370353000dc0cf40037020b000dc06bc0037054f000dc25540037019d000dc0b9400370765000dc06e40af1001982038006605fa0019824980066092a0019800c8006e181a001b81a28006e0b96001b86278006e067a001b83048006e0c0e001b841b8006e0c8a001b82508006e005a0712800cc302c0033042d000cc101c00330493000cc125400330511000cc26040033093d000cc25d4003301c1000cc11fc003305df000cc27ac00330419000cc0cd400330b19000cc1b140dd5001182038004600060011817e80046064e001181948004618ae0011824d8004601760011800680046034a0011802b8004605ee001180038004609260011824a800460a560011838d80046005e0011824c8004602d20011849480046093a0011863580046156e0011837e8004611fe00118497800460f160011827b800460a2200118008800660032001b824b8006e036a001b81068006e0a9e001b81e18006e02ea001b83bd8006e0666001b84ba8006e1302001b80e78006e03ba058e800cc101c003300a1000cc172c003305e5000cc1dec00330975000cc2894003301e1039f40046080e001180018004605fa001181938004606520011862b8004609360011805d80046001a001180d28004600ae0011817b80046000e0011824980046092a00118295800460e3600118017800460932001180b48004612520011855b800460dfa0011847f80046125e001183c58004609ee001182888004600220019803b800660666001981e180066041a0019824b8006608b20019800c8006e022e001b83b28006e039a001b816b8006e0ef6001b86028006e12ea001b85f782a3a003302fd000cc05a4003300e1000cc057c00330107000cc027c00330353000cc082c0a9d0011817e800460a560011838d800460a220011805080046042a0011824b80046036a054e8006c000c001b02fd0006c001c001b04930006c1254001b052b0006c1c6c001b002f0006c1264001b01690006c24a4001b0ab70006c315c001b049b0006c1bf4001b08ff0006c24bc001b078b0006c13dc001b049d0006c0ca4001b05110006c0bb4001b00110006c00ec001b00410006c0114001b00190006c00f4001b00630006c0bd4001b001b0006c0854001b020f0006c153c001b009f0006c055c001b01610006c0594001b00a30006c025c001b00a10006c101c001b01f30006c125c001b07c70006c029c001b032b0006c00340153042b0054c0e94015301310054c2314015308450054c0bcc0153075f03744029e181600a780f98029e080e00a782108029e125200a782498029e092a00a7855b8029e0dfa00a7847f8029e125e00a784988029e0a2200a783a88029e0dd600a785478029e023200a784bb8029e128200a7841c8029e038209748051c018401b9009786058025e0672009781978025e0856009782028025e0846009784778025e0866009784008025e1732009781378025e02f20ac8800dc018c003702f5000dc00f400370019000dc004400370045000dc00ec00370003000dc0bf400370007000dc124c00370495000dc14ac0037071b000dc00bc00370499000dc05a400370929000dc2adc00370c57000dc126c003706fd000dc23fc0037092f000dc1e2c003704f7000dc207400370097000dc153c003705df000dc027c00370161000dc028c003702f7000dc01840037001b03794028e092600a3824a8028e0a5600a3838d8028e005e00a3824c8028e02d200a3862b8028e093600a3847f8028e125e00a381948028e064e00a382888028e18be00a3806e8028e092e00a383798028603e60bce804fc1834013f060b004fc1e9c013f011f004fc1e54013f013303894025e1816009780088025e0076009780228025e00060097817e8025e000e009781968025e125e0097862b8025e093a009782498025e092a009782888025e00c6009784c08025e0032009782958025e0e36009780178025e0932009780b48025e1252009786358025e1262009781048025e13d6009781a38025e0682009781e38025e0782009780308025e01ba009780848020200c70c0b0031c00f400c700190031c004400c700450031c010400c7003b0031c0bb400c700030031c0bf400c700070031c00bc00c709290031c315c00c704930031c125400c705110031c018c012f05cb004bc1794012f0337004bc0cb4012f053f004bc1094012f041d004bc1014012f076d004bc1cf4012f0c8d004bc2e64012f0a8f004bc09bc1591) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9290008c127400230c6b0008c0c5c0023008d0008c2adc002306fd0008c23fc0023092f0008c1e2c002304f70008c12ac002309310008c1e24002307870008c144400230011000cc2ea4003306f3000cc12dc00330981000cc262400330491000cc122c003304a7000cc0064003703ad000dc0e9c003703bf000dc153c003701cf000dc08240037058f000dc2504003706ed000dc0774003704a1000dc128c00370135000dc1b3c0037015703054006618160019824980066092a001983c38006600060019817e80066000e001983c480066064e001981948006618ae0019824d8006601760019800680066034a00198030800660de6001984c48006609160019825380066141e0019825b800660922) (ReplayFast.packedGroup 2 0x661262001980468006609e6001980a68006602ba001983e68006618ca0019817280066105206ea8008c302c002300030008c0bf4002303270008c0ca400230c570008c126c002300bb0008c0034002301a50008c0184002302f70008c001c00230a0f0008c124c002304950008c14ac0023071b0008c00bc002304990008c05a40023))))
def a12 : List (Nat × Nat) := [(6,0xcbe1c504801c4082021), (8,0xcbe1c505682400e2041), (12,0x32f955038a17f07c82a414c09903701780a004f01f00ec04001f), (75,0x1f20f2072035018a0ad054028013e0900140070030010), (79,0x1ac42fc08003f81c40dc06402f015007c037), (80,0x3f41f20f207202bc15a0a9), (81,0x197c38a1700388184082029)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29817b800a6167a0029818a800a6004e0029824b800a6005200378372800de16be0037808f800de005a003781d5800de0a0200378317800de061600378096800de0d3600378251800de0eca0037814b800de01aa06e88016c0194005b07f90016c0bc4005b02e50016c163c005b051d0016c15e4005b01a702af400a6025e002982d3800a6061600298067800a60d3607648013c124c004f04950013c1444004f092f0013c265c004f02d50636400960c1a0025830580096023a0025808f800960f2a0025809981c4a003702fd000dc315c0037049d000dc124c00370495000dc14440037092f000dc000c003707a3000dc265c00370929000dc2adc0037049b000dc14ac0037071b000dc00bc00370499000dc1bf4003708ff000dc1e2c003704f7000dc24c400370209000dc153c0037001b0012c30d4004b049f0012c0094004f060d0013c182c004f011d0013c047c004f07950013c04cc0e2500258295800960e360025824c800960a22002581928009602d600258584800960eca0025822c8009617e2002582f78273200370c0b000dc08240037054f000dc0efc0037020f000dc0bf400370c57000dc127400370493000dc125400370511000dc24bc00370003000dc1e8c00370997000dc0ca400370931000dc24a400370527000dc14ac0037071b000dc00bc00370499000dc1e2400370787000dc056400370019000dc129c0037048b000dc2624003706f5000dc0f240037001b0012c0c94004b0b090012c0044004b0c6d0012c0bb4004b02f7038c4006e1816001b81e48006e041e001b83c48006e0916001b84c38006e1312001b81df8006e05fa001b84bf8006e0a22001b82758006e17c6001b80408006e0076001b801b8006e006a001b817b8006e00b2001b83b28006e0dee001b837c8006e08fe001b83798006e0a8e001b84088006e080a001b80e08006e037e001b820f8006e0866001b84ba8006e12ee001b82a88006e047e0258800cc302c00330165000cc153c00330329000cc24bc00330931000cc315c0033049d000cc24a400330493000cc125400330003000cc1e8c00330527000cc02340033052b000cc1c6c0033002f000cc126400330ab7000cc12a4003308ff000cc14440033000d000cc0bb400330011000cc0064003706f5000dc0d0c00370b9d000dc00ec00370035000dc1d9400370821000dc151c00370811000dc10cc003706e5000dc098c003707f1000dc160c00370703000dc0c2c003702db000dc125c0037049f000dc0f34003703f1000dc04bc0c59001986058006605da001980b28006602b2001982a780066077e001983b48006609120019824e8006612fe0019828880066132e00198194800660a4e0019825480066093600198295800660e36001981e48006601020019817b8006600b20019823f800660032001b83798006e102a001b85ce8006e0076001b801a8006e0eca001b84108006e0a8e001b84088006e0866001b83728006e04c6001b83f88006e0b06001b83818006e0616001b816d8006e092e001b824f8006e07e2001b8097818b2003302f1000cc059400330155000cc144400330997000cc149c0033052b000cc1e2c003304f7000cc1c6c003301c1000cc06fc003308ab000cc12040033011d000cc0254003306af000cc019400330939000cc0c44003303ab000cc00a400330b31000cc2a1c00330713000cc125c00330315000cc04bc0c5d0011824980046092a00118295800460e36001180178004609320011862b80046093a001180b5800461612001180b38004603a6049e8006c0534001b01590006c0efc001b0c570006c1274001b04930006c1254001b05110006c24bc001b00030006c1e8c001b09970006c0234001b09290006c2adc001b049b0006c14ac001b071b0006c00bc001b04990006c1bf4001b08ff0006c1e2c001b04f70006c24c4001b00070006c0d0c001b03c90006c0714001b07190006c0c94001b0b090006c0bdc18d9000782798001e0c12000783038001e004a000780138001e0a2a0007801681c4a00070c0b0001c0234000709290001c124c000704950001c2adc00070c570001c126c0007052b0001c1c6c0007002f0001c1264000706fd0001c23fc0007092f0001c1e2c000704f70001c1274000709310001c0ca4000703270001c1e24000707870001c1444000703170001c31ac000701690001c02ec000700030003c0bf4000f00070006c283c001b000d0008c0694002302f70008c01840023005d0008c004400330bb5000cc1b7c003306f5000cc260400330989000cc122c003304a7000cc00640037001b001ec0824007b047f001ec153c007b0c9b001ec06fc007b01c5001ec027c007b08ab001ec1204007b03a9001ec0554007b011d03684006e1816001b800c8006e0926001b824a8006e0f0e001b80018006e05fa001b80038006e0f12001b81938006e0652001b862b8006e0936001b805d8006e001a001b80d28006e00ba001b80088006e0dea001b84c48006e0916001b82538006e062e001b85da8006e0a56001b838d8006e005e001b824c8006e02d2001b80468006e1252001b855b8006e0dfa001b847f8006e125e001b83c58006e09ee001b84988006e18ee001b81a88006e038a001b803f8006e0a9e001b80438006e02b2001b810a8006e0c16001b81a18006e026e001b840382d7a00330c0b000cc124c00330495000cc1e1c00330003000cc0bf400330007000cc1e2400330327000cc0ca400330c57000cc126c003300bb000cc0034003301a5000cc017400330011000cc1bd400330989000cc122c003304a7000cc018400330a0f000cc1b7c00330317000cc2ed40033052b000cc1c6c0033002f000cc126400330169000cc24a400330ab7000cc1bf4003308ff000cc24bc0033078b000cc13dc003303bf000cc0f0c003303c5000cc153c0033081b000cc127c00330215000cc073c00330209000cc0d0c00330351000cc00640037060d000dc182c00370135000dc04dc00370bdd000dc046c16bd) (ReplayFast.packedGroup 3 0x3d81a6800f60076003d8427800f603a60496801bc302c006f0931001bc25fc006f0493001bc1254006f0511001bc24bc006f0997001bc0ca4006f0027001bc163c006f051d001bc15ac006f055f001bc198c006f0235001bc0914006f03ff02d2400a618160029800d800a618ee0029817e800a612620029862b800a6093a002984bf800a609260029824a800a60a2200298497800a60006002983d1800a6132e00298194800a6125200298293800a6156e0029824d800a60a560029838d800a6005e0029824c800a60dfa0029847f800a60f160029827b800a6095600298254800a60a9e002982ef800a6077e002980e2800a608c600298176800a6004a002980ac800a602aa002980b2800a60102))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37001ec13c4007b02f7001ec0204007b03c1001ec0d04007b06f3001ec00ec007b0035001ec1d94007b0821001ec1dd40d35003780b2800de02b20037863b800de09260037824a800de0006003783d1800de0a560037838d800de005e0037824c800de18ae0037824e800de062a0037801b800f605ee003d8040800f60766003d81e0800f60682) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xab7001bc12a4006f06e5001bc1bfc006f0159001bc31dc006f0c57001bc1274006f0511001bc24bc006f0003001bc1e8c006f0997001bc0ca4006f0931001bc149c006f) (ReplayFast.packedGroup 0 0x6f0c0b001bc24a4006f0493001bc1254006f))))))
def a13 : List (Nat × Nat) := [(1,0x65f0e282400e2041), (3,0x358955023c08402f015009e03e01b808003e004), (6,0x32f955038a17f056027812004101f00dc040010), (8,0x65f0e28280102041), (12,0x65f2aa07142fe0bb05b02bc15809e048010407c010), (13,0x65f0e282fc1760af0560240082010), (18,0xd6217e04001fc0dc06402f015007c037), (19,0x197c38a0fd07c83c419e0b0), (20,0x197c38a0f905f82d815e0ac0480200082010), (22,0x26c0ee07683781b60ba05b02c015e0ac050027c11c08003f81d80dc05e01f00e006e032), (27,0x197c38a17f07c83781740af05602a014c0a004f024010005a02080f8042010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad28287c302c15b9050b860582a920a130c0b05b34141e18160b64827fc302c16ad04fd860582d1a09f70c0b055d413d618160b688278c302c161504ed860582d6a09d70c0b0591413a618160b3a8272c302c164904e3860582cfa09c30c0b05a04137e18160ac2826ec302c153904db860582cba09af0c0b05704135618160b708269c302c169d04d1860582c42099f0c0b05534133618160b0e8265c302c156504c9860582c32098f0c0b05994131618160af68261c302c15e904c1860582b22097f0c0b058b412f618160abc825ac302c165904b38605829d209630c0b054b4129e18160b288252c302c166d0487860582d32090b0c0b05bb4120e18160acc823fc302c15a1047d860582d6208f70c0b05ae411e61816096a823bc302c12d104758605825c208df0c0b04b3411ae18160a728234c302c14e1046386058241208c30c0b05404117e18160a6e822ec302c11cd045b8605829b208af0c0b04804114618160a6a8226c302c1245044b8605829a208930c0b0533410fe181608fc821dc302c14c904378605823c2086b0c0b0475410ce18160a628218c302c11e5042f860582482085b0c0b052f410ae18160a5c8212c302c14b50423860582962082b0c0b052b4104e18160a548208c302c14a5040d86058294208170c0b05274101e18160a4c8201c302c119103fd8605822e207ef0c0b045840fd6181608d681f7c302c149503ed86058292207d70c0b052340f9e18160a4481f2c302c148503e38605822da07c30c0b052040f7e18160a3e81eec302c11b103db860581f0a079f0c0b051e40ef6181608b281ddc302c147503b58605822d2075f0c0b046f40eb6181608ae81cfc302c1471039b8605828da07330c0b03df40e5e181608da81bcc302c14690367860581f0206b70c0b051940cfe18160a308195c302c145d03238605828b206430c0b051540c6618160a28818bc302c144d031386058234a061f0c0b042440c161816079c817fc302c0f4102fb86058211a05f30c0b051140b9e1816079e8170c302c0f7102d7860581eaa05a70c0b051040b46181608428167c302c111502cd86058287205970c0b03cd40b26181608748163c302c0f3102c586058210205830c0b050d40afe18160a18815ec302c142d02bb86058285205730c0b03b940ade1816076e8159c302c0ed502b1860581dd2055f0c0b050940ab6181607768154c302c0f2102a7860581de2053b0c0b050840a661816083e8149c302c0f1d028d860581df205170c0b050640a0e18160a0a813fc302c0ed9027986058282204ef0c0b0503409d618160a048139c302c0f250271860581e0a04df0c0b03aa409ae18160a028134c302c107902678605820ea04cb0c0b0436409861816086a812ec302c10d1025b86058280204af0c0b04ff40956181608668129c302c13f902518605827ea049f0c0b043140936181608348125c302c13e502498605820ca048f0c0b03b340916181609f08120c302c13dd023386058221a04630c0b04f5408be181609e88116c302c13cd022b860581ca2043f0c0b04f24086e181609e2810cc302c1105021786058278204270c0b039d40846181607708107c302c10bd020986058217204070c0b04ed407e6181609d880f9c302c115101f1860581d0203df0c0b044d407b6181609d480f5c302c110101e786058274a03c30c0b039c4077e181608a680eec302c13a101d7860581d3203ab0c0b043f40736181609ce80e0c302c139501bf8605820aa03630c0b0366406be181607da80cec302c0ab1019586058214a03070c0b0365406061816089880bfc302c0a91017d86058271202f30c0b04e1405de181609c080bac302c0fc5017386058225a02d30c0b03f940586181607f080aec302c1375015b8605826e2029b0c0b04db4052e181609b480a2c302c136501358605826c202670c0b0449404ae181609ae808fc302c0fdd011d86058200202330c0b04d54043e181608908086c302c1351010b86058269a02130c0b029c40416181609a48081c302c0a4900ff86058151a01fb0c0b03fe403e618160512807bc302c134500f586058223a01e70c0b04d0403b6181607f48074c302c133d00e786058267201cb0c0b04cd4036618160998806bc302c0fa500cd86058265201930c0b04c9402de18160990805ac302c131d00b386058263201630c0b0252402be181604a68056c302c08e900ab8605811da01530c0b03264029e1816047c804ac302c08f100878605811ea00ef0c0b04bf4019e1816097c8032c302c12f5006386058193a00c30c0b03ee4017618160462802bc302c086500378605825da0053001b0014c0bf400530c570014c1274005304930014c1254005305110014c24bc005300030014c1e8c005309970014c0ca4005309310014c24a4005305270014c2adc0053049b0014c14ac0053071b0014c00bc005304990014c1bf4005308ff0014c1e2c005304f70014c00a4006f0215001bc073c006f041d001bc1c54006f0037002bc183400af060b002bc313400af031b002bc0c7c00af0497002bc009c00af069d002bc07bc00af09cd002bc0a8400af0be105f6400de18160037863b800de065200378497800de12620037862b800de093a00378494800de09260037824a800de0006003783d1800de0a4e00378288800de02b20037801e800de00ae00378176800de00760037801b801760eca005d80e9801760612005d82a38017605b6005d83f18017608f60c4a802bc059400af0159002bc0ca400af092f002bc24c400af0c57002bc127400af0929002bc124c00af0495002bc000c00af07a3002bc149c00af052b002bc1c6c00af002f002bc126400af007f002bc11b400af03b3002bc0f0400af02f7002bc0d3400af0b3d002bc009c00af0315002bc213c092d00378605800de18ae0037863b800de02b20037801e800de093a00378494800de09260037824a800de0a220037801b8015e0076005782a381d92007b0769001ec1224007b0343001ec2054007b03c1001ec01640101) (ReplayFast.packedGroup 3 0x5a5860582e820b470c0b05cd4168618160b9682cfc302c1729059d860582e4a0b370c0b05c84166618160b8e82cac302c17190593860582e2a0b1b0c0b05c44162618160b8682c3c302c17050585860582e020b030c0b05bf415fe18160b7c82bec302c16f5057b860582de20af30c0b057e415de18160b2082b9c302c16dd056f8605829f20adb0c0b053c415a618160ad682b2c302c163d0561860582c9a0abf0c0b054a4156e18160b5282acc302c15690551860582bea0a9b0c0b05574152e18160b5482a4c302c16350547860582afa0a830c0b053d414ee18160ad8829cc302c156105378605829da0a6b0c0b0562414a618160aa28292c302c15fd051f860582ae20a2f0c0b05674144e1816))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc0b05e04171618160bbe82e1c302c177905c1860582eea0b7b0c0b05dc416de18160bb682dac302c176505af860582ec20b5b0c0b05d7416ae18160ba482d4c302c1745) (ReplayFast.packedGroup 0 0x5d9860582f4a0ba70c0b05e84173618160bca82e5c302c178d05c9860582f0a0b8f))))
def a14 : List (Nat × Nat) := [(20,0xcbe1c507c82fc15e0ac0480200082010), (27,0x22810c084), (30,0xa003001580a804f024010004101f00f003c010), (43,0x7903681ac0d4), (46,0xf206f835019e09f), (48,0x8003fc1f40ee06a033c17c0b7), (49,0x8003c81c20d40678334182099), (50,0x34019a0b0054828012208e), (51,0x57824411e084), (59,0x6782bc11e084), (67,0xf907903841b40d9), (74,0xfd07903841ba0d6), (83,0x3fc1f20f607903841be0b8), (84,0x7141e40e606682bc156086), (85,0xff079037c1a809f), (86,0xff079037c1a80cf), (87,0x5802aa8240024010), (88,0x15f8aaa012), (89,0x3b817c0af05682a411c084), (90,0x67824411e084), (91,0x34019a0a9050024411c08c), (100,0x6682b411a086), (102,0x3c419e0cd0548280122084), (107,0x39419a0c905c02a413a08a), (108,0x6482a4114089), (114,0x7f83e41dc0e406f03501820be), (115,0x7f83e41e40e406a033c1820be), (116,0x34019a0b0050026412208e), (118,0x1e40ec074034019a0c90620264118088), (121,0x4001fe0e406a033c17c0b7), (122,0x7402ec1700ad0548290122086), (123,0x4001fe0fd07a833c17c0b7), (124,0x57e068028011c08802080c405a012), (126,0x3e81dc0e706f03701a80d0067832813408e), (127,0xf2070837c1a80cf), (129,0x3fc1f40f9079038417c0b7), (130,0x67827c11e084), (132,0xf2070837c1a809f), (133,0x79035019e0c105f027c13a084), (134,0x79035019e0be050027c13a084), (135,0x7f83f41dc0ed07383841bc0dd), (140,0xf207203781a00cf065031815e084), (142,0x3c81c80d606a032018a0bc050027c13a094), (143,0xf2077039017c0af054829c11c084), (149,0xf2077039017c0b005782a411c084), (153,0x77039c17c0bb05802bc11c084), (154,0x1d80bb05802b4118086), (162,0x4f824411e084), (165,0xc50548244114089), (166,0x56824411a086), (173,0x1e40de06d833413e09d04c823810801e), (174,0x3fc1fa0f907903b81c80de06a033417e099), (176,0x1c507903c41c20dc06c03501a00a0), (180,0x10007f83e41e40ee06f03501760af), (185,0x8003fc1f60f907583781a80be), (186,0x8003e41e40e106f034019a0a0), (187,0x1f80f206e835019e0cc05f028013e084), (188,0xee07302f816c0af055027c10c084), (190,0x37817c0a004f8258112084), (191,0xff07903841be0d4), (192,0x7b83801a80be050027c12c08e), (193,0x10007903841bc0d4068032414009d), (202,0xc6c55506602d8098036), (206,0x1b6c1b4057), (215,0x35019e0c105f027c12c091), (216,0xafc023), (223,0x5550600260080018), (224,0x3c81c20d805f02dc13e099), (230,0x7903c41c80be05782a411c084), (234,0x7101600af053027c10c084), (235,0x3e41e40bb05b827c13a099), (238,0x3c81c20d805d82dc13e099), (239,0xf2077035019e0cd06482bc13e04e), (240,0x7903841a80be05d827c13a08e), (243,0x3b81bc0dc068033c19a0be05d827c13a04e), (245,0x7101e40cd057828013e09d), (246,0x57827c11e084), (247,0xe283e41d60d405d82dc15a09f), (248,0x7903841b80d806a034013e09d), (249,0xf2077035019e0cd064827c11c04e), (252,0x77033c18a0bb05b82c015e0ad), (257,0x3c81e20cd05d82dc15e0ad), (260,0xaaa0fe06401f8090022), (263,0xd6055507f03380fc04e), (264,0x10007c83c81c20d006682e0140099), (265,0x8003e41e40e106e034019e0a0), (267,0x5fa2e883c419a0c905d82e0058028), (268,0x3e41e20e106a033c1920a0), (269,0x2b813c07f030817c0a802e), (271,0x67832418e0bb056827410804f), (277,0xf907903681b2099), (278,0x3e41e40e105d82dc13e099), (279,0x1f20e106682f013a099), (280,0x7702dc15e0ad054826411c084), (281,0x38013806a03301900c001c), (288,0xd600ce04f01fc0c205f), (290,0x55507002b00c002c), (291,0x35707101dc0a602700b805801e), (292,0x55506002b808002e), (293,0x55507002b80c002e), (294,0x55505702b005c02c), (295,0xc6c55507802b80e002e), (296,0x5550540260050018), (297,0xe106c033c18a0be05d82e013e099), (298,0xaaa0f207803800e0060), (299,0xaaa0f207803000e0040), (301,0xaaa0f207802700e001c), (302,0xba455507802700e001c), (304,0xba455507802600e0018), (306,0xaaa0f207802780e001e), (307,0x555064027809001e), (308,0x5550640260090018), (309,0x1dc0ec06f03701b60d0067833412004e), (311,0x3c81c20de06b033c1920c50500274132045), (312,0x1c407f83e41e40f1), (313,0x1c407f83e41e40e1), (314,0x5d0060828403c018), (315,0x5d0060828403c01c), (316,0x5d00608284038018), (319,0x7c83c81b40d405b8280132094), (321,0x7903c013807003501980c801c), (325,0x2b013806a033019005801c), (326,0x3c81c20d605d828013a08c), (329,0x3880f207802bc15a091), (332,0x1c407902bc15a091), (334,0x1c20cd05682a413e091), (339,0x1c405782a8152091), (340,0x3880f106782bc140091), (342,0x8003e41e40e106e033c140091), (343,0x1a00ad054828012208e), (344,0xf207083741ac09d), (345,0xf207083741ac0cd), (347,0x3c81ac0cd05d828013a08c), (348,0x8003e41e40e106682e0132091), (349,0x1e20cd054828013e091), (350,0x1a00ad054828013e091), (351,0x5d004e02600c2021), (352,0x3401920b0056828012208e), (354,0x55507f02b00fc02c), (355,0x1c407e83e41e40e1), (356,0xbf01c4060824405001e), (357,0xafc03700c805c014004), (358,0x7903c013c07003501980c801e), (359,0x1c0cba055507901a80cc064), (360,0x55507e02780f801e), (361,0x79039019e0be05782a814c084), (363,0x3880ee05802bc11c084), (368,0x10007c83c81c20de0668304122060), (371,0x37687101fc0f907901f80f8060), (380,0x55505702a005c028), (381,0x1c407882bc15a091), (383,0xba01c40790078038010), (386,0x1c407e83e41e40f1), (391,0x55507e03800f8060), (393,0x10007f83e41e40ee06a033c1760af), (395,0xf2072033c1820be05802bc15a084), (396,0x3c81c80de068033c19a0be05802bc10804e), (400,0x79039019e0be05d82c015e084), (401,0x79039019e0be05d82c015e084), (405,0xf906482ec1700b005682a413a084), (415,0x6783341820b00548274122084), (429,0x33c1920b00568280122084), (435,0x8003e41e40e106683041600a004f0274122060), (444,0x34019e0b00500244118084), (459,0x3f01f20f00608104060020), (460,0x8003e41e40e10678334140060), (461,0xe283c819e0cd05f02dc1600af), (463,0xff07c83c81dc0e407083501820be), (470,0x10007f83e41e40e106a034019a0a0), (471,0xfe07c838419e0c50608278132060), (474,0x8003c81c20d806a033c1920a0), (477,0x1e40ee07203781a80cf064824410804e), (478,0x8003c81c20d40678324182099), (487,0x79035019e0be05b828013e084), (493,0xf907903841a80d0066830413e060), (494,0x1600120071037013406e03001780a404001f0090044018004), (495,0x55507e02a00f8028), (496,0x1fe0f907903901bc0d406082f816e036), (497,0x8003c81c20de06c035818209d), (498,0x3c015c090038007c01e004), (499,0x79039019e0c105f02bc152084), (501,0x38a17e06082f01760b805b821010007f037017807c03a), (502,0xf2072033c1820be05782a411c084), (503,0xf207703901820be05782a411c084), (506,0x6342bf04d825c12805b02b8150084037013c08a03e01c00dc06002f), (507,0x1c507c83c81a80be05e02ec16e0ae056027c11403a), (510,0x160012002f00f804801e004), (513,0x1c507903b819a0be05b82c015e08e), (515,0xf207703901820be05782b411c084), (517,0xf2077039017c0bb05802bc11c084), (518,0x1e40de06a033c17c0bb050027c11c084), (520,0x1e40ee07203781a80d0067832411c04e), (521,0x1dc0be05e02ec1600af056823c10803a), (522,0x77037819e0ca063024410804e), (529,0x33c19a0b00568280122084), (530,0x6483041600af0568274122084), (533,0x3c419a0bb05802b4118086), (534,0xe203c815a0a9052024410c085), (535,0x2e8027810801e), (536,0x3a01760b805682a4148091), (537,0x648244114089), (538,0x3880f90790384180011), (539,0x3e41e40e1066830413e091), (541,0x344871419e0c105f02bc15204c), (543,0x10007c83d81e40de06d03501700b705702a0132036), (548,0x6f033c17c0bb050027c132084), (549,0x1740130037011005c014004), (550,0xba00ff079037c1a801e), (552,0xff07c83c81c80e106f035019e0be), (555,0x8003f41f20ec07403501920c1), (557,0x10007f83e41e40ee07203781a80be), (558,0xd5e0f006d03581a8070), (559,0xe203541820a004e8268132084), (560,0x10007f83f41e40ee07203781a80be), (561,0x4001fa0e106f0324182091), (564,0x77031417c0bb05802bc15a03a), (565,0x3c81c80b705782ac14e084), (567,0x6f033c1820bb050027c132084), (570,0xc505802a414009f0488230114084), (571,0x6f033c17c0bb05b828013e084), (572,0x2fc02a0130090040014008203e01c007803a019), (573,0x1c407903701b40c1054828013a099), (574,0x1c4079038413e099), (575,0x1c4079027c13a099), (577,0x7101e40e105d82e013a099), (578,0x3880f906c02f816e0a004f826412c086), (579,0xf2078839019e0be05b82bc122084), (594,0x77034017c0b00578280122084), (595,0xd405f02dc15e0a004f823810e036), (600,0x31b05c01a80c505f82ec1600af04001c40dc05001b00b0050010), (601,0x1760b704e8264122084), (602,0x1ac438807f030813c08201f), (606,0xba40bc05d82dc13c09a0308104042010), (607,0x17401820a104f00dc038017), (608,0x3601700a004c825011a08a), (609,0xe2037c1ac0d4060828013e09a04b025410e084), (610,0x7d837c1ac0d4), (611,0x3880f307402c015a0a9), (612,0x19782000c105f02e01600ae01d00b803c01c), (613,0x34019e0c5058028012208c), (614,0x2e804001820be05c02c003c01c), (615,0x3f81a00cf058028013209104701f8098048), (616,0x8003f01e20ee07503a018a0be05d82c015e03a), (617,0xf2077039017c0b705802bc11c084), (618,0x1e40d605c028013e09b04c825810c084), (619,0xd6065d0e283c81dc0de068033c11c04e), (621,0x7f83e81ec0f2072035019e0be), (622,0x7101fc0f907903c4180011), (623,0x2000ff07e83e81e40f1072035017c0b7), (624,0x2000f1070836419e0cd056824410804f), (625,0x38a0f8078833c19a0c005682a0122084), (626,0x1c407903c415a0a9), (628,0xf1067833418a0ad0548244114084), (629,0x1c407903c415e0ad), (630,0x3c419a0c105d82b4118086), (632,0x8003e41e40e10680334182099), (634,0xaaa0f807903c00f0070), (637,0x6b10e201f00f0070), (638,0x10007e83e41e40e106a033c19a099), (639,0x33c19a0a00488230110084), (643,0x3b5155438a0d5), (644,0xed45550e283c81b40d6), (645,0xaaa0fe05e02ec16e09a04881f8038018), (647,0x160013c09002780bc01e004), (649,0x2e815501e40d406782f81760a0042004401e004), (651,0x5d0050824406e02200b802800e004), (655,0x76b079035019e0bf050027c13a0990480104072010), (658,0xe406a033c18a0b00548280122084), (660,0x2f01760b704e8268132091), (666,0x3c81a80bb05b8274132091), (667,0x74031416e0b00548244114084), (668,0xd405e02dc14809d04c8244118088), (669,0x2e802ec16e091042010404201f), (672,0xf907903841ac0d4067828013a091), (675,0x35c1760b70500274132091), (676,0xf107082dc1520a40500264122084), (677,0xb705782a412208f), (678,0x5e027c13a0990488230112084), (680,0x358197438a0f2078833c13e04e), (684,0x3c81b40d4067828013e09d04c823810c084), (685,0x67832415a0a004e8244110084), (687,0x3a01c80d406603141600af05682a412208d), (688,0x7101e40ec07202c015a0a9), (690,0x7101d80e805802b4152099), (692,0x7903681a80cf053028013e09d04c8238110084), (694,0x6e02ec16e0a90500274132084), (695,0x38a0f2070837819e0c905b828013a099), (697,0xe203e81780a004f825810c084), (699,0x8003f41e80f206f83581a80bc), (700,0x2aa03c81dc0e406f03501a00cf062823810804e), (701,0x79030017c0b7050027c132096), (702,0x73f0e203f81f20f206001f80f8070), (703,0x1c407f03c019c0b005782b413e08e), (704,0x3880f2060027c132091), (706,0x3401600ad050027c122088), (707,0xaa81c405682a4122005), (708,0x5f809403c81dc0c105f02bc15408e04201a00ca041), (710,0x15501e40e406f03501a00cf06282bc10804e), (713,0x3fc1e40df06e83641a809e), (714,0x7f83c81c80c105782a4122084), (716,0x1fe0f9066830415a0a904881c4082030), (717,0xd906683141600a004c825412208e), (718,0x4001fe0fc07c83c81a80be04f826c10c084), (719,0x7903841ac0c1050027412808c), (720,0x7f83f41f20f007203801b20cc0640304150091), (721,0xff07903901a80cf064824410804e), (722,0xe283fc1f20e406703301900c104e8240082030), (724,0x8003f41e80f206f83641a80bc), (725,0xba010007f83e41e40ee072035017c01e), (726,0x38a0ff07c83c81c80de06a030417c0b7), (727,0x10007f83e41e40e106a033c19a0a0), (730,0x8003fc1fa0f907903901a80cd06282f81780b8), (731,0x1fe0f907903c41c80e106a0334182041), (734,0x6af07983c01c008003e81e40c205e01d80e0040011), (736,0x71025c0fc07c03cc18208003e81e40e206e030814006002f), (737,0x2e8155038811e08c030414205801f007002c011), (738,0xe203d81d80cd06082b415209f), (739,0xbf00ee067830417c0b705781e40e2069), (740,0x2e804701820a103e816c07601e), (741,0x3880ee05802bc13e084), (742,0x1da8ba01c408c03c013006101f00c005e0290100074032011), (745,0x6b032e83f41f20f407382c015a0a9), (748,0xd6065d07e83e41e80f207202c015a0a9)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab8372806ae094601ab80d5808a6088e022980f2808a6006e0229812c808a607f2051880fdc24a403f7049300fdc125403f7051100fdc315c03f7049d00fdc011c03f7076500fdc03fc03f7004300fdc00fc03f702ed00fdc14ac03f7071b00fdc00bc03f7049900fdc2adc03f708ff00fdc126c03f7092f00fdc1e2c03f704f700fdc1bf403f7002900fdc0f1403f7016b00fdc01d403f703cd00fdc0ca403f7093100fdc000c03f707a300fdc149c03f7032700fdc0d5403f7035700fdc0d6403f703a300fdc048c03f706eb00fdc237403f7094500fdc03ec03f7012500fdc050403f7090b00fdc314403f7030b00b04048e0602012380048048e01e2012385478048e0f960123813e8048e024601fb8286807ee060e091a80e7c24a4039f093100e7c0ca4039f032700e7c124c039f049500e7c1444039f014f00e7c0544039f016300e7c0594039f01cf00fdc0f3c03f7022900fdc102403f701fb013dc0d5c04f70359013dc0e8c04f70945013dc237404f7000903e5407ee092601fb824a807ee0a2201fb8498807ee125201fb81e7807ee01fe01fb81f8807ee156e01fb8194807ee064e01fb80c4807ee0d7601fb8375807ee11ba01fb82b7807ee0e2201fb81b7807ee11a2036c80c4c106c0313031b00c4c044c031301fb00c4c06240dc502298494808a609260229824a808a60a220229807f808a606fe022981b9808a6070a022981ae808a60746022982b7808a60dd60229800481f2a039f092900e7c24c4039f049300e7c1254039f051100e7c073c04530c470114c2bcc06d501cf83788073e02a201cf80a78073e065201cf81938073e13ba01cf81c18073e06fa01cf85e28073e128a01cf846e8073e001207ca80b5c0f3402d70b4900b5c083402d7015900b5c00840101001b80148006e1252001b82498006e092a001b855b8006e18ae001b824d8006e0a56001b838d8006e005e001b824c8006e0dfa001b847f8006e125e001b83c58006e09ee001b817e8006e0036016b806d805ae092e016b84e4805ae079a016b85a4805ae093e016b80ac805ae078a016b8106805ae00420080806dc00a401b70493006dc125401b70003006dc1e8c01b70929006dc2adc01b70c57006dc126c01b7052b006dc1c6c01b7002f006dc126401b706fd006dc127401b708ff006dc24bc01b70931006dc0ca401b70511006dc059c01b700db00b5c0bdc02d70bcd00b5c179c02d7049f00b5c1d9402d70c3300b5c311402d7015f06084036e092600db824a8036e000600db83d18036e02ce00db80148036e0a5600db838d8036e005e00db824c8036e18ae00db824d8036e125200db847f8036e125e00db855b8036e01b6016b8236805ae093e016b80ac830ca02cf032900b3c24bc02cf093100b3c315c02cf049d00b3c24a402cf052700b3c124c02cf049500b3c144402cf02ed00b3c011c02cf076500b3c03fc02cf02d900b3c30b402cf05db00b3c09ec151d00db80148036e18ae00db824e8036e092600db824a8036e0a2200db84978036e000600db83d18036e132e00db84948036e156e00db824d8036e0a5600db838d8036e005e00db824c8036e0dfa00db847f8036e0f1600db827b8036e126200db806d8059e08da016785b18059e01c2016780ac8059e0c160167818f8059e022a016783b28059e188a016783108059e08ca016781e88059e07ae0712808ac0ca4022b0bf1008ac202c17d90029862b800a6093a00298249800a6092a00298288800a6125e00298001800a60f46002984cb800a60a560029838d800a6005e0029824c800a6125200298498800a6065200298192800a602d600298584800a602ce002983b2800a618da0029824f800a601fe002985f8800a6139a00298150800a617da002985ea831c20037001b0014c31dc005302fd0014c124c005304950014c000c005307a30014c14ac0053071b0014c00bc005304990014c315c0053049d0014c126c005309290014c23fc0053092f0014c2adc005303290014c0c9c005305110014c00a4022b049f008ac0f14022b0c33008ac0564022b0155008ac058c022b0165008ac0204022b02f7008ac073c022b054f008ac177c022b01150114c0174045302150114c125c045304670114c0fc4045308230114c0bc404530ca50114c2374045307130114c04bc123d0215824980856092a02158295808560e360215824f8085609320215808a808560a220215849780856132e0215819480856126202158494808560a4e0215855b808561662021582f3808560622021583b280856104e021582cb8085618560215837180856060e021580638085605ca0215837580856045202158143808560cde05dc80e7c315c039f02fd00e7c006c039f0c7700e7c124c039f049500e7c14ac039f071b00e7c00a4039f049f00e7c0f14039f0ab700e7c24bc039f08ff00e7c24a4039f002f00e7c1264039f049b00e7c30cc039f015900e7c0204039f02f700e7c2f8c039f007f00e7c0594039f016300e7c055c039f093100e7c1274039f007700e7c1444039f000300e7c1e8c039f099700e7c0ca4039f052700e7c0854039f01cf01ecc163c07b303d9028ec31b40a3b0b31028ec179c0a3b029f028ec1d940a3b003b028ec01040a3b0c73028ec00f40a3b0337028ec13bc0a3b0825028ec0a440a3b00a9054740f66126203d9803b80f66092603d9824a80f660a2203d9849780f66132e03d982c780f6605e603d9849480f6611fe03d9855b80f660a5603d9838d80f660f1603d9824b80f6607e203d9823380f66022203d9808980f660fb203d9838980f660dae03d9831780f6607b2051d82ab8147608e603508233c124c08cf04950233c14ac08cf071b0233c125c08cf03f10233c24c408cf00770233c144408cf092f0233c265c08cf09290233c0ca408cf053d0233c1aec08cf03110233c1bac08cf0a870233c119c0a3b051d02b54179e092605e7824a8179e0a2205e784978179e132e05e7816c831b20bcb0c0b05ef4178e18160bd882f0c302c17ad) (ReplayFast.packedGroup 4 0x8704930021c12540087052b0021c1c6c0087002f0021c126400870c570021c2adc008708ff0021c126c0087092f0021c1e2c008704f70021c24a4008706fd0021c00a4008703c50021c05ac008700710021c01bc008700750021c0f34008709310021c1274008700770021c000c008707a30021c14440087001b0021c0734008702ed0021c011c0087003f0021c010c024707650091c06ac024706f10091c123c0247012300e7c2e74039f0c4701b54048e0de2012384948048e09260123824a8048e0a220123807f8048e156e012382548048e1262012381948048e064e012384df8048e13ba012381c18048e0712012381b88048e06fa012385e28048e1022012380918073e0dca01cf846e8073e025e01cf84a28073e0282091e80d5c315c0357049d00d5c124c0357049500d5c14ac0357071b00d5c00bc0357049900d5c00a40357001b00d5c24c40357007700d5c000c035707a300d5c14440357092f00d5c0734035703cd00d5c0f1403570ab700d5c23fc0357049b00d5c1e2c035704f700d5c24a4035706fd00d5c05ac0357007500d5c01bc0357007100d5c0bb40357003f00d5c010c0357004700d5c1d94035701cf00d5c03fc0357099700d5c0ca40357052700d5c12ac035703cf00d5c07ec035701ab0114c0dfc045303730114c0e14045303a30114c15bc045301230375406ae00ee01ab8254806ae0f1601ab8204806ae031201ab8318806ae025e01ab8096806ae15ce))
def a15 : List (Nat × Nat) := [(13,0x197c38a0bf05782b0120041), (20,0x65f0e28240102041), (33,0x197c38a0af05602400fa07902080c0042011), (109,0x197c38a0fd048010407c011), (138,0xe283f81fa0fa07c83c41dc0e106a033c120084), (179,0x197c38a0fd0788104042011), (181,0xd620c004001fc0fa06e03201780a804f02080f8070011), (196,0x1ac41a80be05b82c813207f03c81dc0a8036), (266,0x32f87142f013607f03f41f00f106f033c16c0b004000f8070037), (752,0x1fa0fb07c8364176099), (753,0x35785041b40d606a02000fe07103781840be05001e00e0060020), (754,0x8003fc1fa0f2072035019e0be), (755,0x197c38a0fd078838419e0b0)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5570317402760086009d824980276092a009d8295802760e36009d8017802760932009d862b802761262009d855b8027611fe009d8494802760936009d824e80276125e009d83c58027609ee009d8001802760f46009d8194802760a4e009d8014802760036009d803b802760a22009d80e680276092e009d837e80276132e009d809180276031a009d8038802760a9e009d803a80276079a009d81938027602b2009d80a78027602a2009d80b18027602ca009d80fd80276093e009d81e28027607e2009d803e8027605da009d81e7802760682009d81a18027610de009d81148027611ba009d83e58027601e2009d804e8246a045307110468407ee008601fb8249807ee092a01fb8295807ee0e3601fb8017807ee093201fb862b807ee126201fb855b807ee11fe01fb8494807ee093601fb824e807ee125e01fb83c5807ee09ee01fb8001807ee0f4601fb8194807ee0a4e01fb8014807ee003601fb803b807ee0a2201fb80e6807ee092e01fb837e807ee132e01fb8091807ee031a01fb8038807ee0a9e01fb8037807ee00ea01fb83b4807ee079a01fb83c4807ee035601fb803e807ee05da01fb81e7807ee068e01fb84c3807ee03f602298639808a60eca0229816d808a60432022981cc82a3a03f7051100fdc0bb403f703cf00fdc07ec045307650114c03fc039501fb8204807ee05da01fb8020807ee095e01fb8202807ee084e01fb813f807ee0f8a01fb85cc807ee191a01fb80f18158a0397026d00e5c0b6c0b0501ab82a7806ae078601ab81e0806ae065e01ab81a0806ae069a01ab802e806ae105a01ab83a7806ae0352005680c6c0f34031b06fd00c6c14ac031b071b00c6c1444031b0b4900c6c0564031b008100c6c11b4031b03c300c6c0f04031b03c500c6c0bb4031b06f300c6c0cbc031b049f00c6c037c031b076500c6c03fc031b026d00c6c0b6c0b05012381e68048e00ee012382888048e05ee012381908048e09a60123828d8048e0a9e012381798048e00e2012380128048e02ae0123802f8048e074a08c4802fc0d3400bf005901a84010e09260043824a8010e0a560043838d8010e092e004384988010e18ae0043824e8010e00ee004380018010e0f46004382888010e125e0043800d8010e039a004380148010e12520043855b8010e0936004380178010e09320043837e8010e11fe004383c58010e09ee004384e48010e093e004381e28010e02d6004380378010e0086005f817b8017e00b6005f802f8048e0642038c8021c124c008704950021c315c00870ab70021c23fc0087049b0021c14ac0087071b0021c00bc008704990021c24bc0087078b0021c13dc008709290021c1bf4008700290021c125c008709c90021c127c008703c50021c05ac008703f10021c0f34008709310021c1274008700770021c000c008707a30021c14440087001b0021c0734008709970021c0ca4008705270021c0234008703270021c010c024707190091c020c024700b90091c0384024701270091c050c0247012300c6c06f4031b076500c6c03fc031b01ab00c6c073c031b08dd00c6c1ba4031b030100c6c1aec031b057500c6c0c6c031b011100c6c044c031b08ab00c6c1b8c031b022300c6c0964031b023900c6c00dc031b01cb00c6c11c4031b05bf00c6c15c4031b02a500c6c063403f7043903834073e07e201cf82958073e0f1601cf827b8073e12ca01cf83ac8073e123e01cf84868073e028e01cf80978073e0c2201cf831a8073e01d601cf847c80942035701bb00d5406f6092601bd824a806f60a5601bd838d806f6093e01bd8494806f6156e01bd862b806f6093601bd8017806f6093201bd837e806f6188a0c1080d5c0f1403570c5700d5c124c0357049500d5c14ac0357071b00d5c00bc0357049900d5c0f340357071900d5c050c0357012700d5c0384035700b900d5c022c0357008300d5c2adc035708ff00d5c126c0357092f00d5c1e2c035704f700d5c24a4035706fd00d5c05ac0357007500d5c0fc40357008d00d5c24c40357032900d5c0c9c0357078900d5c06ac037b08dd00dec243c037b06bb00dec1d94037b014700dec0444037b011300dec06f4039f06d700e7c18bc039f071300e7c155c039f00d301b74048e09260123824a8048e0a560123838d8048e18ae012380178048e13920123824f8048e078a0123824c8048e092e012381e68048e00860123838c8048e0286012380938048e01c20123805c8048e0116012380418048e156e0123847f8048e0936012384978048e0f160123827b8048e12520123837e8048e0052012380b58048e00ea012381f88048e12620123824e8048e00ee012380018048e0f46012382888048e0036012380e68048e011a012381948048e064e012383c48048e024601cf85798073e035601cf846e8073e121e01cf835d8073e0eca01cf80a38073e022601cf807f8073e0dae01cf83718073e061601cf8131814320357075900d5c1c4403570a1f00d5c234413f1012382498048e092a012382958048e0e360123862b8048e005e012384e48048e093e012381e28048e09320123824b8048e079a0123838c8048e0172012380418048e156e0123847f8048e0936012384978048e0f160123827b8048e12520123837e8048e02d60123803a8048e0cae012381948048e1626012380468048e093a012384988048e064e012382888048e024601ab80d58073e103201cf81ab8073e0e6a01cf83ac8073e0faa08dc80d5c0f1403570c5700d5c124c0357049500d5c14ac0357071b00d5c00bc0357049900d5c0f340357071900d5c050c035700b900d5c020c03570ab700d5c23fc0357049b00d5c24bc0357078b00d5c13dc0357092900d5c1bf40357016b00d5c01d4035703f100d5c02340357093100d5c0ca40357032700d5c1e24035701ab00e7c2374039f072700e7c2b8c039f09f9039a406ae079a01ab83ac806ae017a01ab8388806ae120609f88091c0f3c02470c470091c0434024705d10091c2024024706590091c16e4082d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9290005c126c0017049d0005c24bc0017078b0005c13dc001700030005c1e8c001703290005c149c001700290005c006c001700770005c1444001701cd0005c125c001706fd0005c265c001701230005c0634001700710005c153c0017006f0005c01d4001703cd0005c0234001703270005c0f140017000b0069c0f3c01a702ed0069c1c6401a701270069c050c01a700c50069c051c01a701130069c053c01a70c550069c1b5c01a707130069c1bd401a703510069c1d9401a700d30075c1d1c104100c581f880316125e00c5824980316092a00c583c5803160a5600c5831880316183200c58308803160c6a00c580968031616be00c58062803ae11f200eb8297803ae0eca00eb80dd80cba001703f10005c153c001707690005c124c001704950005c14ac001704ab0005c25940017078b0005c1e24001707870005c0d04001703470005c0d0c001709870005c21bc001704090005c122c001700af0005c002c01d708dd0075c03c401d701250075c050401d7014f0075c243401d700eb0308403c601f600f182aa803c611a200f185f3803c605e600f181ce803c6095e00f18250803c6084e00f180d1808120017054f0005c0d1c001704090005c03c4001702630005c06240017014f0005c0cb40017013f0005c002c0f95026381f88098e05ea026383c58098e0a22026383188098e112a026380968098e05e2026382518098e190e02d280a7c0fc4029f078b00a7c14ac029f014700a7c0444029f) (ReplayFast.packedGroup 1 0x17009d0005c010c001704930005c12540017052b0005c1c6c0017002f0005c126400170c570005c24c400170ab70005c23fc0017))))
def a16 : List (Nat × Nat) := [(5,0x32f87141f80af05602400f2041), (33,0x32f87141f80af0560240082011), (47,0x5d02b015009002080e8062010), (78,0x32f87142fe0fc05782b0120041), (98,0x197c38a17e0be05e01500a104f824010007f03e81e40ec06e02f00f0070010), (120,0x5a82bf95502580be05d82c810807d02680f007403001680a4048004), (145,0x35883b81c80cf05f02bc1580a8048021010007f03e81b80c805e02a0104062010), (167,0xd6217c04001fc0fa07903b80fc07802d), (198,0x6b107883501a00cf06002f815009004202000fe07d03701900a804f02080f8060010), (213,0xf9079035019e0a8048023808203a01c80d803c010), (222,0x65f0e285801f00800308104040011), (229,0x3e41e20e106f0340140099), (231,0x6b10be05e029c11007202a013008404001fc0fa079032017809e04d02280fc0780380180080022004), (253,0x65f0e285001f80f905782b0120041), (276,0x5f025808003e81d009a04501e00c005a029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f9044f4003e0926000f824a8003e0a22000f800d8003e125e000f862b8003e093a000f80018003e0f46000f84cb8003e1262000f803b8003e09a6000f817b8003e0aa6000f80058003e039a000f80148003e0a56000f838d8003e005e000f824c8003e0936000f84948003e11fe000f855b8003e001e0035837a800d60692003581a1800d607820035803a800d6006a009d824f802761866009d80428027602b2009d81e38027618ee009d8236802760812009d80ed8027603c6009d85ce8027608d6009d801b802760836009d80c2807fa006b0493001ac1254006b0511001ac006c006b092f001ac315c006b049d001ac000c006b07a3001ac265c006b0931001ac01dc006b04d3001ac154c006b000b001ac1164006b02d5001ac1074006b009d001ac31dc006b05ef001ac273413bd000f82498003e092a000f82888003e0036000f84978003e18ae000f824e8003e0006000f83d18003e132e000f84988003e00ee000f82698003e05ee000f80058003e039a000f80148003e011a000f84948003e156e000f824d8003e0a56000f838d8003e005e000f824c8003e0dfa000f82548003e11fe000f83c48003e0f0e000f81e48003e001e00358042800d6093e0035822c800d605aa0035820e800d6013a003581d8800d60786003581e0800d60de600358197800d60682003584c4800d617d600358245800d6151e00358057800d6053600358021800d612ba0035827e800d609e6003585ea800d60bde0035819c800d60eca00358372800d6069a0035801a8034e01a20952804ec124c013b0495004ec000c013b07a3004ec14ac013b071b004ec315c013b0ab7004ec24bc013b08ff004ec24a4013b049b004ec00bc013b0499004ec00a4013b02f7004ec0214013b049f004ec0b54013b049d004ec1444013b0997004ec1bf4013b078b004ec13dc013b0931004ec0204013b07fb004ec0384013b0159004ec0c6c013b060b004ec1a74013b0961004ec0c7c013b02a1004ec0c1c013b0115004ec1574013b0765004ec0c2c013b0c45030f40216078a008586198021602b200808021c27340a89000f81e48003e0ed2000f82498003e092a000f82888003e0036000f84978003e18ae000f824e8003e0006000f83d18003e132e000f84988003e00ee000f82698003e05ee000f80058003e039a000f80148003e011a000f84948003e156e000f824d8003e0a56000f838d8003e005e000f824c8003e0dfa000f847f8003e0f16000f827b8003e0f12000f83c38003e00ea000f80378003e0682000f81a38003e130e000f84378003e0782000f82048003e03b6000f82458003e05e6000f82358003e03ca000f80f18003e015e000f84ba8003e006e000f82508003e0086000f80ac8003e02a2000f80b18003e00fa000f82aa8003e0c36000f80248003e05da000f83748003e05c6000f800780216056a00858444812ba008704930021c1254008705110021c24bc008709750021c089c008708ff0021c14ac008704ab0021c1e2c008704a30021c10a4008704090021c154c008709970021c0ca4008709310021c24a4008705270021c010c010b01250042c0124010b031b0042c0ad4010b06310042c015c010b031f0042c0804010b04430042c111c04b10049824980126092a0049828880126125e004984ba80126044e004982a980126132e0049847f801260a56004982558012612520049855b801260e36004983c58012615aa00498629801260d22004984d68012603220049820e801260dd600498188801261862049e8021c1254008705110021c15540087061b0021c1874008706e90021c0b8c008703150021c0fa40087095b0021c18c4008700570021c0c6c00870191056a4002e1262000b862b8002e093a000b803b8002e0926000b824a8002e0006000b83d18002e0a22000b84978002e0036000b80e68002e0052000b84cb8002e0652000b84948002e0a4e000b80468002e156e000b824d8002e0a56000b838d8002e005e000b824c8002e0dfa000b847f8002e0f16000b827b8002e064e000b83c48002e0f0e000b824b8002e079a000b80218002e0ed2000b80918002e031a000b803a8002e00de000b80388002e0a9e000b804e8002e00160049824f80126083a004980d58012603f60049804280126011200498045801260286004980248034e068200d381a38034e068600d384c38034e10de00d382048034e091600d380578034e01e200d3846e8034e0d7a00d381788034e05a600d380fe8034e03ca00d38155825d2009304930024c12540093052b0024c1c6c0093049f0024c153c009309310024c01dc009305110024c24bc009301cd0024c265c009303290024c24a4009305270024c0234009308ff0024c12ac00930ab70024c12a40093078b0024c0174009303cf0024c0bb4009300d30024c03ac009306310024c04bc0093012d0024c1b9400930bdd0024c128c0093023b0024c0964009301130024c1644009301930024c062c00930ae70000c1e24000307870000c0d34000306ed0000c0e8c000304910000c123c000309890000c122c000300af0000c0cd4000304810000c000400930049030b4044e1262011380d68044e0882011380d38044e006e011382b38044e04420113839282a3a01d7054f0075c124c01d704950075c14ac01d7071b0075c127c01d7041d0075c0c6c01d701470075c03ac022706e30089c20c40227082d0089c063c022706eb0089c0d34022701f70089c0e8c022702f1035e403ae063600eb8176803ae0a9e00eb8295803ae0e3600eb824f803ae083a00eb83c5803ae023600eb81ea803ae115600eb82ab803ae050a00eb80e4803ae0c5e00eb80fb803ae0e6200eb844e803ae032603348069c153c01a7078b0069c1e2401a707870069c144401a706f50069c0d4401a703490069c262401a7082d0069c122c01a700570069c1b8c01a700af0069c06a401a70ae70069c164401a7074f0069c18c401a702e50069c062c01a703310069c0f4401a704810069c00040bad) (ReplayFast.packedGroup 3 0x35803a800d613ba00358037800d60006003583d1800d602ce00358288800d6003600358497800d618ae0035824e800d6132e00358498800d600ee00358269800d605ee003582a9800d6039a00358014800d6011a0035824d800d612520035855b800d6065200358193800d6076e003581dc800d607920035837a800d60dbe0035850f800d6070a0035839a800d60812003580ed800d603c600358235800d603ca0035801b800d612ea0035801a802760836009d840b80276000a009d8571802760dd6009d846e802760d22009d805e80276056a009d8601802760f02009d81e981b8a006b0511001ac07fc006b01fd001ac0b94006b043d001ac0614006b031b001ac015c006b0817001ac0c24006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5819380016081e0005820d800160e0e0005804e80016070a000581bf8001606ba000580028034e15c600d383848034e002a08dc804ec0b64013b0929004ec124c013b0495004ec1444013b068f004ec1b54013b0a8f004ec097c00ad003581e2800d609260035824a800d60a560035838d800d6005e0035824c800d6001600358007800d601b6) (ReplayFast.packedGroup 1 0x5816c8001612520005824980016092a0005828880016093a0005807f8001606520005849780016126200058293800160936))))
def a17 : List (Nat × Nat) := [(0,0x1ac42500ba0540260120086042019c07403801800b4020004), (2,0x65f0e284401fa0f107083001720b705602a013c09004001e4074038018008003c011), (5,0x197c38a0fc05782b0120041), (7,0x65f0e282dc15e0ac04f0240082010), (26,0xcbe1c505b82bc15809e04801e408203d), (33,0x7e83e41e40f107703a819e0cd), (36,0xcbe1c50bc03d81e20ea06782f816e0b2053021c10007f), (66,0xd620e406a030010007f03c81900a804f02080f8078030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78b0000c14ac000309510000c1554000307650000c0bcc000301bb0000c14cc000301c90000c071c000300010455403c6005200f1862b803c6093a00f18249803c6092a00f18288803c6125e00f18001803c60f4600f184cb803c6125200f1855b803c6093600f18295803c60e3600f18017803c6093200f1837e803c611fe00f183c5803c609ee00f18498803c608da00f185b1803c6010a00f18070803c602b200f1818d803c6093e00f18305803c608b200f1816a803c6083a00f1818f803c60bda00f184b0803c6022a00f18375803c6060e00f183e781d9201d700710075c0efc01d700250075c05640101007d8002801f60016007d800d801f60052007d8494801f60926007d824a801f6156e007d862b801f60936007d8295801f60e36007d8017801f60932007d837e801f611fe007d8497801f60f16007d827b801f6093a007d8498801f60a22007d829f801f6188e007d8191801f605da007d817b801f60182007d8069801f600fa054e8069c102401a701db0069c304c01a7046b0069c079401a700570069c25d401a7018f0069c0ad415a900c1803880306004a00c180ac811b200fb0c57003ec127400fb001b003ec124c00fb0495003ec144400fb092f003ec24c400fb0323003ec0bdc00fb0005003ec002c00fb0077003ec000c00fb07a3003ec073400fb02f5003ec00a400fb0997003ec0ca400fb0929003ec149c00fb052b003ec1c6c00fb002f003ec126400fb00db003ec01c400fb007d0060c0f0c018303c10060c0f140183035f0060c127c01830a9f0060c2a6c01830beb0060c17bc018309cd05f4401f60926007d824a801f60a22007d8498801f61252007d862b801f6093a007d8623801f605da007d829f801f605d6007d855b801f60936007d8295801f60e36007d8017801f60932007d837e801f60652007d8193801f6013a007d803e80306007200c181e48030606ee00c181c58030603c200c180db803060eca00c181b280306188a00c186078045a013b00c1004ec0f24013900c1805c80306010600c1804680306125200c1824980306092a00c1855b8030618ae00c1824d803060a5600c1838d80306005e00c1824c803060dfa00c1847f80306125e00c183c58030609ee00c1849880306065200c18193803060f0e00c1840780306071600c1824480306016200c1839a803060eb200c1843e82372013b008b004ec020c013b06f1004ec0234013b0929004ec124c013b0495004ec2adc013b0c57004ec126c013b052b004ec1c6c013b002f004ec1264013b06fd004ec23fc013b092f004ec1e2c013b04f7004ec24c4013b0329004ec0c9c013b0789004ec1e1c013b0019004ec02c4013b0489004ec262c013b080d004ec2f14013b0009004ec2374013b00bd004ec1554013b0adf004ec1c8c013b071d039740026011200098041800260182000985c2800260012009d83918307a003300b9000cc020c00330759000cc221411b9000580058001612620005862b80016093a0005803b8001609260005824a800160006000583d1800160a2200058497800160036000580e680016011a0005849480016156e0005824d800160a560005838d80016005e0005824c800160dfa0005847f800160f160005827b80016065200058193800160f12000583c380016000a0019804e8006606460019817b80066003200d3806d8034e02ce00d3803a8034e00e200d381c18034e06fa00d383788034e079200d381e08034e091e00d3838c8034e130a00d380418034e017200d382448034e016200d383ac8034e110a08dc800cc315c0033049d000cc006c00330493000cc125400330511000cc24bc00330931000cc027400330323000cc0bdc00330005000cc00a400330929000cc2adc0033049b000cc14ac0033071b000cc00bc00330499000cc1bf4003308ff000cc1e2c003304f7000cc1e2400330787000cc153c00330071000cc0efc00330025000cc0564003300190069c020401a700af0069c0f2401a7048b0069c1bd41311009d8002802760016009d84988027618ae009d824e8027600ee009d824980276092a009d8001802760f46009d828880276125e009d800d80276039a009d8014802761252009d855b802760936009d8295802760e36009d8017802760932009d837e8027611fe009d83c58027609ee009d80078027601b6009d82a78027618ee009d81df80276038a009d80128027602b2009d804080276007a009d817b802760076009d82f381d92001f00750007c01bc001f007101c4400160016000584988001618ae0005824e8001600ee0005824980016092a00058001800160f460005828880016125e0005800d80016039a0005801480016132e000580468001612520005855b80016093600058295800160e36000580178001609320005837e8001611fe000583c58001609ee0005819480016064e000582a98001609a60005817b80016001e0005806d8001602ce0005803a8001600de0005800280276153e009d854d80276006a009d82f780276070a009d81bf80276013a00d381e48034e0782007c801ac273413bd0005824980016092a00058295800160e36000580178001609320005800580016001e0005806d8001600de0005803a800160006000583d18001602ce00058288800160036000584978001618ae0005824e80016132e000584988001600ee000582698001605ee000582a980016039a0005801480016065200058494800160a4e0005804680016156e0005824d800160dfa0005847f800160f160005827b80016064e0005824f80016078a0005801a800160e32000580418001601c2000580de800160eca0005807f80016000a00d3804e8034e081200d380ed8034e085200d380f18034e08d600d3801b8034e03fe00d380fe8034e087a00d383648034e00ae00d382238034e088a0200804ec02e4013b0083004ec124c013b0495004ec1e24013b0787004ec0e14013b06ed004ec1244013b048f004ec2614013b0489004ec02c4013b0759004ec221411b9) (ReplayFast.packedGroup 3 0x18288800061252000180028000600ba000180058000612620001803b800060006000183d180006125e0001800d80006039a000180148000606520001829380006011a0001855b80006093600018295800060e36000180178000609320001837e8000611fe000183c58000609ee000181938000601d6000182a780006079e000181768000601e2000180378000606a2000181a6800060782000181d1800060e3200018044800060116000180708000600020113846e8044e0dd20113835e8044e0536011381788044e05a6011381798044e0c36011381718044e12b60113802b8044e031e011382c88044e035a011381ff81982000300770000c1444000301cd0000c0d34000303a30000c0bb40003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30000c1e8c0003092f0000c006c000301cd0000c00a4000309970000c2adc0003049b0000c14ac0003071b0000c00bc000304990000c1bf4000308ff0000c1e2c000304f70000c31dc00030001002fc0bdc00bf005f0044c134c011301f50044c01bc0113054f0044c0bb403890001803e8000618ee0001862b80006093a0001824980006092a) (ReplayFast.packedGroup 1 0xc01f400030c570000c1274000304930000c1254000305110000c24a4000300050000c0174000309310000c01dc0003))))
def a18 : List (Nat × Nat) := [(0,0x197c38a0af0560240082010), (2,0x197c38a0af0560278120041), (4,0x1ac428204f024810407003601800b805a0290120080022004), (7,0x1740b604f01fc08203f), (12,0xcbe5540a0831410806e02f013c08a0300168080022004), (26,0x2000f907903c41d40e405f02dc15e036), (62,0x197c38a0bb05782b0120041), (78,0xcbe1c50a082d81580a802080e807003601800b8040011), (96,0x358830010007f03701900bc05402080dc060020), (105,0xfd07903901a80cf05f02ec16e0af04f8210074036), (117,0x358830010007f03701900bc05402080f006e030), (120,0xcbe1c507e82dc12004101f00f0060020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d0009c315c0027049b0009c124c002704950009c1e1c002704890009c148c002700b10009c004c008f07350023c0064008f03b103f3400fe0dde003f8247800fe02ce003f862b800fe093a003f8249800fe092a003f8288800fe125e003f84cb800fe0652003f8498800fe1252003f8293800fe005e003f8295800fe0e36003f83c4800fe0f0e003f84c2800fe0912003f8058800fe0032003f81e1800fe0782003f81e2800fe102e003f81bd800fe093e003f8147800fe153e003f854d800fe17d60be88005c124c001704950005c315c00170ab70005c23fc0017052b0005c1c6c0017002f0005c12640017049b0005c24bc0017078b0005c13dc001709290005c1bf4001700290005c0014001700eb0005c00040017049d0005c24c4001707890005c1e1c001709c90005c127c001706570005c0f14001700850005c01cc001700750005c1bbc0017048f0005c002c007f0387001fc22f4007f0985001fc1024007f0489001fc02c4007f0019001fc011c007f003f002fc2e7400bf0765002fc148c00bf041b002fc101400bf0427002fc105c00bf0667002fc0bb400370929000dc124c00370495000dc1444003700ff000dc24c40037056f000dc2a3c0037027d02b640066011a001984948006609260019824a80066156e0019862b80066093600198295800660e36001980178006609320019837e8006611fe00198497800660f160019827b8006612620019819480066064e0019800c81c62001704930005c1254001707890005c14ac0017071b0005c00bc001704990005c315c00170ab70005c24bc001708ff0005c24a40017049b0005c27240017049f0005c0214001700730005c1bbc0017048f0005c26240017006f0005c125c0017078b0005c13dc001706fd0005c03ac0017049d0005c24c4001705110005c002c003703cf000dc311c0729000b82498002e092a000b862b8002e156e000b84978002e11fe000b84948002e0936000b82958002e0e36000b80178002e0932000b824f8002e010a000b81f88002e078a000b80468002e0dfa000b83c58002e09ee000b84988002e0652000b81938002e0f0e000b81768002e0e32000b80708002e024e000b80a18002e02b2000b800c8002e037a000b80a78002e0162000b83b28002e1832000b831a8002e0376000b847c812b2001300050004c0004001300290004c0234001309290004c124c001304950004c2adc00130c570004c126c0013052b0004c1c6c0013002f0004c1264001306fd0004c23fc0013092f0004c1e2c001304f70004c1274001309310004c0ca4001303270004c1444001306e70004c0024001709c90005c127c001703c50005c0214001700730005c01d4001709250005c0e040017024d0005c0f3c001702ed0005c1c64001700830005c02e4001700e10005c1d64001701bd0005c2374001707650005c1d5c001701b901ba400260dce0009824980026092a0009862b80026156e0009847f800260a560009838d80026005e0009824c80026093600098497800260f160009827b8002612520009837e800260052000980028002601d600098000800260006000983d180026011a0009824e8002612620009819480026064e000982888002601b6000980b38002600e60009803a8002600de00098492800260702000981c880026049a000981e78002608120009802e800260e6a000986098002600ae0009841680026031e0009824f800260b22000981e280026035a0009838c8002606ea00098041800260eae000984af82372000b00010002c124c000b04950002c14ac000b071b0002c00bc000b04990002c315c000b049d0002c24a4000b09310002c1444000b03c70002c0f34000b03c90002c0f2c000b04970002c1b9c000b00db0002c0bf4000b00730002c01d4000b09250002c0e04000b03910002c0dd4000b04090002c0174000b01050002c067c000b0c130002c1644000b018f002b4000600520001824980006092a00018001800060f460001849480006156e0001862b80006093600018295800060e36000180178000609320001837e80006093a000184978000612620001819480006064e000183c4800060a220001817a8000600ee0001800d80006039a0001800580006000a000181758000600fa000180008002601b6000980b38002600de00098038800260dda0009824880026158e0009802f80026079e00098004802260792008981e5802260972008981c68022613ae008984c5802260372008980db802260eca0089829080226188a008986078045a001304930004c1254001305110004c24c400130c570004c1274001309290004c017c001303cf0004c1bb4001304910004c2b1c0013008d0004c2adc0013049b0004c14ac0013071b0004c00bc001304990004c1bf4001308ff0004c24bc0013078b0004c13dc001303290004c0c9c001307890004c1e1c001300890004c1c64001300830004c027400130009005ec12e4017b098b005ec1224017b00b1005ec1cd4017b072d005ec21f411b90009862b8002609260009824a800260a560009838d80026005e0009824c800260e3200098045800260106000980468002609360009819480026064e000983c4800260f0e000981d180026001200bd846e802f6017a011382aa8044e15be011383918044e0e3a0113826c81a02013b0493004ec1254013b0789004ec1e1c013b04b7004ec1b74013b098b004ec0064013b04890058402260dda0089824880226158e0089862b80226093a0089824980226092a008982888022612520089802e80226011a0089824d802260f12008983c3802260762008981e18022607820089825b802260dba008981b0802261316008980dd80226036e008980c9802260912008983b2802260a46008982c88022601620089862280226002600898174802260e6a07e6802fc1bb400bf0491002fc2b1c00bf0493002fc125400bf052b002fc1c6c00bf002f002fc126400bf0c57002fc0e4c00bf038f002fc0f2400bf03c1002fc02740e31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f84988017e0a4e005f80d68017e0baa005f82f38017e05b2005f82d98017e03b2005f82968017e0d1a005f814a8017e151e005f86558017e04b2005f82238017e080204e68009c315c0027049d0009c124c002704950009c1444002709290009c01740027052b0009c1c6c0027002f0009c1264002700730009c1bbc0027006f0009c01d400270ab70009c23fc0027049b0009c24bc0027078b0009c13dc002706fd0009c00a4002700eb0009c24c4002707890009c2bcc002701bb0009c06dc002701930009c1d94002705910009c3114002702e90009c004c00bf098b002fc123400bf0925002fc12ec00bf06ed002fc102400bf0979002fc011c00bf0c15025b4011e083e004780e1807fa0027) (ReplayFast.packedGroup 2 0x3ec315c00fb049b003ec311400fb0929003ec124c00fb0495003ec2adc00fb052b003ec1c6c00fb002f003ec126400fb06fd003ec0ca400fb0327003ec1c6400fb0019003ec038400fb011704fa4017e093a005f82498017e092a005f82888017e1252005f802e8017e125e005f84cb8017e0652))))
def a19 : List (Nat × Nat) := [(0,0xcbe1c505782b0120041), (2,0x197c38a0ac048010407a011), (4,0xcbe1c505f02b012008e02080c0058011), (5,0xcbe1c507e02f815809002080c005a011), (9,0x197c38a0be057027c132090047010407e03c01800b4040011), (12,0xcbe5540e2810407803801800b4040011), (13,0xcbe1c5070833c1760b7054828013a099), (31,0x65f0e283f41e20ae04f010407803001700b403c011), (35,0x5f02dc1640a904c825810e036), (47,0x65f0e283f41e20c005702b014209f04d826012008e), (62,0xcbe1c5057026010006102080f007003001700b4040011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19817e80f3a001304930004c12540013052b0004c1c6c001304970004c0fc4001303c50004c0f34001300050004c283c0013048d0004c0004001300290004c24a400130ab70004c315c0013049b0004c00bc001304990004c1bf4001308ff0004c24bc0013078b0004c13dc001304a90004c1274001309310004c14440013020d0004c1f24001300730004c01bc001309250004c0174001301050004c0d3c001303530004c0064001300090010c0bdc004307190010c049c004301430010c05640043014f0010c3064004306350010c1b94004308f90010c06a40043074f01994006609260019824a800660a220019800080066000a001980178006618ae0019855b8006611fe0019824d800660a560019838d80066093200198497800660f160019827b8006612520019837e800660052001981e280066041a001983e48006612620019824e8006605fa0019850780066091a0019849280066079e0019803980066069e001981e68006606960019802c800660e3200198093800660286001980ac80066029e00c48004c00bc001300050004c283c0013048d0004c0004001304930004c125400130c570004c2adc001308ff0004c126c0013052b0004c1c6c001304990004c24bc0013078b0004c13dc001309290004c1bf4001300290004c0f14001304970004c0834001309250004c01cc0013006f0004c0d4c001304090004c1444001307c90004c24c40013049d0004c0bf4001303cf0004c30340013034f0004c04140013005d0004c01c40013031d0004c000c001307a30004c265c001303290004c149c0013008d0004c0c9c00130c010004c173c001301e10004c06ec001302810004c0cf4001303330004c0e84001309470004c2374001306e90004c032c00130009000cc2a1c00330297000cc090c00330975000cc09640033044f035f40026062200098144800261236000984ba800260242000983928002611f6000982b38002607e604808002c0004000b00290002c124c000b04950002c000c000b07a30002c24a4000b0ab70002c315c000b049b0002c14ac000b071b0002c00bc000b04990002c1bf4000b08ff0002c24bc000b078b0002c13dc000b049d0002c24c4000b03290002c1444000b00090002c0bdc000b0b750002c016c000b00210002c2a84000b049f0002c0f14000b00190002c125c000b016b0002c001400250019824980066092a00198295800660e360019862b80066126200198494800660006001983d18006606520019828880066093a0019855080066093e0019801480066125e001984cb800660a4e001980178006609320019847f800660f1600198598800660bce0019818880066051200198148800660eca00198455800660dd6001980de8006602220019806380066025205968002c124c000b04950002c1444000b09310002c315c000b049d0002c0bf4000b09290002c00bc000b00090002c016c000b06e70002c0004000b09250002c0f3c000b00550002c14ac000b071b0002c1264000b006f0002c0e44000b01050002c2dd4000b00030002c1e8c000b03290002c0bdc000b0aa10002c127c000b03c50002c24bc000b09970002c149c000b0c010002c0084000b0005000cc00a4003308ff000cc1e2c00330497000cc173c003301bb000cc078400330363000cc0dd400330019001fc162c007f04ef001fc0c44007f0291001fc22ac007f06eb001fc0444007f00cb001fc238c007f0121029e400660742001981f88006600520019824980066092a00198001800660f4600198295800660e36001980178006609320019847f80066125e0019825580066065200198193800660f160019818a8006600160019846e800660dd2001980658006611c60019814b8006602760019825180066025a062e8005c215c0017013d04a440026000a000980008002609260009824a800260a560009838d80026005e0009824c8002618ae0009824e8002612620009800a8002605fa000980398002600ea000980048002e00160019808280e02002b0029000ac124c002b0495000ac14ac002b071b000ac00bc002b0499000ac315c002b049b000ac24a4002b08ff000ac24bc002b0ab7000ac036c002b0085000ac2724093d001380398004e00ea03808005c24c400170c570005c1274001700090005c0414001700050005c0004001704930005c1254001700030005c1e8c0017052b0005c1c6c0017002f0005c12640017000b0009c036c002700730009c01d4007d0009824980026092a0009862b80026156e0009847f800260a560009838d80026005e0009824c80026093600098497800260f160009827b8002612520009837e800260052000980028002601d600098000800260006000983d1800260012001380058004e01b6001380b38004e00e60013803a8004e007e0013800980056013a001582d980056002a001981e180066078a001981b480066093e0019854f80222002b0493000ac1254002b0003000ac1e8c002b009d000ac0764002b052b000ac1c6c002b002f000ac1264002b00db000ac01cc002b0167000ac00a4002b0c57000ac1274002b0511000ac24bc002b0997000ac0ca4002b0931000ac24a4002b0527000ac126c002b0789000ac1e1c002b0719000ac0064002b007d000ac020c002b008b000ac02c4002b0765000ac1224002b02d9000ac1a34002b098b000ac14b4002b06e9000ac2a3c002b048d000ac0c54002b0295000ac00540173074b005cc249401730503005cc1c24017302ef005cc1064017302df058e402760926009d824a802760a56009d838d80276005e009d824c8027601b6009d8039802760006009d83d18027602ce009d80148027618ae009d824e802761252009d8497802761262009d8194802760a22009d85e6802760bce009d824f802760eca009d81e2801f20113049d0044c124c011304950044c14440113092f0044c265c011303290044c24c4011309290044c149c01130c6f0044c14b4011306410044c0a5401130a8f0044c216c12e9) (ReplayFast.packedGroup 3 0x4f85828013e0dda004f83db8013e15ca004f84278013e119e004f82518013e062a004f83748013e046e05ba801fc0fc4007f0997001fc0ca4007f0527001fc2ce4007f0851001fc0c44007f0307001fc2a1c007f0161001fc0c54007f030b02804008607e20021850780086091a0021819480086125e002184988008612520021829380086064e0021824980086092a0021828880086069e00218010800fe0df6003f8411800fe10a2003f846e800fe060e003f807d800fe02c2003f818581402004301050010c0174004303cf0010c2dac0043020b0010c0ba4004303530010c213c004301310010c013c0a610019837e800660a56001983c58006609ee001982888006601d600198042800660a9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21824b80086079a002181768008600320021803c800861866002180b28008602c6002180ab8008605ee00218082800860a220021802e8008607e2002181e280086000200218001800860f46002184cb800860dfa002183c58008609ee00218255800860042003f84b6800fe0922003f801f8013e0a9e004f81e78013e16d6004f81058013e05d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21824a80086156e002184978008611fe0021849480086005200218295800860e36002180178008609320021862b800860936002180048008612620021824e80086000a) (ReplayFast.packedGroup 0 0x860926))))))
def a20 : List (Nat × Nat) := [(2,0xcbe1c50560240082011), (4,0x32f87141f80ac04801e4082020), (5,0x8003e81d00d804d0100074028011), (9,0x2b815809e03f810407e02c), (10,0x32f871412004101f00f0060011), (12,0x1ac41c80d4067830014009f048021010007f03c81900a804f02080f0060010), (16,0x65f0e283f01c20ac04f82400f2041), (68,0x32f87142000fd07c83c41800b705702b0152090)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52b0019c1c6c0067002f0019c12640067049b0019c0bf4006700730019c01bc006700710019c24940067034f0019c0d4c006703cf0019c1024006702ed0019c304c006700570019c063c006705910019c017c006709790019c06ec006700470019c1d940067034b0019c016418290009800280026141e000982468002600020009862b80026093a0009824980026092a0009828880026125e00098001800260f46000984cb8002606520009849880026125200098293800260a560009838d80026005e0009824c8002600120033824f800ce0066003b817e800ee0f92003b8039800ee00ea003b8037800ee00e2003b8492800ee00ba003b8082800ee183a003b81a9800ee083a003b802b800ee0352003b82c8800ee0316003b801b800ee047a003b80e8800ee04b2003b84ba800ee08a6003b822781cc2006704930019c12540067052b0019c1c6c006700090019c127c006704970019c0f34006700050019c0004006700290019c0ca40067092f0019c24c400670c570019c1274006709290019c000c006707a30019c149c00670ab70019c126c0067002f0019c1264006706fd0019c23fc0067078b0019c13dc006704ab0019c12a4006703270019c144400670b490019c05640067015f0019c05940067003f0019c1d9400670c450019c015400670b3d0019c0c540067003d0019c0c0c006702970019c2374006704a30019c249c0067012d0019c0bb40067003b0019c0104006700450019c18bc006705a70019c0ecc006700cf0019c0204006706e50019c01e40067005d0019c0414006700330041c01440107033d0041c056c0665007981a2801e600a20342801ec0ca4007b092f001ec24c4007b0c57001ec1274007b0929001ec124c007b0495001ec000c007b07a3001ec149c007b052b001ec1c6c007b0009001ec127c007b0055001ec2cf4007b0315001ec126c007b0ab7001ec23fc007b078b001ec00bc007b0499001ec13dc007b0497001ec1bf4007b0029001ec2d24007b0159001ec00fc007b0765001ec3114007b0165001ec057c007b03cd001ec0014007b0511001ec265c007b04a9001ec1ba4007b0a8f001ec15ac007b0643001ec21c4007b00d5001ec150c007b0455001ec0bb4007b0041001ec187c007b0501001ec1b94007b0b5f001ec0c1c007b03b3001ec0eac007b03d1001ec0f4c007b005b001ec1074007b0079001ec31cc007b0337001ec00f40107040505d6401e600ba00798082801e604b20079864a801e604420036802dc1fe40a9d0055824980156092a00558295801560e360055800480156093e0055855b8015618ae0055824d8015611fe00558497801560f16005580178015609320055827b80156092e00558494801560dfa00558014801561692005580ac80156007e005583b28015602ca005581e680156000a0055824e801561262005582888015605ee005580408015608da005581d980156078600558176801560076005580208015600aa005b83748016e0d46005b837a8016e0686005b819d8016e0662005b828f8037a00ab0493002ac125400ab0003002ac1e8c00ab0329002ac24c400ab0929002ac23fc00ab052b002ac24bc00ab04ab002ac1c6c00ab002f002ac126400ab0ab7002ac315c00ab049b002ac1bf400ab049d002ac149c00ab0511002ac265c00ab0029002ac125c00ab03cd002ac002400ab049f002ac1e2c00ab04f7002ac2d2400ab0159002ac00fc00ab0765002ac311400ab0001002ac16cc00ab02f7002ac020400ab03b3002ac015400b702a3002dc11b400b70041002dc00ec00b702ed002dc001400b700eb002dc153c00b70165002dc057c00b70157002dc054400b704a9002dc0c9c00b70303002dc237400b7005b003cc01e4010708030041c0c2c010700cf0041c1b94010702350041c16c4010702e30041c01f401070c730041c0d14010703430041c0cdc01070c8d0041c1cac1149007d802e801f6020a007d85b5801f6192a007d80d08159a00f3012f003cc04e400f30b5f003cc030c0c3d005b81768016e079a005b83c58016e0a22005b84278016e0efe005b82808016e063e005b80978016e025a005b81858016e0dca005b82518016e191a005b811a8016e17c2005b802e8016e020a005b85b58016e0ea607b6802ac108400ab0165002ac125400ab078b002ac14b400ab0315002ac1dfc00ab0c3f002ac04b400ab06e9002ac0a5c0945003f8014800fe0926003f824a800fe0006003f83d1800fe18ae003f824e800fe1252003f8288800fe061a003f816d800fe0042003f817b800fe08da003f8176800fe0432003f81cc82a3a004304930010c1254004305110010c24bc004309970010c0ca4004309310010c24a4004305270010c2e9c004309bd05474002609260009824a800260a560009838d80026092e000981e680026000a000980008002600520009862b80026093a0009828880026125e00098001800260f46000984cb800260652000984988002612520009829380026005e0009824c8002609360009847f80026156e0009818e80026078a000981f880026001200218176800860042003f83e4800fe18b2003f8042800fe02b2003f80b1800fe02ca003f817b800fe007e0055807f80156009e0055818880156150e0055818a801560c5e00558280801560fb200558185801560c6a0055818381432009f03f10027c1444009f091b0027c14f4009f03070027c1f64009f01610027c0c2c0c59003f8295800fe0e36003f824b800fe079a003f8288800fe0eca003f82e7800fe0076003f8600800f2004300090010c0bb4004303c50010c0c74004304930010c12540043052b0010c1c6c004304970010c0f34004300050010c00a4004300030010c1e8c0043002f0010c126400430c570010c12740043049b0010c24a4004308ff0010c24bc00430ab70010c24c4004303290010c1444004300190010c0bdc004300790010c30cc004301630010c059400430021001fc1d94007f05cf001fc3154007f09c7001fc0c440a79) (ReplayFast.packedGroup 3 0x4990018c1bf4006308ff0018c1e2c006304f70018c0b74006302250018c1454006302590018c00ec0063020b0018c0d4c006301370018c012c00630031001ec182c007b01570239400ee0aa6003b8002800ee0002003b81a7800ee0792003b8019800ee1262003b862b800ee093a003b8082800ee0926003b824a800ee0a22003b8494800ee00ba003b8004800ee0006003b83d1800ee079e003b82c8800ee05da003b80d6800ee00be003b8078800ee160e003b802c800ee0812003b802380d2a006709310019c315c0067049d0019c0414006704930019c1254006705110019c24a40067005d0019c0bac006700090019c001400670a0f0019c1234006700010019c00a4006700030019c1e8c0067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4930018c1254006305110018c24a4006300570018c063c00630ab70018c12a4006306e50018c0014006300010018c0d3c006303c90018c3034006300330018c24c400630c570018c1274006301050018c0174006300290018c24bc006300030018c1e8c006309970018c0ca4006305270018c02340063049b0018c14ac0063071b0018c00bc0063) (ReplayFast.packedGroup 0 0x63))))
def a21 : List (Nat × Nat) := [(4,0xcbe1c507e02b0120041), (16,0x197c38a10007c83c419e0b0), (24,0xcbe1c506d02dc15809f048021c08202e), (25,0x197c38a0ac04f824008203f), (31,0x32f87142800f9070824008203e), (39,0xd621c50be05e01e20e106a034014008003f81f40f20680320150078038), (45,0x5b024010007f03b01b80bc03e01c00c802c010), (60,0x5702b013c09002080c403c010), (62,0x3c81b60d406782dc1580a004f824011a084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x90015c0014005700010015c00a4005704930015c1254005700030015c1e8c005709290015c2adc00570c570015c126c0057052b0015c1c6c0057002f0015c1264005706fd0015c23fc0057092f0015c1e2c005704f70015c0d3c005703c90015c00c40057002b001dc0c2400770b5f001dc01140077003b0025c056400970c350025c1834009707630025c127c0097031b0025c22ac0097041d0025c0a140d390045800480116000a004580008011609260045824a801160006004583d18011618ae00458295801160e36004581e080116078a004581a580116093e0045816a8022200770005001dc00040077034f001dc0f2400770031001dc00ac00770033001dc24c400770c57001dc127400770105001dc124c00770495001dc144400770929001dc017400770009001dc00a40077092f001dc000c007707a3001dc265c00770329001dc149c0077007f001dc0204007702ed001dc0bdc00770059001dc2dac0077007d001dc31b40077034b001dc111c00770441001dc0a7c160500318019800c618ae0031824e800c609260031824a800c60a2200318494800c600ba00318004800c6000a00318014800c60006003183d1800c6156e0031824d800c60a560031838d800c6005e0031824c800c60dfa0031847f800c6125e003183c5800c609ee003182a7800c6077e00318012800c601d6003180aa800c602c60031817b800c6004e02148015c24a4005704930015c125400570ab70015c12a4005706e50015c1444005700570015c00cc005709310015c315c0057049d0015c04140057005d0015c0024005700050015c0004005700290015c000c005707a30015c126c0057052b0015c1c6c0057002f0015c1264005706fd0015c23fc0057092f0015c1e2c005704f70015c063c005700310015c00ac007703cf001dc1644007702ed001dc06b40077005f001dc25e40077033d001dc06ec00770353001dc1d9400770137001dc3114007700d1001dc182c0077015f0232400ae1262002b8018800ae006e002b8494800ae0926002b824a800ae156e002b8254800ae0dca002b8288800ae00ae002b8002800ae0002002b81a7800ae0792002b8019800ae18ae002b824e800ae020a002b802e800ae0012002b8014800ae125e002b8001800ae0f46002b84cb800ae0652002b8293800ae0936002b8295800ae0e36002b8017800ae0932002b837e800ae11fe002b83c5800ae09ee002b8255800ae0416002b81a9800ae026e002b8305800ae02b2002b80ab800ae0076002b812c800ae043a002b8111800ae151e002b84ba800ae0536002b801e800ae05e6002b85f0800ae00560045803480116074e004582828011617c60045817b8011600b2004585b58011618da004581a58011607f60045816182c0a005702e90015c00ac008b0c8f0022c05ec0679003d8105800f608e6003d8035800f605d2003d81d3800f617c60b6a801dc12540077078b001dc08e40077023f001dc1ba4007704a3001dc0134126d) (ReplayFast.packedGroup 4 0x3180188012e077e004b80128012e0752004b81e48012e02a6004b80aa8012e15f2004b837a8012e1156004b84c48012e0916004b80578012e09f2004b85548012e15b6004b81a48012e05ee004b814482cc2008309310020c315c0083049d0020c0414008304930020c1254008305110020c24a40083005d0020c0024008300050020c0004008300030020c1e8c0083052b0020c1c6c008300450020c127c008303c50020c0104009703c70025c0f24009703cb0025c31dc009706f50025c20840097020b0025c10240097019f0025c304c009705910025c063c00ad0045824e80116004e0045816a80116011205b28020c00cc0083003b0020c05640083002b0020c24c400830c570020c1274008301050020c0bac008300090020c0014008300290020c124c008304950020c14440083092f0020c000c008307a30020c265c008303290020c24a4008305270020c01fc008300810020c0bb4008302f70020c014c008300510020c2cc4008305e70020c1bd4008303490020c1d94008302910020c24fc008300410022c2a3c008b08210022c2f6c008b082502ac400ee0012003b8000800ee0052003b8249800ee092a003b8001800ee0f46003b8494800ee156e003b862b800ee0936003b8295800ee0e36003b8017800ee0932003b837e800ee11fe003b8497800ee0f16003b827b800ee093a003b861a800ee0c1a003b824f800ee0636003b8013800ee083a003b834e800ee03b205b28015c00cc0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8002800ae0052002b862b800ae093a002b8249800ae092a002b8288800ae125e002b8001800ae0f46002b84cb800ae0652002b8498800ae1252002b8293800ae011a002b855b800ae0936002b8295800ae0e36002b8017800ae0932002b837e800ae11fe002b83c5800ae09ee002b83c4800ae0f0e002b8019800ae005600318020800c60a9e) (ReplayFast.packedGroup 1 0x1b06f50006c0d0c001b034f0006c2624001b001f0006c122c001b00af0006c00340063007b056d400ae0012))))
def a22 : List (Nat × Nat) := [(6,0xeac70332f87142fe12e05702b013c090037019009e04101f00f406e02c0110048020004), (21,0xcbe1c5056027c120041), (29,0x32f87142fc0b7056024008203e), (30,0x28013a06f02fc16e09f04702000f404101f00f007602a), (34,0xcbe1c507e83e41e20c005b82b8158090)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1627 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1627 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1627 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1627 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1627 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1627 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1627 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1627 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1627 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1627 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1627 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1627 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1627 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1627 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1627 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1627 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1627 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1627 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1627 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1627 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1627 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1627 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1627 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1627 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1627 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1627 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1627 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1627 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1627 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1627 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1627 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1627 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1627 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1627 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1627 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1627 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1627 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1627 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1627 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1627 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1627 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1627 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1627 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1627 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1627 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1627 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1627 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1627 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1627 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1627 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1627 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1627 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1627 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1627 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1627 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1627 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1627 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1627 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1627 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1627 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1627 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1627 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1627 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1627 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1627 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1627 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1627 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1627 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1627 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1627 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1627 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1627 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1627 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1627 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1627 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1627 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1627 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1627 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1627 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1627 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1627 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1627 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1627 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1627 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1627 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1627 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1627 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1627 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1627 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1627 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1627 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1627 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1627 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1627 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1627 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1627 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1627 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1627 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1627 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1627 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1627 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1627 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1627 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1627 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1627 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1627 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1627 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1627 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1627 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1627 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1627 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1627 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1627 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1627 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1627 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1627 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1627 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1627 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1627 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1627 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1627 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1627 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1627 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1627 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1627 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1627 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1627 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1627 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1627 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1627 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1627 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1627 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1627 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1627 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1627 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1627 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1627 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1627 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1627 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 20, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1627 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8916) : outRef i%2≠0 → outRef i/2<1627 ∧ newAt (outRef i/2)=i := by
  by_cases he0_70 : i<4480
  · by_cases he0_35 : i<2240
    · by_cases he0_17 : i<1088
      · by_cases he0_8 : i<512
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
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
          · by_cases he12_14 : i<896
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
      · by_cases he17_26 : i<1664
        · by_cases he17_21 : i<1344
          · by_cases he17_19 : i<1216
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
          · by_cases he21_23 : i<1472
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
        · by_cases he26_30 : i<1920
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · by_cases he33_34 : i<2176
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
    · by_cases he35_52 : i<3328
      · by_cases he35_43 : i<2752
        · by_cases he35_39 : i<2496
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
          · by_cases he39_41 : i<2624
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases he43_47 : i<3008
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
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
      · by_cases he52_61 : i<3904
        · by_cases he52_56 : i<3584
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
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
            · by_cases he58_59 : i<3776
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
        · by_cases he61_65 : i<4160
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
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
  · by_cases he70_105 : i<6720
    · by_cases he70_87 : i<5568
      · by_cases he70_78 : i<4992
        · by_cases he70_74 : i<4736
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
      · by_cases he87_96 : i<6144
        · by_cases he87_91 : i<5824
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
        · by_cases he96_100 : i<6400
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
    · by_cases he105_122 : i<7808
      · by_cases he105_113 : i<7232
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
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
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
        · by_cases he113_117 : i<7488
          · by_cases he113_115 : i<7360
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
      · by_cases he122_131 : i<8384
        · by_cases he122_126 : i<8064
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
        · by_cases he131_135 : i<8640
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8916 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8916 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8916 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8916 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8916 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8916 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8916 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8916 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8916 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8916 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8916 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8916 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8916 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8916 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8916 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8916 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8916 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8916 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8916 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8916 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8916 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8916 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8916 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8916 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8916 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 27, newAt (1600+i.val)<8916 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1627) : newAt i<8916 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
