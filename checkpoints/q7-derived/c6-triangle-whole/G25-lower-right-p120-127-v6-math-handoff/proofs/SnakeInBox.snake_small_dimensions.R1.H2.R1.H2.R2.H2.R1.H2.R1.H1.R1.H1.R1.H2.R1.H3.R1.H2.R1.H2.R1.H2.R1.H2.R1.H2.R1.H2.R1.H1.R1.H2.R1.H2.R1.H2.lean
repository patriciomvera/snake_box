import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x18ad0ca3c6860d40246204020ef98ac22a18a2627c893a2a0408cf7d0b082c03dd42bf3dd0e4605f8e3e05f017b38ee22f33bc5f125b85a11680af7170c5c2249057e2f905d4174c9422504ad22b449112f98af827b03550abc9711fac7e805bc5f317c043f10c43480a1023108e4145 else (if page < 2 then 0x5e24f413d00f4a5558f455d5cf4755522c18ade2a789b56285a70998553099f569464d583c646550153f568445c5838187060d4e5537d4d8535a2cf8b222be8ace2a444850d9437d22d43550e749310d84cc922c8b1e2bd8aca2a3270cf5c273e2bc8a887b51ed8e1f39306264080f0d else 0x64f993d64f148d5cd948e5cdd4905f15738524573b5f194945cf17c95fd23298ca23268c722df8b562ce8b162bb5c063258b7a2c48aea2584d2d3575b8134a4d5935b8c922dd8b0e25749712645ae92665af17768c662dc8b0a2b88aa228389590f758dd0f6443563b40d90354109040)) else (if page < 4 then 0x67d99f579c19f2790997665d1c917509b3d7231c8b6ce1d3d6b4dad27501a51693dd3969399f067a19ec67adc56679995f6575c846571c1b6b319d667659d46d05b346cbdb2e6525ad86b25ad66b2dac56b0d8cb6329a3168bda2e68b1a2a67c59e267919de67758bf62f98bd6505940 else (if page < 5 then 0x6b95ae48369a6867f99fd67f20d067ee0cb832997a515545e51594b852e9fa07e7e088771ddbe7729dbf7f29dc57745dc07719dc974b930a4bfd2fb4d8936371dd1ff49ad26c49bdbf17b25c057ac9bea7ac5c0d7d51bec7aedbfe6d1db4b7d4defa79d5adf6b69ade7925a6269819f3 else 0x82f20b982f61d382fe1d783021d8876620f82360907ea61767eae17487d21757eaa2067dc9f717de616b7cddf438696173869a16f86f21718691ddd7791ddc857dd8d765dd8c8511d1b7495d1a70c1c2970a1c2b7099c2e70b5c2784c9b2c57a164b59616525945b505955654595d656))) else (if page < 9 then (if page < 7 then 0x1c587121c346f41bac6e51b7055e157455b155054b14e850e13f84ef13804ce1298471831d4ca604580e60257f85f517ca5ead7995e0d73e5c116f05b4967256e55594fc53a74acd19e444d0453e30f4c3958e043478c212c80a0226a080b1e60657117c36b0b3c25a062010f82de0b8 else (if page < 8 then 0x42cd0b142bd0a6427d0704190ffb3fdcff23facfc73ee8fb03e80ee73b8ced63abce9839bcdb236bcda43628d6e2f1cbc52ef8bb62e84b8e2dd8b692d1caba2adcab52ac0aa62a78a9629f8a712994a572924a3923e08f623d08ec23988dc234c8bf22bc8a2223c88221c88301c64718 else 0x5390b044e6cb0b40a931c2c250254c68f3025fd2a73cbd2292620f2d489cdfd37f11af46b91ad37ccd5435147811a682b305ce36b8d957ef5fad7be5eed7b85c997235c79718570d59a566558950c142d50a5421506540a50092f04bbd2ec4b9d2e04b391f647d51f347bd1e947251bd)) else (if page < 10 then 0x86e219e86258af7619d78819dd857cb202775f5f288099d0d73f9d0c7f19d057b2dfc5712dc5f718de517189e5080418f863dde4663798dd7161a56694da4068c9a3068b59616549944650993f63e58df63458cf63318c5630d8c062f194563198b95f70f8b5e3176f37fd4e953a14e7 else (if page < 11 then 0x4c51fc3487d80d601a35b8d6a3598d5e3568d563548d4e3528d4634f8d3803448e13b872d92ae54d9dce684930280054507a61ac1770e1006b1205e82c12044bf9934821a0fc77b1b1c854d254431610771310c243111544f1dc716dc546a82a193554f9fb4884a21188421ff00061e5 else 0x2f413a27c4da1a440d2f37559f0d3de5e915fa621459390196205212756d02c818d0ae63bd119458d70769d9a8b5c9407d51749c10009c4d6739c57820de4562112ab7695dd08015a2119b400e003d21942d4fff3ba546c4c4173459f56075db959d5e1c04e5fcd46f825540b57ee024)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x6e854974118d0133e580505400307681823810573f6fc1a7073318045fca15169322158189a913cd9431797117350cd69f42586415131f0c3ff9da42f3e0857425e1013e12346e0954139b96345a90443708a0ad4e993a169cdaa07571e9974560a47d25f4b23050d0587db4858b185d else (if page < 14 then 0x84b5b180cd59cc663998169d19806619e087831f99667a0846c0dafa6bedb0c605593678a20fe7a69e946db5aa96a9583960e1f15859207966a512264263664988dd149d944870c850168d40798145c604dad8166fb49c97b7d3e81d658b73bc8ac023f99e36365b2481f9b1a5a8d02f else 0x4e442f10fd80415968dd30c8c203080032b4a701974f093c40ed83f0455d15f456915b0fb84036bb18ee63499ac66819a17101a837671f45783a0966a21a82825df4c8741b656da19b166bda236a85d537a1db6967159c66aea007800a1c4817e06172c9cae83ed99a08256c1755dd58)) else (if page < 16 then 0x7d454586a158d76430ef063854be73517f67448e164049115081898b4d55a0e4a2c13a38d9a7b6695f9a7835a8e7381a456001f46405118c639596e482da446e8d4466665b7c0cc5d9b7b559a379ad92c7bc5a1d64bd89a684d923620d6598115162662d8f2647cb074dd59370740475 else (if page < 17 then 0x5069b834098ef3393ce4e655cf86733480e8029e3218d551b54718ec759e36471cd92965b18f348d994808900741ae9a257109b0538663674ecd74059d567773bde094d39e0b72f9b7e643d76585ed057567d0013bad6095b6146e4c4921b42dd2bf78ce04f2748402387928606082c8 else 0x383c2e0447c4011f3511d01b83f51f0c4150af123a6919849492433a3d4c411402c9873cdc204376d0287310514481d4c040556107324cfe17e4d037a25618331d64617ca21344f963e6de407370c5bbf1f1102166440d9450cd0b3324d07332118825c03ff0cb89751db022565bc51b))) else (if page < 21 then (if page < 19 then 0x3bd49cc100032c2bfc19e3cd40653ccd00a0b789c8189d0174c5460f4a5878e731922e3840f1c17dc7ba05dcdc64ced1591f452254d609744d2076f4964f3917f92896ea1ba26ea58e773ad96d58758c83d45c6b0831f0b494d7fe50884a772f4524123dcfa5ef214936e04e1017440f else (if page < 20 then 0x170dc7193d1514a44f08584ddf35cf60f91f90e205aa47bb06e9763585864e06b43aa04492fc6f0990d4a5518d3885e2752116115a9c33071397dd77c41bf08443ec3e3549e3c9041910618d662ed760696a06b63d5a4d0451cc56a7c21901fdea30cc931e44e8e093d74e570405743 else 0x8510043fa9a8618b5201097cac36908cf051f865d418c82b488d0b9774a094773c3346ddd9e9204456123fcbd22b0465f350d88a351181e499d84e458535d6f0d9b665650ce187c5f545589d4619441b6e293f01f51b7851707cc0a743d3260c97c3be0f1172d4b14267518a10311a1)) else (if page < 23 then (if page < 22 then 0x79910d41f41cb74a1ce52514408106f0b153d092354480e0557f05ff5da918933f485033d19656a892410731b5772e5b0a4c212882f383395c385a477a821763ec4f16820dbb71e12486f117c37a91c724451f963bf59bb77c9e565275d3762150d22be545f3c2d0c31860ef62734213 else 0x4689b920859b9434096ae333c9d119607c86090d0044f112370e080d33f10db4901870609982761ed89c11d1994607582b60b9b8161d5825608986e47e989362397c162359d03469bba6bc5bcb618181f608191861859207f31aed69c585f1a244616bc981868907c9669998c44b1add) else (if page < 24 then 0x73048231435db034750cd34201db33e135e6e20cd944c16416eb101661c93ae766155851505f65cc53504c95d845111c3e510c05951494574c7c66f6dcc414140111a1474f4b1dc18d54db0f34337cd0c4471b933438d0f60fd0c626110034009e4e4495300334d9560bfccff3419995 else 0x236c6c10491144049238885f468d00a058fd6207580cd629c819f21443ac0ce00b3341188b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x14aa3968e5a39648b46018e5a3963491859611cd2348f898a2c253330285b9e0704d258e59bcb638489f3c1582d661c2618e5a3968e58cd844ad3a652b111763c183a78a522e336ddaa334ccd0000502557d0ce962b10bd02058a16c34cda12645fb3408d1710e44f864f9de434a8d29 else (if page < 2 then 0x8e5a3968e5a3968e5a3968e5a39629883708e5a3968e5963d0dba3968e5a3968e5a3968e580b58e5a3968e59ce56ea523d8e59ba344754a96f8e3968e5a3968e5a3968e5a3968e5a3968e5911c8e5a3968e5a396159e396656433c8e593405ef2396245d0dc63b91328e584218e59838 else 0x8e5a3968e5a3968e5a3967e3239661f63968e5a3968e5a3968e5a3968e5a3964f323968e5a396657dbcd8e5a3968e5a3968e59d058e593b98e5a396459945a8e5a3968e5a3968e58643825123052aa39648d54938e5a39665f2396513e3960f6639661923968e593756ea23968e5a396)) else (if page < 4 then 0x62923968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a39617f23968e598aa8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e594a6 else (if page < 5 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e584128e5a3968e585fe8e5a3968e5a3968e5a3968e5a3968e5a396743e3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3960f5e3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396))) else (if page < 9 then (if page < 7 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e59912 else (if page < 8 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a39617ea3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396)) else (if page < 10 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else (if page < 11 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a39618023968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e580af8e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else (if page < 14 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396)) else (if page < 16 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else (if page < 17 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396))) else (if page < 21 then (if page < 19 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else (if page < 20 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396)) else (if page < 23 then (if page < 22 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396) else (if page < 24 then 0x8e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396 else 0x23968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a3968e5a396)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x1c406202f008f102080c405fc406202f014e202f0148047880c405e02dc405e02d008c101880bc05b880bc05a0299784b65e12997847e5e11d9784465a129e206d01880b7580ec05e02bec05e02b005f602d015802f580bc05a02bbc05a02b005f602f01680af380dc05e027dc05e027003e701b80a404fb80a404e007bc052027003ee02f014809e4210d81030810404384082021008e1020808403384042019008c101080640238408202100ee101080740230404201d008c1010807403308074032011c2041010807f0808403e0118202100f80470808403e0198202100f80670808403e01d8202100f8076100f8074033840be02100fe102e808403b7404201d00dc201d00d8037b00e806c017840b202100cd9010806402f0807c032017dc032017003e1028808402304062021008cf017807c01f3c05e011007c201d0088036d00e80340170806402200992029008802648044012007,0xac50a970a690a3b0a0e09e009b3098509580942092c0916090008ea08d408a60878084b081e07f007c307960768073b070d06e006b3068606700641061305e505b70589055b052d04ff04d104a404760448041a03ec03be039003620335030702d902ab027e0251022301f501c8019b016d013f011100e300b60089005c002e0000) else (if page < 2 then (0xfa07103681afc81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029f20710348197c81a40ce029f20690338126c212fb084b6c2129b08467f81840be04ffa06102e8157c8164092019f206102c8127c81640aa019e206102881378814409e011e2061028813e8813c092011e205102781270814409e049e205102781373c0be04f007e7817c0a204fce04f023801e7812408e007c5032815408b8a0550268117140ca049022e28154092045a084ee82137a084be8212da084a6800c0040010407c03c01c00c3f80fc06e02ffe03f01d80bff80fc076037fc076037017ff02080fc05ffc08203f01bc101f80dc05ffc08203f01dc101f80ec06f3b09bcec25f3b096cec2533a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c803537097cdc2533603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d6e07701b809f880c405a011e204101880b6080c405a029,0xb980b6a0b3c0b0e0ae00ab20a840a560a2809fa09e409ce09b809a209740946091808ea08bc088e08600832080407d607a8077a074b071c06ee06c0069106620633060405ee05d805c205ac05960532050404d604a8047b044d041f03f103c30395037f03690353033d02d90275021101fb01e50181011d00b9008a005c002e0000) else (0x192091044821ea4122089043cc82441120878103c81c4083020790388186040fa071020c081f40e20618103e81e40830207d03c81c6040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe141bf84eefe137bf84befe12dfe07b03b817efa171be8506fa12fbe84b6fa111fe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580eff81f40f603bbc85c6f2141bc84bef2111fe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ff81e40ee067b88586e2141b884bee212db884a6e211db88447f81bc09e02ffe06f033813f881bc09e02ffe07103780bff81c40de04ffa06d02680b7881b409a02dfa07103680b7881b40d602d,0x939090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a060405ee05d805c205ac05960580056a05540526051004fa04e404ce04b8048a045c042e040003d203a4038e03780362034c031e02f002c20294026602380222020c01f601e001ca01b4019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xe9054829c113620a90538226e41620a9053d4829c14a089b1054829c14b6e0af053821edc1520a7043ef82fc13e097df05f827c1377e09f04d823f7c13e09b04bdf827c1360979f04d825c11fba0bd04e826f7413a09b046de827413608dbf05d827c1377609f04d822eec13a09b045dd827c13a09b9f04e826c117b20b904c822764132095044ec826412e089b904c825c113b209904b82566412e095044db827c12e087b704c825c10f6e09f04c825e7c132097043f88344162091d1058824411b620910468226c412208f044c8823c11a089cf057827c11f9e0af048823f3c13e091047d7827c12208f9f048823c10fba0cd04e8236c415a091046e682b413a08dcd056824411b9a09d0488236b413a091046e6824411a085ad048823410b9a0ad046822f3413a08d045d6827411a08bcd04882341173a091046822f64192099044d882a4122089c90548244113920990488226a4132091044e48244112085a9048822410b32091044821724132089043d48264112087,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x1da0cd06282377419a0c5046f6837419a0c5cf066832c117d20c90628227641920c5044e8832418a089d9068832418b920c70628227a41920c7062ec832418e0c5cf064831c10f820be05e02e01600a00204001820be05e02e01400408003041780b805802800810106082e40830106082f40830106082f4163820bf05e82c6020ff06082fffc17e0b704fdf82dc15e09fff05f82ec13f7e0bb057827ffc17e0bb05bdf82ec16e09fff06082fc13f820bf057827f0417e0b704fe082fc17609ffa05f02f01760b2055026be817c0bc05d82c815403afa05f02f01760b204d00ebe81780bb05902a813403abb055826c0777a0bb04d80efd817c0b805b82c814c096f605c02dc1640a604b00dadc14e09701bdc82dc12e037b905b829c06fe20b10548247c41820b1054f882c415a091f105882b4153620ad0548247041620ad054f882c415e091f106082c415f620af0548247041620af054d882bc15a091ef057829c11fde0af055823fbc17e0b1057df82c415e0abb105782ac14fda0ad0558236b41560a5046d882b415608db105682ac14b760af055822eec15a0ab045d882a414a089,0xd250cf60cc70c980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10a9b0a4409ed09bd098d095d092e08fe08cf08a008710842081307e407b507860757072806d2067c062605d005a10572051c04c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041f20f1060c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fe0f9060c041fe0f9070c041fe0fd070c041fe0fd078c041fe0df05fc041fe0ef05fc041e20e9058c041e20e9068c041e20ed058f883b41d20d18083c41da0e9f107783a41a3e20ef07682c6020ff07883bffc1de0cf057f883bc19e0afff07883bc15ffe0f1077833fc41da0cd056fe83c41da0ad8083841ba0d98083841be0d18083841be0d9e106f83641a301070837c1bbc20df06e8347841be0dd06cff837c19e09fff070837c13fc20df067827ffc1c20df067fe837419a09dfd070837413bc20dd0668277f41c20dd066fc8364192099f90708364133c20d90648267c41c20d1048f88344192091e10688324123c20d106682474419a0c9048f8834419e091e1068833c123a20cf0648247841a20cf066f703781a00cf065031811dbc0d0067832818c08e02777833c11e04fef06f833c09fde0cf063813f7c19e0c7027ef833c18e08fef067832c09fbe0cf065813fbc1a20cf027ef834419e04f,0xc230bf30bc30b930b630b330b030ad30aa30a730a430a1309e309b309830953092408f408c5089608660837080807d907aa077b074c071c06ec06bc068d065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b10282025301fd01a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xf807981e0027e60f0038004fcc1c0060009f98300080013f305d00e8027e60b601b004fcc15c02e009ff03cc12007e0087e03cc12007c0087c03cc1200780087983c012007000879838012006000879833012004c0087982e812003a0087982b812002e0087982b012002c0087982a0120028008798240046010f304e0240038010f3048004c021c506271408901040ff81fff40fbf2079f3039f881c7bc0dfda06de9034f081877c0bfba05dd902ce881473409b92049bf01fde80f6e407362031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41c20c1,0x81007e107b207830754072506f606c7068b064f061305d7059b055f052304e704ab046f0440040403d503bf03a90393037e03690354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b0019b01860171015c01470132011d010800f300de00c900b4009f008a0075006000300000) else (if page < 8 then (0x1fc0f305701f805df80f305701f005df00f305701e005de60f005701c005de60e0057018005de60c0057010005de60ba05700e805dfc0f305601f8059f00f305601e0059e60f005601c0059e60e00560180059e60c00560100059e60ba05600e8059e60b605600d8059e60ae05600b8059fc0f305401f8051f00f305401e0051e60e00540180051e60c00540100051e60b605400d8051e60ac05400b0051fc0f303f008fe01e6078011f983800c0023f30600100047e60ae017008ff01e609e03e007be01e609e03c007bcc1e009e038007bcc1c009e030007bcc19809e026007bcc18009e020007bcc16c09e01b007bcc15c09e017007bcc15009e014007bf81e609c03f0073f01e609c03e0073e01e609c03c0073cc1e009c0380073cc1c009c0300073cc19c09c0270073cc19809c0260073cc18009c0200073cc17409c01d0073cc16c09c01b0073cc15c09c0170073cc15809c0160073cc15009c0140073f81e609803f0063f01e609803e0063e01e609803c0063cc1e00980380063cc1c00980300063cc19c0980270063cc1980980260063cc1800980200063cc17409801d0063cc16c09801b0063cc15c0980170063cc1580980160063cc1500980140063cc13809800e0063f81e607e009fe03cc0f8013,0xea50e690e2d0df10db50d790d3d0d010cc50c890c4d0c110bd50b990b5d0b210ae50aa90a6d0a3109f509b9098a095b092c08fd08ce08920856081a07de07a20766072a06ee06b20676063a05fe05c20586054a050e04d20496045a041e03e203a6036a032e02f202b6027a023e020201c6018a014e011200d6009a005e002f0000) else (0x2e815408be80b403bf408203d8203d00ec101e80b7e80f4077e80ec03be80ec05b0407a03bf2039014f202900cf902080e6080e4053e4072037e406e019e406e0298203901bf2025cc04be80cf9019f6037019da029012d602394047d00c80576013ac03600b9c02e007ed4757e2c703fe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060f307003380c004efe07983300fc04cfc07983300f804cf307003300c004cfe07983000fc040fc07983000f8040f807983000f0040f307803000e0040f307003000c0040f3067030009c040f30660300098040fe07982e80fc03afc07982e80f803af807982e80f003af307802e80e003af307002e80c003af306602e809803afe07982d80fc036fc07982d80f8036f807982d80f0036f307802d80e0036f307002d80c0036f306002d8080036f305d02d8074036,0xb3a0b190af90ad80ab70a960a750a550a350a1409f309d309b20991097009500930090f08fc08e908d608c308a308830870085d083e082c080c07ec07d407bc07800744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 10 then (0x3cc1b7e60d7f306af203501980c80628213f417a09dbd0568277f41820bdc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbf905c8266e4152099c105c8267e41720b7b905b8266e416e0a9c105c82dfd01780b805902901294a095bd04ade8296e412b720a5bd05cd6829410b520a5042d682a414b3a095042cc825410b3a09904ae5826c1175609b045d5823c1179608d045d582341173608d045d3825c10f4e08f043e3822410f4e089043cb822410f8a0a5042e2825410b8a08d042d2823410b2a08d042e2822410b4a089042ca822410b1a089042c5821e2c10b0e085fa07903afb03580afd81bc0d7bc0d2067ca045012f503281176819408ba40ca045,0x82a0815080007eb07a20780075e073c071a06f806d606b406920670064e062c060a05e805c605a4058205390524050f04fa04e504d004bb0499047704550433041103ef03cd03ab0389036703450323030102df02bd029b027902570235021301f101cf01ad018b016901470132011d010800e700c600a500840063004200210000) else (if page < 11 then (0xe200eb880b6e200dbb583f80fddac1f807cd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b50581b4c57faa808604200180097e04001fc0fa06e02f00ec06f7e04001fc0f407602780fb7018209d04d0267e01e60b602080e7cc1900488003fc1e60cf05d827fcc13c09c04d822bcc17c0bb04f8274075f20f307403601710006082b41520a00207983c01d20c805479832018a0ba04d824411bfe0f306782bc13ff00f307803a4191e60c8062827412208dfd07983b01b80bc8003e41e60d8060f982e016e0af04b00dbcc1780bb0578268075cc0d6064031c10d0007f83cc1dc0bef807983801b20c8fe07e03c01c20de06e03401800a0ee05f02c015e0a60477f03c01de0ea073033b3c1820b702780dee008003881b00c204f01800bf8a0cd064fa03041760b70520252e008003881a009e04901800bee008003881a00c204f01800bee007903881b80d006102800c2fc08003f81e80ec05e01f6f02f814009f04d025aa414009904b0250123c20c105f02f01700b00207083781b80d80680307981ac0ce063821b8a04d024f982cfec1e7ee0f3f5079f983afcc1cfe60e5,0xd5c0d460d300d1a0cf50cd00cb80ca00c880c700c580c400c280c100bf80be00bc80bb00b710b0d0ab60a7a0a3e0a1c09d20996094d091108c7088b083507f907bd0774073806fb06b20669062d05f005b4054404fb04b20476041203ef03a6034202de027a022301da0191013b00f200b60093007e00690054003f002a00150000) else (0x5d0079827803de60ba056010407be60f00768330159e60ae05602ac115c0c1e607f037819005fe60bc05d823411603a8003f41e60e00608272000fd07983c018a0bc0567983c01740ae03800b40570007c83cc1e00b805476b08083040f8078e046af079f9833c17c0bc05d82b815804fb802000e206e027813406002df3068833c18a0910427982f81700b705702a006de60e006e83301399c03d016c001fa0f307602f3e01b40d606a02b80f002edc05e028013a09a042d0018008002080f80760380187803a01800b805702b01520a605200c3cc1c006a03301900c17809d04d026412208cc104e826813208c8003cc1c00be04f01f80c155010804f017803c009e20c105f02f01700a00207a03700f807803b01800bc05402600d420090018008002400c004f305e02e0148094f3052826412208a044f9831413809804aff83cc1e20de05f7983141580a8052f982701300950427c03cc13004101cc001fe0f307002f813dfe0f3078833c17c09ff907983c41b00b8ea06d033019608ae406a03301900b405602a0088025c80d4066032008802400a003001212022009002800c004c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403ae046ed07001836d1abc1ac0d402b0153581a1c19c04ee58717073019b581a1c19804ceac72d07501aaaa022810800a00276b07c01e38a0ce02071419c0c0e28138081c5060013b880ba,0x1097106510290fed0fb10f650f1c0ed20e7b0e250ddb0d9c0d770d140cb00c670c110bd50bb30b760b200ad70a7309f609ad0964092808d10885082f07b3075c072006d7069b065f062305e705ab0561051804dc04a0043103c203780346031402e202b0027e024c021a01ce019c016a0138010600c700a2007f005c003900160000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x1000708378192099048fc03cc1c008103f8107880f305e80b7cc1c009c0480104043fc0f304e02600fc041010da707e03cc0f92e01f00dc06002f015003800f5500140060027983c419c0be057827b401980a004e024411c08a0440213f41e60ec06e02efcc1e007003501980c9e60ef06702c4152091f306783341520a00488238119e60bc05b829013a099ed6100079833417607ced61000798324182078fe070037c1b40d60677982f81760ad04d022f5883cff41e60ec07082f3701780a004e8268119e60e106002dc0e206902000a7cc1e00c005b82a010207f0206782f81600af055029bcc1e00bb04f0100063c5079830010a040e283cc1e007002af141e60ae02a80bbcc1e00ae05400c4023e60ce04f0102000ff07e83cc1e00bb05679833817c0bb04f00b3cc1dc0ce05f027bcc19c09e00f7f83cc1dc0e105f4001f20f307082dc133e20e106f03701b00a0f306082c40e002e0087f03e81e409e04d01d80df3417809d04d0264123e60f0048014409e049bf00f306082e012802c01470307981fc0de064027f141fc0f303f0157cc19c0ae048007c01fe60c1048fc83cc1d00d8060fe03cc15809c01efe03cc13804101ee482c01400910470232f01600ad0550290119f80f306e8330139f00f30748320151f20f30708304133fa0f30708334183e60f0077833815dfc0f3077833815dfc0fc079826010204100c7982b015004101880bf5783cc0fe05f02a013fcc15c0ac055823fcc1c007103781900c004ff304f824411e084,0x1169111f10d610a6105d10070fd50f710f3f0ef60e860e4a0e010db80d550d0c0cc00c740c2b0be20bca0b8e0b450ae20a7f0a3609ed09b00973093608ed08be0867081e07e207b30777072d06e4069b064605fd05b4055b050f04d204890467042b03ef03b3036a032102e502a9026d023101f501b90163011a00ce0092003c0000) else (if page < 14 then (0xfc07003741b40d40665f02c015e0aa053023a5806c01800b405400ce806c03401920c60446802c01400910470223401400910470230111a00b0050024411c08cb0050024411c08c0446802c01400910460223841bc0dc06c03401410007083781b00d00504001e20ee0760340161b00b805002641280888003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede050027c1340960476f02f814009f04d023b2015009004482181098c0a604b0238110087e805c02c01520a60527c03c01d20e60720323e01e00e90730390151e00e907303901900a8f007003441980c80487602f01600ad0550233b01780b00568290119980ac04e0234114084cc056024011a08a0427e03c01da0ea07202b3fc1e60f1070833e000ff079833c17db00c104e8264111978c6a140060020007c03c01c00c38a0c9042f40381de010007903a01c40ce03796013407803001680a8049c505b80df0417c0b8058027c13a040d805c028013209604a5b024006c010ca05d82b413a08e045d54017807c01e0048003f41f40f40668314179c507d02f81760aa04af1417603bc8054026011208604277033c17c0b705782a41233a05d01e807c03b015006a000f107703b01a00a9e2010407fc40b881d00780290120053c41c80d4068833c18a0849701b807c03701800bc054029b4c09c00e5a604c0063901a80cc06282a4122089b705782a4122085ee05f02c015e0aa0477f83cc1dc0de05f7702f815e0aa053023b8a0f807981e00abf00f305e820408202d,0x1184113b10f210a8105f10160fcd0f840f3b0ef20ea90e5f0e150dcc0d820d390cf00ca70c5e0c150bcc0b830b3a0af10aa80a5f0a1609cd0984093b08f208b60879083d07ca07a7078f073806e106be0668061f05f005a70568051104c704a4045b040503ae0364034102ea02940230020b01e601900154010b00cf008600490000) else (0x2f808003e81e80e806c01e4700b803c00e806802800c9701b807c030017809801d0c026007002000d0050012c008003081780b80580284b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f207603a01a00711002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c01f00d005801d2e03700f805e02a013003ae007103701b00d00500185c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c25c03e01800bc0540260074b80dc03e01800bc05400ecf06482c0140099048823b141780a004e826810ba00c5050024411c085d806082dc13e0990445b828013a09904b0222e014009d04c8258111b80bc0500274134094dc05002741340940466002fc1740b6057027bf81800bf05d02d815d0007083781b80d00504041f80f80780380181b80bc050027412808cbc05002741340940464041fc0f80780380181fc0f007783a81cc0ae8083f81f80f80780383c01620ae05602a0121e00c005882b8150090e805c02a414c0a40447402c01520a605202232815409a0470230117d80b005682a814808cfc06002f41740ac04e7803001620ae05602a3c01800b105702b0121b00d00648318188088e8068032418c0c40447603701a00cd0650232000f907b03d01b00b8f907b03d01d00d805c4001fe0fa07b03b81bdfa0fa07a03b01b80bc8003f41f40f406e02f3e01c00d906b0350131f00d906b0350190098f807003641ac0d40645c028013209604a02225006801800a404c008bc02000f20760340163801ba0da06a0330139f80dd06d035019809c,0x138a133312dc1285122e11d71180112910d2107b10240fcd0f760f1f0ec80e710e1a0dc30d6c0d150cbe0c670c100bba0b710b280adf0a960a4d0a0409bb0972092908df0895084c080307b90770072606dd0694064b060205b90570052704de0495044c040303ba0370032702dd0294024a020101b8016f012600dc009200490000))) else (if page < 16 then (0x10007883b01a00cf05802be000c105f02c0140040e105e02741340940465d827c13a091042f1419a08596013407802f01680a80538a0b8050026412c085e20304083c408083cc1c20b804e8267cc1e20c005f02040fa0798003841bc0d006483041332e02780f806002f015009ae0080038813c09a02f016d0018008002080ec06e0309400dc06002d01480980117803f81e40e204901b8066f808003e81d00e206b01df982f81780b705482641157804001e40ec07402480e25e046013005801c008003dfc0ec06e034019c08c026f306783141600a00488233601820a004c8258111e20ee07603a01c20b0f907083781b80d005070833417809d04c82336017a0b7050027c133a00b0050026c12208bed60f306682b413a07c8003fc1e60f005f02bb8807f03e81c405e02df307802b8158041018ec03141700a004c8217cc17c0b7054827c10fe60be05b827c132036bb0500274128091045f0833417809d04d0246000c105d827c132040c104f826412c09404470832417009904b02465803b01780b405200ce203cc19c0ad04f7c83cc1e20c1054e082741320960447302d815c0a8053f302b81500a70437502e815c0ac055f502e815c0ab0457302d815c0a70437202b01500a50426d02e813809b0456b02d81300970436a027013009504271019e04f8003fc1fa0f406e02ee000f107703a01a00c005702a0120030f305c027c13a0990488234111e60c505e02e814009e04e8217cc1b80bc05002741340910434e817407f02d80f807603200edf010007d03d015408a03ccf064829812c08e044021e3005801c006402c01400448008002100f0070030010,0x12e1128a124011f711bb1198114110f810d5107e10280fd10f7a0f230ecc0e750e1e0dc70d710d1a0cc30c6c0c160bcd0b840b3b0af20aa90a600a1409ca0980093708ee08a5085c081307ca0780073706ee06a40667062b05ef05b30577053b04ff04c30487044b040f03d303b0036602e80285022201bf015b010400ae00570000) else (if page < 17 then (0x1ac01980c005601f40da040e2033c13e09a04c8246f807f03e818409a03b016cb80e206e01f00dc05e02a014e3405702a006e027c6c5d105702a006e027d805b8280132091043e3405702b007602be203cc14809d04cf982f813003a00f0070031f20f307403841719a0bc05802b41540a4b802000fe071036013c060011d6065d0e28130091ab838a04c0247a03141780b8059026410bc20cf05d82bc13e09de7c6ede203841bc09f04e825abf03cc17c0bb056828013e09d0437101e60e105c027c13a087bb056828013e09d042df810007f03701ac0bc03b01bf101c209f04e823810f5500920110050026aa013c02200f0024d816c03e01c00dc04c013bb050027412808c045e682ec14009f04e8252f816e09f04e826813208e97013c07c03b01800bc05a026ed4703e0617e07f039010007f03e81980c805e02780fb8183900e406a0330193b501c80d406603201680ac054e040f302d01580a9c20de06e033c1920a004cff83841b80d80680282f808003f81f40d805c01dfe83841bc0d806802836016e09f04e82678419e0be04f8258123ab838a085d5c1c5032eec06d03581a98d816c0ae01b00bb5703300997e015802cbf00a80146ae067013b6d83680b5970180040cb80ba01d63405b00db1a02b805d9781800ba02000ebf01e00ea07202f01600ad0550293f81fa0fa07c03d01c00dc06002f38a13a03d00f807803b01b806a5c07f03580f806002f015003ad810007f03d01d80dc03e01c00dc064026bc02000f207602a81140713605b01d807c03801b80c800f3a05d01fc0d603e01e00ec06400b,0x124d11f411aa115310ef10b01064101b0fdc0f9f0f490f0d0ec40e600e210def0d990d500d380cee0c7b0c240bdb0b770b2d0aee0aaf0a580a0f09c60970090c08f4085a080e07a80769071306ca0673062a05ee05a50580055b052904ea04c504a0047b04560431040c03e703c2039d035e02ee027e021a01b6012c00d500710000) else (0x30015008003c81d80d004101f00f00600290135d02b80f406e01f00ec06002f01680a801c00cc004001fc0ec06e02f010407c03c01c00c30010006e02080f807803801800bc05400eb604001fc0ec06e02f00f8070037019005b0010007103701b00a004101f00f0070030aa812e037019c07c03b01800bc01c0048003881b80d805001f00c005e02600779037019c07c03701900c005e02a00b4001fc0e206702f014007c030017803a7412c03d00f80760300168090017fc0fa07a03c817009e03e01e00dfcc1a00be05e02ec1600a0048822fcc1a00c905802b41400910470212fc07f03c81c40dc05e01f00de8207d03081340820300168032fe08003e81e80d803001680aa5c07103580f8076030017803a000f2071037019407602f016fd03c81c40dc05002480c00337004001c40dc05002481040532803c812406002901200225807d03580ec06002d0125f010007d03a01ac07602de203cc1b80b80500274133f80ba048010407a010c680f605f02e016409601b7141f20f3020f80300100071037014009a04101f00e006002df307803300c2051027fe83cc19a0c50500274133e60e004c0240082021fe07d03081340760300168090023e60e004f0240082021e283cc17c0b805b82b8151c081e606102f815009fe60e0056027808202c010ff83cc19e0be047813fcc1c009e0208084023c5838a0f3e2e17007f03cc100071034013c092030e2e0fe07981c40de04fe106682f013a094048f982b809e0110078013880f9048f101e60bc05782b413e091e201fc0ce03801800bc054016f307802a0082031016ec02e013a09904882225003801800a404c00d002dc0100071037019c0c204901879838013c09c0208087cc1c00ae04f010405c021f30700278130041010f9838015c09c02080b8043e60f005702a0082031f3070027808202100ccb80e206e01f00dc05e0290076e03600f806002f01680a804c00cfe067027812406e0290120067e81c40ca03c01c00c80600290130052aa00a403200a004f101ec0be05c02a413e087f30700180080010,0x17b6171f168815fe157414ea146013e0136312e7126a11f9118a111a10aa10460fe20f7e0f1a0eb70e550df10d9a0d430cec0c950c4c0bf30bc30b2c0ae30a8d0a4409d5098c093508e90893084a080107dc075c071006c7067e065b060405a00557050e04b70453040a03b4036b031502cc0283021f01b0014e00d20093003c0000)))) else (if page < 21 then (if page < 19 then (0x3f81a009e03b01c00dc06002f01680a6dc10007f03580f007603701800bc0355c0a803f81e40e203e01b80bc05200efe06b027813407803b0168090019fc0fa07a038813407802d0148077e81c40d003801800b405200c0047102f00a803c81c40b004101f00a6aa04b80dc03e01780b405200e0026001e40e206e028010407c03c014f8033c0fe07d038813c07602f016ee01f00ec06002f016809001c00c8003e81e80e806c01f00ec05401a8003e81e80e8071037014005a011be04b010007d03580ec06002dbe02000fe07d032811407803b9701fc09e03e01b80bc052011e203f00fe07d03c81b00b0038a082ec0fa07102080ec05a015e204041e60e105c028013a099fe07d03c817809204101d80dfe010007903b01940600290135d81fc0f207101d80dc05e0299401c409203801480900233605b0104076037013005a5003701800a4048019003ca00d003701800bc052024bf01fc0fa06e02f01040777003e81c40dc06802800c38a13603b010407603700b5e00fe07d03c8160070037be02000fe07d03a01b00772803381240600290120066f808003e81d00c205b01dd040fa06501c00c805a014bc03e00fa079030815c06f7003c81c40d804f02080a6000e206e02480a404c011bc01f40f207102c0124071c405f02b413e09d048fe833414009d04d0247880be057827c13a091f405e02c8152099042f101e60e1067827c133c405802bc14009f043f983800fe05f02a013eec14009f04e823010b2c03e819406002d01564831418209d04c825a5003701780b4052008fd07983701980bb0565e00fe07d03c812406fcfc1fc0fc03f01f3a083c01800700205d204e0240038010c905b827c13a099cbc0c0048010002174813009000c0043c41920ad05482679f83f01e007c0387e83cc1e20e1066f03011dc41a00ac050024411c06801e00e006002d01500a40212e05701c80dc06401f00dc06002f016804801c004bb04001f40e807103701b00d003e01d80c005e00e,0x16c2164615c9154c14dd146e13ff138e131b12ab123b11cc115c10ec108810240fc00f5c0ef80e940e320dcf0d6c0d150cbe0c670c100bb90b620b0b0ab40a5d0a0609af0958090108aa085407fd07b3076a072006d7068d064305fa05b10567051e04d4048b0441040203c303840348030902ca028e024f021301fb014900a40000) else (if page < 20 then (0x6002b8100072037019008203e01b80c005e02d00900380092803c819c07003001780a4049ab838a05102780475707142e00ac04001f40e206e02780c2f008003e81e40e206702b80e357071428208003e81e407803801800b4053ab838a061028813f8810006082839f83f01e008103f818758197438a0cc06463405b02b815008003f81e40bc04f00b4d816c07601f00ec0700370136ae0e281566c0b603b00f806e02600b44009e04d01800b402200e0046b032e87140cbac0cba1c5038814409fac0cba1c5028813c0231002800c003a011007002381839010007f03901c40dc06402f014009e03e017804401dac0cba1c5002fd02f81760aa04d00eb841bc0dc06c033c13e091d6065d0e28216f008003e81e40d005801c63405702b00820319b02d80fe07901f00ec0700370136483141700b005482981497c04001f40f206c02e010758197438a061028813f58197438a055dc03e01e00dc05e02d01500a4019e80bc05b82c815a0a904a76b08003e81d80bb03c81d7880ff0708304141f00ec06e03001780b405200e0046002000d004101f00ec06e02f014802357071416c0ae05401b809803e01800bc05202400765c05d02b815802be2027c12208f0420107880c004001e40ca04101800a7880c005701fc0f204f02080c005e00eaa81c409702140dc03e01800bc01d6e0a004f8264122085b7050027c132088042eb00e282140cbc407982b413e08bbf01c407982f7cc1780b7054827410bc407d02f015e09a045eae0e280178810107083741700a004e8266ec1600ad05502901190007103701a00b00500248118060008aa804f017803c009d00e606082e016c0ae05682a65807d02680f006002d0148032000fe07d03a01b80bc04d01f00eee008003881b80ca0450184a00ca04501c00c00520269d02e80fe07d01f00f007603201563405b02b8150027940114070030014809800bc0c1d40e607201a80cc064,0x160b154d14e914aa142a13c6133912fa12ca127e123f11bf115b113610df107b10490ffd0fb10f5a0e990e670e1e0dc80d960d3f0d000c8f0c390be20b960b640af50a9f0a460a09099b091e0877083807ee078a070c06990650060705d505980566051d04d304ae044a04010384034502e2027e020e01b7016000ef00b000590000) else (0x58410007902c01240700300148023581974ba21c505b02a00dc03e01d80c005e02de005f82c41580600165f82ec14009f04e8250119dac1fc0fc06001b80bc04101f00dc060011f605f02dc14c09601b55408880f807803701780b40540110057101e60bd00e7101f40be05e023c1177483880f305f027c11e06102080870017e07e03081540830107c83c4180011cb80bf04f80e805dfc0f304a81f8038018bc02000fe07902c0154070037c005d82dc10007f037017808203e01d80dc06002fe202fc13fc407f82fffc1e60ee06782f813f0007103701b00a003c01680a4019b80ad0500274128091d604f026012e089ba40b704e025c03c01c00c5d00480042e8026003174013c01eba009c00e7f03f01f20c0008dd02d3808b7819e0bb050027c1360990425d22d4808aec13e09b0430213841760b7057829c13e08e04200df7817c0bb05b828013e08e0426b032e85c01980c804001e40e206e0187f03e01be0d605d82e016e0b2057827c13608e04200ef841b80d8067827c123f00f007203201700b00548290111b00b8050027c132094043dfa0560240082031017d702000fa07102780f807603001780b40237401380980108046e008003881b80ca05001871410007f03e81e40dc03b01b806b601900c1054028013209404802132e04b81740ae05601b807c0300077e833417809d04c82471a02d815c07f01fe5c05d02d810007f03c81b80bc03e00b7e833414009d04a0247fc1fa0c105b82800816c07f03c81c40dc05e01f00e006e03200b5d00f807803b01900c005e02600d00440179701740b605702b007c03c01d80c005201a0074001f40e807103081780b804f0168067c010007d03881b809202d01480665004901b80c005e02d014f8034019e0c0056028012208804001c40dc06c02800f005a029cd062830413a09a04cdf010007d03a01b009a01db002000c205e02e01400338d015c0a802080c71a02d815c0ac054012408a03e01d80e006002f0075e026c0b604001f40f206701f00e006e032,0x172b16ba162015d7158114f414ab142b13fb13b1133e12f512b81279123011cc1128110510e2109910290fe00fa40f4b0f260f010edc0eb70e7b0e560df30dce0d920d220cbf0c3f0b8e0b450ad50a7f0a3309a9096a091308a2083207bf0776073706b7066e0625059b0511047703fa038a03330268021f01c801710132008b0000))) else (if page < 23 then (if page < 22 then (0x7141ec0be05c02dc1640a6e284e80fa06b01e00ec06e02fbc04d816c08003c81d80d003e01c00dc02dfa0e104e82681337804001e40ca05802280e2f008003c819c0b0027c105f02e015e0ad05001032e04441740ae056019009e03b01b80740240110026ae0e282b013808003e81c40dc05002780c002200e00458010006102f01600a001db802000e206e0360140053ac0cba1c504001fc0fa079037013c076037a003000c204101f00f0070030bf45d105602a004bc407f83cc18204e9701b807c02f0150098023c0c1f80f303e81c40da066c6c5d105702a0082031ba409e04c0240082021ba409e04e026008202100c5d204e02600c2041010e4831418209f04e826410ffa0cd05e02b41540a40465f810007f03d01e409e03e01bca006e02f0148090022008e105c029c14a0a004c8258121c407982f014009f04e82677816e0a004f826811d978c6a0fa05f02a814a03abc02000f207603281140710007f83cc17c09e00f4001f40e807103580ec06002d00670033015807d03881b40c1c404001e40d006101800a4048019008f101820b005071028208003c81240600290046282e01600a905302172f02c415209002000b8021c406f034019e0cc063027413608e0454001c40dc06802800e006002901300938a0f605c02dc1640a604b4001fc0f207403701a00bc03e01bc001c20d8067827c123c0c1e0070e203c415c0ad054ff03cc1c00be050027c134096a003000fe07902080ec06e030fd07883b81d00d00584a00f206501b80bc05a029c105c02b41520a60447101e20c10506483141700b005682a414ddac1fc0fc04081072c17409c04df2035018a0c104e82681320960424d816c07f03380f807003701900bee902601200610108077f41c20c105f02e0140040b801f40f207102780c005a029b802000f2071027812406002f8003c81d00e206e02c0140070029008e0020009204101f00e006e03001780b40533a03f81ac07c03c01d80bc0354104001e40b004901c00c0052008,0x16f3169c163815ad1571151a14d0147a13d3131f12c8127111e411801141110410ad105410080fbc0f630f170ec10e6b0e070db00d4d0cf60cad0c540bfd0bb30b430aed0a6f0a3f09db0992093908bb083e07e70777072d070806cb0668060405bb0564051b04eb04950456042703b7034602fa02a4024001dc015f00d500710000) else (0xbf00e406a033c18a0c005b028012208404001fc0dc06702f010407c03c01b80cbf81f20f406783241520a004c824700100071037014009204101f00c0052008d6065d0e2833c1600a004c8247e413809002080876d07141ac0d4032815b8a17f07002d815c09c04001fc0fa07403000f807803b01c00dc043c504001fc0fa06e02f00f807803b01b806bf81f20e106b030016c099008f1418008003b0104076037018005b3c19a0a0048822c110084ba409e04e0240082021b802000e206e033813c092030a003f01c00c005d02000c004101f00e0061b00c90548280132094e285041f80e004001e40ce06002080f807603700f007003174813809804801040437e04001fc0f205e02780dc05f7e03f81e40e205e02780f806fa00cf066832c18a0a004c8244109bc0d6068033016c0a004f82701300910470220109b00d0066828013e0990488238110084f1077034017c0af0500244109dc0cf05f02c015e0a60425b024010007f03b01b80bc03e01c00c802c010d005802b414009f0488223880fa05e028013e09604302133c1920ad05002741220880425e027c13a0990488230112084bc05d82dc13a09a04c8247901a80cf06282c01520a004882133c19a0a00488230110084e2037c1ac0d4060828013e09a04b025410e084bb05b82741320910426a02f816e0af050027c11c08701b6f033c17c0bb05b828013e084de06783041760a004f8264109abc1e00da06b03500e1bc0cf05f02ec14009f04c82132412208a044dd004e02600c2021d005682a414009f048e802b41520a0048823b880f106782bc140091af04f823c109c405802bc14c09f0430213b81cc0be05b02bc15409f0430213b01760b0056823010d9e09f0478213a01760b805682a41480910434001fe0e406a033c17c0b7d006682c0140099048823b4019a0a9050024411c08ccf048823c1095f8aaa012b005550480048021a00cd05802a4140091047450218109940bf05d82b413e08e046022f0016c08003f81d80dc05e02080f806e03000b6c02801320960447803401800ae054028012208e0446002000f207103701a00c2050024810407c030ef05702b015608d,0x18b417b2174216b81652161615ca14f1146614031392133c12f0128c120111b810f910ad10490fe50f750ed10e540df10d9b0d040cae0c4a0be70b840b2e0abe0a6809d00987091708b40851080507a20773073406eb06a20658062905d20562051904ea0487043003da03840355033002f1029b02790216017f014300d3003c0000)) else (if page < 24 then (0xf3070831418209f04e8267f81e60c5060827c13207e0300070031e60be04f827412003a0087e83841b00cf064828013ffc0f304f0086e883cc15c09d04c8240082031017dd004f0260082021f807983001740b605702a0130080038810407c0180047983c013c0980380104043f80f307803841760ad050027412208501df101e60ad04e8264123e60ac04f027408203d010eae0e283f81e60e005602000fe07d03881b80c005e02780f8061c507f03cc1e006f027f9833c18a0b00500274123c507f03f01e60f006002000fc06e02080f8076030016f9833c18a0b00500274122084d5e17e07f03cc10007f03e81900a804f01f7e83cc1e20e104ede01f80f807983c016c07f0380126000c105e02e015e0a002079830013c09801080475783cc1c0060ed617c07e03e00fe05c01df030bf03f01f00f303f81900bc04f01f00ee000fd079838417809d8003f41e60c10568274132040f305e02b415209904a4001e60f1062830414009d04c8102aa01fc0fa07903901b80c805e02a00f805e02d014808802400e0024001e20c105c02b4140040fd07083041700b00500102000fe07d03c81b80bc04d01f00ef2e87141e607f03c81c409e03e01d80c0025f20f30708280132094048e5d0e283cc0fe079038813c07c030017803b2e87141e60b605702400fe079038813c07c03000870307982000fe07d03c81d80e206c01f00ec070030e203cc1c20c105701fc0fa0790388100021c0cc681c405882b412207f03c80a78187101e60f007083401800ac054028012208e03f810007803000a7101e60e106802f01620a004f0270132091042f101e60d006783001600a004c824408003e01e6340e203cc1a00cf058028013209104200f8078029f306002781380900200086e80278138041010e002000fe07d037017808203b01c00c32e87141e60cf06602b4140099048fe83cc1c00cf05d82b413c041010f141e60e006783301780ad04f0104043e60cf0660314140099048823010997438a17007982000f207102780c005f97438a0f3078030017a0ae056027412208801800bc033c508083cc19e0c105f02e01620ae054829413e09d038813c07603701700b78a10107f03cc1820ae052827c13a07102780ec06e03001700b79018a0c105882bc14bc0c1e60c5060828013a09904001fc0e206e03201780a004f02480f8076030f306082f817609a01d79838019a09f04c82400c004101d0086e014009f04e8264122087cb80ba05b02b81580a801f00e002c00cba0098048010404374013809802080874018a0b0050027c122088,0x1d581d021c851c2f1bd91baa1b371af81a4719f11967191d18c717f917af175916a7164415b7157b150a14b3146a143813df1352130812a4125b11ea110f10b810620ff20f650f0f0e820ddb0d340ca90c360b5b0ac30a2b0984092e08ef087207ff078f071106a10621056d047a03ae03650270022701aa015400d4009500560000) else (0x1c0cc6c5fa2e883d01e60ea06082e816c0b205702500fe06e032013c07c03c01d80e006e032017807401c00bf306f02f81740b6050027c1380980477141e60e1060828013e09003f810007603600e8064021c507983841820a004f827413009003f8100076010e283cc1c00c104f826012007f02000ec0420190085b01fc0f206e030817807603801b809bf81e60c104c0240042011de06b02d814009f04e826011c08bafc0de05b028013e08e03f81d80dc06b02f00f807603700c8013ab1c5c1e607f037813f8103cc0fe05f02a013fcc1c20cf05f02ec16e0ab050027c13bfc0f3060826012003a010e5c079830413e03a00e7d03c81c407002d0148030011fc0f3060826012002100c5f9079830417e09f04001fc0e206402f014009e0110077f03e81c40dc05e02800ec06e0300168032aa04d819e0c905b023811008403f81e40760370027f03cc18209002080878a0fc07983801920c104f8274132084,0xb0109a40927087507d0072b06ae065805e8051a04ce0482040503af0363030102ab01f7016e00c7007e0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1557 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9068 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000040000000000000040000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018040000000002044440000010000080004010000080005984800020004800
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9069 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9069 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9069 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9069 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9069 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9069 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9069 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9069 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9069 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9069 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9069 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9069 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9069 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9069 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9069 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9069 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9069 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9069 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9069 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9069 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9069 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9069 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9069 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9069 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 21, refAt (1536+i.val)<9069 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1557) : refAt i<9069 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9069, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1557) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9069, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1557
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed8278803b609ae00ed8190803b6040200ed8199803b6049200ed81ff803b60b7a00ed85f2803b6087a00ed803f803b608c600ed83d4803b601da017380e1805ce03d2017381a9805ce02e606bf858681afe0b9a06bf848c81afe033205f08231c0ffc08c703830231c0f5408c705790231c210408c705e90231c15cc08c7056f0231c15ac08c705670231c158c08c70a470231c157c08c70b130231c266c08c7082b0231c091c08c706190231416f606ae05bd82de82f1a0c330815030cc014c0c330985030cc06040ab905bd81ab816f609c205bd827d816f60a0205bd817d816f605fe05bd8600816f60a6205bd827c816f60d5e05bd80f48282a08c703090231c15e408c708410231c17a408c705730231c15bc08c7056b0231c091c08c708150231c266c08c703830231c0f5408c705670231c158c08c70a470231c157c08c70b130231c213408c709fb0231c20ac08c70be50231c10f408c7007f0231c1dec08c700670231c01b408c707690231c2b3c08c7030d0231c0f8408c705cd0231c060408c701d7058640806064202018278808060b0a02018313808060af202018420808061172020182f4808060ae6020182b7808060ad60201812380806102a020181c18080607aa020182b3808060ac602018523808060abe02018589808061336020184158080606ae02018270808060a02020182e3808060d62020181328080617ca02018196808061722020181a98080607fe020180558080601da020181848080604020463843b8118e07c2046383bd8118e08c20463803681dba01db06bf0076c1ea401db033b0076c070c01db0b0d0076c157401db01d70076c014c01db05570076c1dec01db033d0076c03b40eed024781238118e0d6607ba804fc022c013f04e1004fc300c013f0bf7004fc0c7c013f050d004fc142c013f0509004fc141c013f057b004fc15f4013f057f004fc1604013f0a5f004fc2a6c013f09f1004fc0714013f04e7004fc0d4c013f0237004fc2b2c013f0323004fc036c013f0b4b004fc12bc013f0883004fc07d4013f04ab004fc28f4013f07d3004fc0b1c013f009f0231c118c0b7b03b902dec00ec086d0463827f8118e09f60463827e8118e104e04638231816f6007605bd82cc816f6086205bd81ee816f607ee05bd8420816f612aa05bd8085816f60b1605bd849b816f6055a05528231c0ecc08c703a10231c0e9408c709550231c042c08c703b50231c24dc08c702ad02a94027e14be009f82838027e01b6009f82c08027e0afa009f82868027e09c2009f82848027e038a009f811b8027e0a16009f82738027e1696009f82578027e147a009f84f88027e0956009f83e98027e058e009f83708027e0632009f824a8027e06e2009f804f8220201b70581006dc15f401b704c1006dc269c01b7049b02914027e0af6009f82c08027e09ce009f852f8027e0afa009f83ee8027e06be009f82308027e14a2009f82b18027e0ace009f82b58027e0ade009f82b98027e0bd2009f84208027e0afe009f85658027e0cb2009f82ba8027e0ae2009f82b68027e0ad2009f82b28027e122a009f82398027e1536009f81b58027e0a1a009f82708027e0a12009f80e28027e046e009f81918027e1576009f81968027e13e2009f81a98027e08aa009f82828027e0a06009f82808027e161a009f82578027e03ea009f82558027e147a009f81b18027e0fa6009f83d98027e067e009f84aa8027e0216009f84be8027e0626009f82c58027e0bd6009f82ad8027e110e009f81568027e02b2009f84c08027e113605528045c300c01170bf70045c0c7c011706590045c15d4011705710045c15b4011705690045c15940117050d0045c142c011705070045c302c01170c110045c307401170a510045c0dc4011705630045c159c0117056b0045c15bc011705730045c17a4011708410045c022c013f057b004fc15f4013f0581004fc297c013f0a9b004fc27c4013f0463004fc02b4013f04e7004fc0dac013f0353004fc027c01b70bd3006dc2a3c01b7035b006dc076401b70aa5006dc090c01b701c9006dc0c0401b70b0d006dc268c01b70a6f006dc267401b704b5006dc168401b70a3d006dc0d8c01b70655006dc0cfc01b7010b006dc1f0c01b7033d006dc0dbc01b705eb006dc0ad401b708e3006dc0d9c01b70157006dc036c140d0301826180c06124a030182508148a013f0abb004fc0cb4013f09f1004fc0d4c013f0a9b004fc0dac013f057d004fc1364013f057b004fc02b4013f0a51004fc158c013f0567004fc15ac013f056f004fc15cc013f05e9004fc1964013f0575004fc15c4013f056d004fc15a4013f02fd004fc0c04013f036f004fc0db4013f0bb3004fc0494013f0af3004fc2ed4013f010302d04022e14a2008b82b18022e0ace008b82b58022e063e008b832c8022e0aea008b82b88022e0ada008b82b48022e0aca008b82c48022e0d46008b84e88022e163e008b86108022e0572008b86118022e122a008b86128022e0d66008b86138022e04920013832c8004e0aea001382b88004e0ada001382b48004e0aca001386118004e122a001386128004e0d66001380568004e08c60013822a8004e08e6001381ab8004e0b7a001382c48004e0572001382c28004e14a2001382b18004e0ace001382b58004e0ade001382b98004e0bd2001384f08004e0c52001384e88004e163e001384eb8004e0d46001381ac8004e06ba001385218004e0ac2001385888004e09fa001381b18004e1326001386148004e0b1a001383388004e092a001380298004e0026008b83cc8022e0116009f836f8027e0122009f804f81866063206198259818660976061983b0818660ef6061984058186600ae0619819681866026a061981b08186606de06198277818660c320bc1826682f02185300ad0614c1154185304730614c158c185305670614c15ac1853056f0614c15cc185305e90614c18a4185306590614c15d4185305710614c15b4185305690614c1434185305070614c14141851) (ReplayFast.packedGroup 3 0x20184fd808061052020184108080610e2020185128080615e20201803780806013a020183b4808060df60201804b80806020a0201800d80806109e086280b9c184c02e704e100b9c140c02e7050100b9c2a7402e7099100b9c1e7c02e704b100b9c1b5402e702a903e9403b60af200ed8420803b60bd200ed82b9803b60ade00ed82b5803b617ee00ed8123803b6102a00ed82c2803b6133600ed81c1803b607aa00ed82b3803b60ac600ed8523803b60abe00ed8589803b6109a00ed84fd803b6105600ed8313803b606ae00ed8270803b6062e00ed818f803b609fe00ed827d803b609fa00ed8413803b610ba00ed8286803b60a0e00ed81a0803b6007600ed845c803b6181e00ed8525803b614ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4fb00b9c13f402e7082700b9c217402e7032b00b9c02ac02e7007f00b9c080402e704ef00b9c05cc08c708770231c0f8408c7077b0231c03e408c7011b0231c1d6c08c7075f0231c252408c703530231c0d1408c705db048c4080600fe02018055808060656020182398080608aa020184cd80806109a020182b9808060ade020182b5808060ace) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5e900b9c15cc02e7056f00b9c15ac02e7081500b9c266c02e7038300b9c0f5402e7056700b9c158c02e70a4700b9c157c02e70b1300b9c213402e709fb00b9c13fc02e7) (ReplayFast.packedGroup 0 0xb9c10f402e70be500b9c106402e7061300b9c110402e7057900b9c210402e7))))))
def a0 : List (Nat × Nat) := [(9,0x38a0f3070830415c0a004f826012007f02000ec032010), (69,0x1fc0f30608260120021), (79,0x3880fe0798304120021), (109,0x7101e80c1050027c132085), (118,0x38a0fe079830413207e0308100042011), (185,0x1c507f03cc1e00e106082e816c0a004c82200fc04f017807402200c), (291,0x38a0f306082dc13e099), (384,0x7a03041760b7050027c13a085), (780,0xc6855405b02b813208904200bc04e004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bd00ffc13c40751011785fb8045e0492011782708045e063e011785798045e09ce011785c68045e0a9a011783da8045e04ce011785208045e08c6011781a98045e065a0117810d8045e0306011782328045e024a011782a98045e03fe011782188045e07ba011781f58045e01ee011784578045e08a60117808b8254a03ff003b00ffc037c03ff03b300ffc03dc03ff08af00ffc04cc0e0901d3824e8074e17ee01d381248074e09c201d3818f8074e0a0601d382808074e03fe01d382738074e171a01d382a68074e04ce01d382de8074e148201d382ed8074e043601d380e9809760306025d83688188203ff049d00ffc2fdc03ff024900ffc138403ff031f00ffc0d3403ff01ff02de4080618060201804580806013e020180898080606ae0201824e8080617ee0201812480806048e020182c4808060b0a0201827080806063e0201835180806069a020182de8080609e602018100807fe09e201ff824e807fe17ee01ff80db807fe049201ff818f807fe0a2601ff80e1807fe03a201ff8586807fe0bb601ff829d807fe0c4201ff812e807fe04ee01ff82a3807fe03fe062783278189e16a20627825d8189e051e06dc82edc10cc0bb7003b01da416f60a0205bd8133816f6172205c08289c06dc0a2704ff0289c140c0a2706e30289c2a940a27028f0289c1e6c0a2704bb0289c12541645034d80db80d3609fe034d828180d36097e034d80e580d360dc6034d855280d36051e034d83cd80d360976034d824a82c8a0403034d0100c300c0403008b0100c027c040301130100c0d5c0403049d0100c2fdc040305890100c06dc040302490100c161404030be50100c03b4040302470100c13840403031f0100c13fc040304fb0100c13f4040308270100c2174040307330100c2f5c040307fd0100c134c040304f10100c086c0403016f0100c1494040302750100c1abc040304630100c0c54040302010289c27bc0a270167021840806024a020182328080608aa020180568080604020513847b8144e06320513819f81b7208c704050231c00ec074d020181ab8080606aa0201851480806027202018061810aa02df04fd00b7c13ec02df070b05134044e06ae0113824e8044e0612011385fb8044e0b12011380db8044e0492011382708044e063e011385798044e0b0a011385f28044e01da011381238044e09fe011382818044e09f6011385ff8044e0c260113815c8044e151a0113830f8044e166e011383718044e0dba0113818a8044e0386011380e88044e0632011383cd8044e0976011385918044e0506011383758044e0a26011381a98044e067a011383808044e0a4a011382a98044e01aa011380a08044e0226016f8004805be074e016f81da805be145203b680a0c10540283041700a0c10040283041300a0c0f9c0283091b00a0c03dc0283008500a0c04cc1291011381ab8044e06aa0113805f8044e17ca0113808980506025a0141809c8050608720141804280fba02730455009cc02b402730465009cc049402730a29009cc23dc02730577009cc21041829012d8203804b6010a03e48089c035402270be50089c13fc022704fd0089c13ec022701130096c1da4025b00cd0096c04b40273056f009cc15cc027305e9009cc2cd402730841009cc162c02730577009cc2f44027300f7009cc05241291012d82b5804b6102a012d8056804b616e2012d850f810fa02270be50089c22c4022701130096c04b402730141009cc2f6402730bd1009cc22bc02730841009cc03dc027305e9009cc27e4087d00ed85fb803b6048e00ed82c4803b60b0a00ed81ab803b609c200ed818b803b6063e00ed827f803b609f600ed827e803b6104e00ed842e803b60af200ed81c1803b607aa00ed8420803b60bd200ed82b9803b6105600ed84cd803b6105200ed84fd803b60ade00ed82b5803b60ace00ed82b1803b6148e00ed82af803b6162600ed8426803b6102a00ed8076804e617fa0139821b804e6063601398004804e60c260139815c804e608820139859b804e608320139809c805be0612016f8100805be17ca016f821e805be08c6016f81ff805be0492016f8579805be151a016f8410805be1232016f8042805be02de0aee8231c0c2408c708150231c0cac08c700ab0231c01fc08c706190231c276c08c7006703bd408060832020181c18080607aa020182bc808061082020182f4808060ae6020182b7808060ad6020182b3808060ac602018523808060abe0201858980806109a020182708080609f602018280808060d2a02018181808061786020183f5808060e7e020184108080609f20201813d8080602e6020181ff8080615e20201803a81da202730579009cc2104027305e9009cc20ac02730589009cc0ae402730b37009cc106402730473009cc15cc0273056f009cc15ac02730247009cc205402730455009cc184c02730441009cc119402730585009cc266c02730383009cc0f5402730567009cc158c02730a47009cc157c02730b13009cc213402730b1f009cc27ec02730829009cc0d5c02730355009cc1384027304fb009cc1404027301390100c1a54040303030100c2f0c040307eb0100c1cfc040308210100c154c040304f90100c09ec040301730100c0ffc04030af10100c02ac040300750100c1da404030a030100c213c040300010100c1a6c0403001b0100c285c0403055d0100c0a34040303230100c070c0db10173810f81ffa02730579009cc2104027305e9009cc20ac02730589009cc0ae402730b37009cc106402730573009cc15bc0273056b009cc091c02730815009cc184c02730441009cc119402730567009cc1614027309fb009cc111402730627009cc22c4027304e1009cc13fc027304fb009cc13f402730827009cc217402730505009cc140c02730be5009cc10f402730173009cc0ffc02730249009cc2bcc02730a8d009cc208402730919009cc02140273016f009cc123c02730ac1009cc259c027301390100c27e40403058f0100c20e4040301330100c27dc0b25) (ReplayFast.packedGroup 3 0x20185c68080610c2020181338080614820201852280806041e020180e180806051606d880ffc118c03ff012500ffc119403ff0be500ffc0d5c03ff0bf700ffc0c7c03ff01d300ffc02b403ff045500ffc07fc040300e50100c05a4040308f70100c0c54040307f30289407fe17ca01ff85e9807fe086201ff82b9807fe105601ff84f3807fe02ce01ff82b7807fe0a2601ff8493807fe062a0a1e80e9c104403a7003b01d44045e09c2011782788045e097e05bc8089c2fdc022702490089c300c0227008b0089c027c022700ed0089c091c022705890089c1614022708b10089c0d5c022704e10089c0c7c0227049d0089c044c022f0201008bc074c022f011700ffc104403ff034d00ffc00ec03ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34d82a380d360a4a034d812e80d360076034d81d180d361496034d81db80d36075a034d8572822fa04bb061f012ec2f4c04bb03b1012ec10c404bb03eb012ec10d404bb03dd012ec27ec04bb0009012ec2afc14b1020182c480806036e02018124808060b0a020181ab8080609c202018286808060a1602018283808060d4602018273808060482) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f7857980bde0b0a02f7832c80bde0aea02f782b880bde0ada02f782b480bde17ae02f7813380bde0b7a02f781a980bde05ee034d819680d360436034d80e680d360c42) (ReplayFast.packedGroup 0 0x2f7818f80bde06ae02f7808b80bde09c2))))))
def a1 : List (Nat × Nat) := [(118,0x1c507f03cc18209903f0100042011), (137,0xfe07983c01820af0480224042011), (139,0xf3062830417c0af0500274132040), (150,0x3cc1e00b605600d8062011), (156,0x38a0fc07982d810007f03c81b80a804f01d80dc034016), (160,0xfc07c03cc1e00ba05b02b00fe06e0280124074011), (183,0x3e01e60e006403041500a004c8250120084), (185,0x4001e20ec068033c1820af), (233,0x3cc1c00ba04e00e8042011), (255,0x38a0fe07983c01c00cf05f02e81700b6057827013207f03c813c042011), (256,0x38a0f306082ec15e0a004f8264110040), (302,0x7141f80f307803801980ac054027010006e030013c042011), (379,0x1c507c83cc1e00e006082f81780af04c825c0fe06e02000ec042011), (561,0x3cc1c00b604e00d8042011), (649,0x1fc0f3070033c17c0ba05b02bc14009f04e025810804f), (734,0x1e60c506082f81780b80578280128040), (749,0x3e01e60e004e01e0042011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab70132c280c04cb05670132c205404cb0461040f404e60666013981ab804e6063e0139827e804e60a060139858f804e60272026580a48099617fe0265815c809960dbe026580e180996161a026580e68099603fe0265829280996052e0265813c809960a6a029480ffc13ec03ff050100ffc185c03ff0837027c4073609f601cd8280807360c2201cd827c8073605520bf880a4c03640293000b00a4c0d5c029304ff00a4c13ec029304fd00a4c209c0293034b00a4c140402930bd300a4c1664029309e700a4c20a40293084100a4c249c029309d900a4c0d4c0293016700a4c05840293065f00a4c15dc029304f900a4c230c0be50139803f804e6066601398005804e606ae0139827d804e60a020139801d804e60272014982b18052602260149852580526161a014980e182a4a0273016d009cc0394027300d9009cc196402730567009cc3024027309e102b54044e09c2011382b18044e1496011382788044e097e011382e68044e0b82011381868044e0332011381908044e12d608208042c0354010b0c030042c027c010b05850042c2f94010b008b0042c03b4010b0bf70042c091c010b05890042c0d5c010b04e10042c0c7c010b06590042c15d4010b05710042c15b4010b04ff0042c13ec010b05010042c204c010b03f90042c2094010b06470042c15ac010b056f0042c275c010b09e10042c2744010b05730042c2c7c010b06070042c044c010b03330042c0914010b03f30042c1154010b01390042c0524010b03f70042c00ec010b03a50042c13c4010b04bf0042c282c010b05570042c1734010b0a930042c1704010b06ff0042c070c010b0b0d0042c0664010b03e30042c17c4010b008505c9405260cb2014982ba805260ae2014982b680526104a0149827f8052609fa0149827d805260c260149815c805260bb20149836f8052608ca0149818a8286202730659009cc15d402730571009cc15b402730825009cc0914027303f3009cc115402730333009cc0dcc027303cd009cc168c02730563009cc291c0273055f009cc2c4c02730813009cc15ac0273056f009cc15cc027303f9009cc0c7c027304ff009cc13f4027304fb009cc07a40273013900a4c0e940293079b00a4c00ec0293030b00a4c2f4c0293067100a4c184c029305d900a4c11940293012500a4c2d6c029301510401404e61026013982b5804e60ade013982b9804e60bd2013981fc804e601b2013985ff804e603ae01398490804e60f52013981fb804e6161a013982a9804e60302013980b6804e60c8a0b8e8089c300c0227009f0089c1614022700d50089c191c0227008b0089c03b4022708130089c15ac0227056f0089c15cc022706070089c17a4022706590089c2744022709e10089c0fe4022700d90089c15d4022705710089c15b402270bf70089c091c022708250089c2f94022705890089c0d5c022704e10089c0c7c02270113009cc0fdc0273003b009cc05b4027303a5009cc13c4027306b1009cc09940273032d009cc04e402930b0d00a4c070c02930ad500a4c2a940293055300a4c0764029303f300a4c02b4171d01398278804e609c20139825f804e60b820139832c804e60aea013982b8804e60ada01398123804e6104a013981fc804e6102601398285804e603ae013982e6804e6096a013980cc804e6158e013981f1804e6172a07308089c1624022706590089c204c0227056b0089c274402270b1f0089c15d4022705710089c15b4022702470089c2094022704e10089c13fc022704fd0089c13ec022706130089c0ae402270a8d0089c176402270b370089c1b74022703fd0089c059c022703f30089c0c64145100d5860180356013e00d582c28035617ca00d580458035601da00d585fb80356048e00d582c48035606ae00d5827080356063e00d5832c8035609fe00d5828180356049200d5857980356036e00d5808980356022e00d581008035603fe00d5830980356057200d58546803560dc600d5836e80356038600d5818c80356152a00d583cd80356096600d5825d80356092600d5859180356051a00d581418035601aa0139840b804e60826013981f3804e607520139820a804e6082e013984ee804e602ce01398042804e6020601398247804e6028201398433804e610ca013980a48282201ab0315006ac140401ab0505006ac138401ab031f006ac2bcc01ab0a8d006ac1b1401ab0613006ac0d5c01ab0117006ac161401ab0355006ac13fc01ab04fb006ac13f401ab0827006ac217401ab01cd006ac134c01ab06e7006ac0aa401ab0553006ac13e401ab00bf006ac03540273071b009cc0b2c027307fd009cc0cb40273021b009cc0bdc0273034d009cc102c0273090b009cc059c0271034d809a80d3602be034d824780d361452034d820380d3612ce03e480e6c0c54039b031f00e6c1384039b0a8d00e6c184c039b035700e6c045c039b0af300e6c1614039b035500e6c140c039b050100e6c2f5c039b051500e6c16f4039b035300e6c0cb4039b021b00e6c0734069b06d301a6c1be4069b055301a6c02fc069b02f701a6c04e4069b03a701a6c101c069b03e501a6c102c069b03d901a6c0024069b046d01a6c000c181902f781da80bde087e02f7821c80bde07de02f7820480bde07be02f7800480bde08c202f7807d80bde0006097480ffc0c7c03ff0bf700ffc080403ff035700ffc092403ff011700ffc138403ff0af300ffc161403ff0be500ffc03b403ff024700ffc162403ff050d00ffc141c03ff01d300ffc07fc05ef05db017bc0d3405ef0861017bc0bdc0a25034d85fb80d36048e034d823180d36015a034d85f280d3606ae034d81aa80d3609c2034d818f80d3609a6034d827980d360dce034d815680d360aa6034d805f80d36124e034d81a6814ee17a6053b8218814ee07d6053b821a814ee010a053b80b082f9a069b04ff01a6c13ec069b04fd01a6c209c069b085d01a6c00ec069b09ef01a6c0ecc069b03a301a6c0edc069b008501a6c156c069b010301a6c056410cd) (ReplayFast.packedGroup 3 0x31f017bc13ec05ef0501017bc159c05ef0815017bc158c05ef0455017bc0b2c05ef0329017bc13bc05ef02f701b9c154c06e704f901b9c0d3406e7014901b9c00ec06e7016d01b9c292c06e704bf01b9c2f2406e7062b01b9c21dc126d034d827f80d3609fa034d828180d3617fe034d814b80d360f36034d854a80d36052a034d824a814d205ef0357017bc0c7c05ef0525017bc248405ef0a4b017bc00ec05ef0149017bc073403fd02cb82b380b2e10e202cb841080b2e0eaa02cb823880b2e013a0096812dc0ccc04b70357012dc0d5404b704e1012dc196404b7050d012dc141c04b70503012dc124404b706bb012dc274404b70861012dc1e7c04b70553012dc15ac04b704ef012dc096c0597))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x139832c804e6069601398280804e604b60139809c807be0ad601ef82b7807be13c201ef84e1807be177201ef82b9807be0bd201ef8303807be108201ef84ec807be0b1601ef80b6807be0c260148809cc091c0273000b009cc01fc0273025b009cc04e403df01e900f7c07bc05ef0319017bc2c7c05ef0245017bc0ccc05ef0357017bc138405ef) (ReplayFast.packedGroup 0 0x139803f804e601b201398199804e6001601398123804e6063e))))
def a2 : List (Nat × Nat) := [(66,0x7f03cc1e00c104800b8042011), (106,0x7f03cc1e00c10578240042011), (137,0x5f8079830413409904581b807c03b01800bc03800e), (156,0x1c507983b819e0c105f82b813e09903f81c40dc04f01d80bc042011), (164,0x7141e60e0060828013208403f81c40dc06002780f805e011), (230,0x1fa0f3070833c18a0c1050027c132084), (255,0x3f01e60e106f033c1980c50500270132084), (306,0x31a02d815c0ac054012408a03e01d80c005e00e), (357,0x31a02e815c0ac03700f807603201800bc03400e), (422,0x1e60ee070837819e0cd06403141820ba04f826c13208e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1398273804e6048a05c6808dc0004023705e9008dc210402370585008dc044402370247008dc13840237031f008dc196402370575008dc15c40237056d008dc0cb402370075008dc01e40237001b008dc159c023705a5008dc15ac02370085008dc166c023704e7008dc091404cd008582c2802160cb200858033802161786008581318021607ae00858279802160f56008582bb802160b16008580af82ba200cf03530033c0bec00cf02ff0033c15dc00cf0ae902c54006e0bd2001b84838006e09c2001b818f8006e0ac6001b84108006e0c56001b85238006e1786001b825f8006e0d22001b81818006e00760bd28000c0cac000302470000c0d5c000304e10000c0c7c000305050000c140c000304fb0000c1404000305730000c20ac0003056f0000c15ac000305670000c00040037032d000dc01d400370079000dc20840037081f000dc13bc00370bc3000dc243400370991000dc131400370267000dc13e4003702df000dc1b2c00370869000dc09140037019d03d040006048e00018195800060ae6000182b7800060ad60001851080006102a000182b38000606ae00018280800060b120001827d8000610560001834a800060b0a000184fd800061052000184cd800060016000180888000609c20001818f8000606960001817b800060636000180048000600760001804280006051e0001859b80006102e0001822a8000608e60001808d800060606000185e1800060fd60001843880006104200018512800060596000182a98000612d60001847e8000600ce000180488000608960001800d8000608ba0001822780006027a000184ed80006152200018000816a2010b05850042c0444010b032b0042c0bdc010b031b0042c091c010b05730042c15bc010b056b0042c2884010b03570042c1404010b05890042c13ec010b082b0042c1a54010b03550042c1384010b031f0042c021402730245009cc205c02730473009cc046c027302b9009cc073402730303009cc07fc0273073f009cc2f0c027307eb009cc09ec02730553009cc1a6c04c9011b82b98046e0ade011b840b8046e0656011b82b58046e1442011b840a8046e1052011b84f38046e0b0a011b80888046e063e011b827f8046e09f6011b827e8046e104e011b82cc8046e124e011b806a8046e1786011b81a98046e05f6011b817f8046e086a011b82198046e179e011b82478046e08ca0b72806ac15ac01ab0815006ac205c01ab0455006ac0cac01ab0a21006ac159c01ab0505006ac140c01ab0501006ac21c401ab0821006ac289401ab096b006ac23f401ab0091006ac117401ab013d006ac2a44130100858123802160656008582b9802160ade008582b5802161442008582b3802161056008582c280216022200858270802160b8e0085812d8021609ce008582778021609e60085840b8021610e20085841080216086a0085809a823f200ff0c03003fc022c00ff009f003fc03b400ff0bf7003fc091c00ff0585003fc0c7c00ff0505003fc140c00ff0be5003fc035400ff0735003fc021400ff0139003fc07bc00ff00d9003fc01fc0237011b00a0c050402930bd300a4c10140293082b00a4c02c40291014182c2805060016014181238050606ae014181aa8050609c20141832c805060a1a01418283805060a060141830980506151a0141812d8050609220141835d8050613a20141843080506093a01418253805060f3e014182a9805060a82014182b58050609ce01418277805060282034d839680d3614420264808dc01fc0237000b008dc091c023704e1008dc00ec023700e5008dc05b4023702f7008dc17a40237011b01a6c02bc069b00b101a6c1004069b054d01d34046e00fe011b806c8046e0016011b81ab8046e06aa011b832c8046e0696011b82808046e13b2011b84f08046e0906011b80608046e1316011b82b58046e181e011b84788046e0aa6011b808d80d360d46034d819180d36130a034d851280d3604460a98817bc091c05ef0357017bc15cc05ef082b017bc15bc05ef056b017bc303c05ef0567017bc288405ef0563017bc292c05ef02f701a6c2b54069b0b0d01a6c075c022502f7827880bde09c202f7825f80bde0b8202f7819080bde0ae602f782b780bde0ad602f7840a80bde08aa02f7835180bde0ace02f7841580bde06ae02f7827d80bde0a0202f782a980bde09f202f7828780bde141602f7818c80bde059602f7819480bde179202f784da818aa03df013900f7c091c03df058500f7c0d5c03df031f00f7c13fc03df04fb00f7c13f403df082700f7c2aa403df0b3500f7c101c03df064900f7c305403df057300f7c20ac03df099b00f7c20a403df00b100f7c15bc03df025b00f7c166403df003b00f7c07bc181d025b82c48096e163e025b81ab8096e09c2025b85ff8096e0572025b85468096e166e025b836e8096e03fe025b829280d3202730247009cc162402730585009cc0d5c0273031f009cc13fc027304fd009cc13ec02730333009cc091402730139012dc2aa404b70b35012dc104c04b70407012dc192404b70c15012dc15cc04b7082b012dc266c04b70829012dc15bc04b7056b012dc159c04b70563012dc07bc04b70431012dc2ffc04b70613012dc073404b70a4b012dc10e404b7043b012dc11cc04b70135012dc057c04b70a29012dc007c11d101ef827d807be09fe01ef827e807be166a01ef82b9807be0ade01ef82b5807be0ace01ef81be807be001601ef8270807be069601ef801d807be076601ef825f807be03de025b80948096e029e025b84b08096e0c56025b803a8240a025308530094c1d9c025301290334407be09e201ef827f807be09f601ef827e807be104e01ef842e807be06a601ef84f7807be179605f0809cc091402730333009cc002c0273031f009cc19640273034b009cc1404027300d9009cc01fc0273013900f7c205c03df056f00f7c278403df09c300f7c274403df0bb900f7c15cc03df041500f7c17a403df060700f7c184c03df09d900f7c05b40291) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6070042c2784010b011b0042c17a4010b08410042c002c010b01110042c1624010b03570042c02c4010b00670042c2f1c010b0bc30042c0504010b03250042c08ac010b07ab0042c02140293026300a4c015c029304f300a4c1d540293014f05e7405060cb2014182ba805060ae2014182cd8050608aa01418058805060ad6014184e1805060c0e014184e88050613c2014182f480506108201418005805060222014181238050606ae0141818f805060282014982388052614fa0149802b805261496014983aa8052600760149804e8052617a6014984c380526039a057680a0c02c4028305e900a0c0c7c028303a300a0c0f5c0283003b00a0c258402830bd300a0c053c0283061300a0c0734179d) (ReplayFast.packedGroup 2 0x293060700a4c17a402930bf700a4c0c7c0293014100a4c2f1c0293046300a4c184c029301cd05e7405060bd2014184208050606a60141817d8050617ba05768042c1964010b05750042c15c4010b031f0042c1384010b01390042c166c010b05850042c0004010b056b0042c270c010b))))
def a3 : List (Nat × Nat) := [(0,0x35707141e60f1060827c13207f02000bc042011), (13,0x1abcbf00f3078830413204001600a0042011), (51,0x3b59ac0cba1c508083c418207f037013c076037), (63,0x3f81e60f00608240042011), (66,0x6350e283cc1e20c104f82640fe04001b80bc042011), (106,0x70332e03cc1740b605601fc0dc06401800bc01c00c), (141,0xe283cc1e20c104f82640fe04001880bc042011), (148,0xbf03cc1e008003f81c00dc06402f00f8076037), (156,0x3c41820bb05c028013e040), (160,0x35785f82020fe07983c418207f032015009e03e), (164,0x6af0bf03f81e60f106783141820b604c82100fe06402a013c08003e01d80d8042011), (301,0x7141e60ee070830417c0a004f8264108040)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb11006ac294401ab0563006ac159c01ab056b006ac275c01ab0993006ac0cac01ab007f006ac0dac01ab09e1006ac15bc01ab0573006ac17a401ab0629006ac210401ab09c3006ac181c01ab09d1006ac162401ab04e1006ac1a8c01ab0455006ac035401db03530076c038c01db034f0076c0bf401db05eb0076c2f4c01db0bb70076c119401db0a190076c307c01db00770076c111c01db03230076c21d401db03610076c157401db0181054e4038e08aa00e381b88038e016200e381b58038e14a200e382b18038e0ace00e382b58038e0ade00e382b98038e0bd200e383148038e0a0a00e382808038e06de00e3823a8038e12da00e385ee8038e06c200e380a78038e02a600e382778038e111a00e384c38038e06be00e381938038e044600e382628203a01ab007f006ac0dac01ab0585006ac196401ab0a51006ac158c01ab0567006ac15ac01ab09e1006ac15bc01ab0573006ac17a401ab0629006ac274401ab0247006ac1ab401ab0589006ac0d5c01ab04e1006ac021401ab036f006ac058401ab096d006ac2ba401ab0361006ac0db401ab054902f6402160a16008582838021609fe0085827d8021609e600858353802160e22008580e6802160be2008585e581c0a00ff0585003fc196400ff0a51003fc158c00ff0567003fc15ac00ff09e1003fc15bc00ff0573003fc17a400ff0629003fc210400ff09c3003fc181c00ff09d1003fc275c00ff0247003fc1ab400ff0589003fc0d5c00ff04e1003fc15d400ff0571003fc15b400ff0569003fc159400ff0349003fc04e400ff0365003fc02b400ff0455003fc019c00ff0bc7003fc2f0c00ff0915003fc0d8400ff0473003fc002400ff001b003fc07340be5001b81b28006e00ae001b81ac8006e0cb2001b82ba8006e0ae2001b82b68006e0ad2001b82b28006e06ba001b85218006e0ac2001b85888006e1326001b85288006e0ac6001b82b38006e0ad6001b82b78006e0ae6001b82f48006e0c52001b81b78006e130e001b80a98006e013a001b85e78006e12e2001b83d580d7a001303630004c18cc0013024903fe4000617ee0001804580006013e00018123800061806000182c4800060b0a000181ab8000609c20001818f800060cb2000182ba800060ae2000182b68000609fe0001827e8000609f6000180768000600fe0001809c800060002000980048006e0ade001b84f08006e13a2001b82b98006e0bd2001b84208006e0c52001b800d802160b360085804280356104a00d582d18035600ce00d582b180356178e00d5852580356007600d581fb803560c2600d580e6803560bb200d581fe8035602be0ae88042c1614010b06590042c2784010b056f0042c15cc010b05e90042c18a4010b08410042c2744010b02470042c1624010b03570042c0c7c010b02490042c087c010b02d50042c045c010b07fd0042c096c010b006702314006e0b0a001b832c8006e0012001b84f08006e0ade001b82b98006e0bd2001b83148006e1082001b84e88006e063e001b82708006e0272001b81238006e0b12001b81ab8006e102a001b84098006e0492001b810f8006e05aa001b808b8006e0ffa001b812d8006e00ce01d28004c0c7c001304e10004c04e4001302470004c1624001305850004c0d5c001304ff0004c13ec001304fd0004c209c0013056b0004c205c001305670004c2054001308130004c02b4001304550004c158c001302490004c06dc0013021f0004c0b54001305c70004c045c0013052d0004c1ff4001304f30004c292c001303230004c0d4c001303030004c0bfc0013003b0004c10cc001305990004c2f4c001304350004c1194001301250004c20a4001301350004c18a4100d0001818f8000617ee000182708000602720001807680006048e000182c28000606aa000181958000600160001800080026023600098042800260ace0009840a800261442000980048006e102e001b80a48006e029e001b80368006e00de001b80a28006e01aa001b82418006e0902001b82438006e129a001b800d8038e08e200e3802b81dd201ab031f006ac2fdc01ab04e1006ac04e401ab0817006ac0cac01ab0a21006ac17a401ab0841006ac044401ab00d50071c2f0c01c703030071c0bec01c702ff0071c050401c70bd30071c15dc01c700e305e840356102a00d5840b8035608aa00d582b3803560ac600d5819580356144200d581658035601aa01ef818c807be061a01ef800e807be0b9a0a4a80a4c002c0293011100a4c0cac0293096100a4c289402930329000d4002617ee000981238002606560009807680026010a0009851080026102a000982b380026023600098000800260b0a000980058002602220009818f8002609c20009809c800260b12000981ab800260cb2000981a58002613ae000984f0800261386000984e8800260012014981bb80526029201ef84b0807be1206001a80a4c1404029304fb00a4c1a54029305e900a4c21040293031f00a4c2fdc029304e100a4c04e40293014f00a4c04bc0293014100a4c2f1c029301d300a4c184c029302b900a4c0734029306eb00a4c10540293057700a4c0cec0293046504a2400260cb2000984e8800260ace000982b180026048e000981958002614420009840a80026023600098000800260bd200098420800260b0a000980058002602220009818f8002609c20009809c800260b12000981ab8002600ce000985e3800261786000985258002610e2000984108002600120149801d8052611fa014985e980526026a014980e6815da010b0bf70042c03b4010b011b0042c0004010b05e90042c241c010b05850042c002c010b01110042c0c7c010b04e10042c04e4010b02470042c1624010b03570042c1964010b05750042c15c4010b056d0042c0d2c010b05010042c15ac010b09d70042c2784010b09c30042c2744010b059b0042c0214029300af00a4c16940293037500a4c158c02930a4700a4c157c02930b1300a4c052403df014f00f7c23cc03df075500f7c01841079) (ReplayFast.packedGroup 4 0x6ac196401ab0575006ac15c401ab056d006ac15a401ab0565006ac0d5c01ab0363006ac092401ab0117006ac245401ab04e1006ac2bcc01ab0361006ac11f401ab0a51006ac158c01ab0567006ac15ac01ab09d1006ac275c01ab0359006ac0d7401ab0a43006ac158401ab0b11006ac091c01ab06ad006ac143401ab050b006ac166c01ab04e7006ac090401ab0b8d006ac080401ab0267006ac0c9c01ab0205006ac290401ab0309006ac060c01ab032d006ac2ad401ab058d006ac154c01ab035f006ac2b9401ab0007006ac03ec01ab0461006ac1dcc01ab006503b8402c60cb200b182c2802c614a200b182b1802c60ace00b182b5802c606e200b1803f802c606d600b184ef802c613c200b182b7802c60ae600b182f4802c60c5200b18420802c6138600b18303802c613ae00b181ac802c60aea00b182b8802c60ada00b182b4802c60aca00b181ae802c6148600b182b0802c6162200b18123802c60d5a00b18270802c60a1a00b18285802c60a0200b18195802c6132600b180588035601aa00ed82cd803b609ce00ed8122803b6048200ed83da803b604ce00ed8193803b606a600ed8196803b60eaa00ed85db803b611da00ed80a7803b6107e05ea806ac091c01ab06ad006ac0dc401ab00b1006ac161401ab0359006ac196401ab0575006ac15c401ab056d006ac15a401ab0565006ac0d7401ab0a43006ac158401ab))
def a4 : List (Nat × Nat) := [(0,0x1fc0f30608240042011), (4,0x2000f3060828013e090038010005c010), (13,0xfc07983c41820ba04801fc0c805e02780f807803201780b4020004), (63,0x7141e60f1060828013e09904801fc080010), (66,0x8003f41e60f006783141820a004f8264108040), (88,0x7141fc0f3060828013e099048010005e010), (106,0xe283cc1820a004f826412007102000e805c010), (113,0xfe07e03cc1e00cf06082e8120080032015009e03b01b80bc02000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b9004fc2c34013f0857004fc1ef4013f04df004fc2b74013f09ad01b64021614be00858286802160a16008582c08021603b2008582758021604860085834c802160afe008582be802160af60085832c802160aea008582b8802160ada008582b48021610a20085836e80216161a0085819f8021613460085825a8021614620085832a8021614c20085815982a5a003f0581000fc0764003f04eb000fc2674003f0b27000fc21441619001d8528800760ac6001d82b3800760ad6001d832c800760aea001d82b8800761222001d82b6800760ad2001d82b2800760b0e001d84e880076003a001f800f802160666008585fd80216013e0b5e800fc2944003f0563000fc159c003f0659000fc15d4003f0571000fc0074003f059b000fc2444003f08c9000fc0db4003f016b000fc160c003f056b000fc15bc003f0573000fc270c003f0607000fc17a4003f09e1000fc18a4003f09d1000fc275c003f0587000fc15b4003f001f0042c027c010b02510042c0934010b05a30042c021401630b5d03564027e14a2009f82b18027e0ace009f832c8027e0aea009f82b88027e0b36009f818f8027e17f6009f85998027e057206788042c0544010b014f0042c2944010b05630042c159c010b06590042c15d4010b05710042c166c010b008b0042c2c7c010b03590042c15b4010b05690042c1594010b035d0042c290c010b05610042c2c44010b05a30042c264c010b0085004fc0714013f06ad004fc049400c5008b818f8022e03b2008b85228022e057206788042c158c010b06590042c15d4010b05710042c15b4010b05a30042c159c010b059b0042c0c7c010b050d0042c142c010b06df0042c0ae4010b06790042c2fd4010b04eb0042c1d54010b0327011e4018e062a006380e18018e13ca0063802981572003f0a51000fc158c003f0567000fc1964003f0575000fc15c4003f001d000fc166c003f0911000fc2324003f036d000fc05ac003f0469000fc161c003f056b000fc2744003f0b1f000fc160c003f056f000fc15cc003f09c3000fc181c003f05e9000fc2784003f0629000fc0c7c003f056d000fc15a4003f0565000fc1434003f050b000fc13f4003f0b5f000fc2304003f0bfb000fc13ac003f01d9000fc0ae4003f085f000fc0934003f023d000fc1b7c003f05a3000fc1ab4003f0c1b000fc17e4003f0315000fc1e64003f0b5d000fc0494003f0b09000fc12a4003f04b1000fc0544003f015b000fc0cb4003f0add000fc2bec003f04c5000fc0d0c0e55001d832c800760aea001d82b8800761222001d84648007606da001d80b58007608d2001d82c38007614a2001d82b1800760ace001d82b58007613a2001d858f800760b06001d82b7800760ae6001d84e1800760c0e001d82f48007613c2001d83148007606b2001d82b6800760ad2001d82b28007606ba001d8521800760ac2001d858880076063e001d8286800760a12001d8237800760146001d800e8007e0d5a001f80308007e02aa001f835e8007e003e006385af8018e11820063815c8018e1592006380eb8018e161a006380e48018e0dc60063812a8018e15ba0063826d8018e03e60aae800fc158c003f0567000fc15ac003f056f000fc15cc003f05e9000fc1964003f09e1000fc160c003f0629000fc270c003f0607000fc05ac003f00a3000fc0184003f09d7000fc1434003f0509000fc1eec003f04dd000fc0714003f0255000fc2abc003f0323000f40186069600618280801860ece006183b28018602420061809e820f2003f0563000fc1964003f0575000fc15c4003f056d000fc168c003f0993000fc028c003f046f000fc05ac003f0469000fc159c003f056b000fc15bc003f0573000fc17a4003f0629000fc15a4003f0505000fc140c003f0501000fc0554003f014f000fc1af4003f0761000fc2b74003f0a31000fc01f4003f005f000fc0184003f0aa9000fc19c4003f0981000fc2434003f00c9000fc0484003f0553000fc03bc0fad001d8351800760cb2001d8528800760ac6001d82b3800760ad6001d84e88007613c2001d84eb800760ade001d82b9800760bd2001d81ac800760aea001d82b8800760ada001d82b4800760aca001d81ae800761486001d82b0800761622001d818f800760a0a001d8281800760a02001d835980076024a001d822a80076169e001d83b380076062a001d80a88007602a6001d80ad800761006001d84e5800760aba001d8338800761002001d84c08007600a2001d857a8007606be001d819d80076002e001d84878007603020b068000c2fdc0003031f0000c1964000305750000c15c40003056d0000c15a4000305650000c300c0003008b0000c13840003009f0000c0d5c000305850000c1624000302470000c0004003b06ad000ec2944003b0371000ec158c003b0567000ec15ac003b056f000ec2784003b09c3000ec2744003b0573000ec181c003b05e9000ec18a4003b007f000ec0dac003b09df000ec02c4003b0363000ec0924003b0af3000ec045c003b0361000ec2454003b047d000ec0354003b00ad000ec007c003b0085000ec1ff4003b036f000ec0cb4003b0161000ec301c003b001d05b84007e0002001f85fb8007e0116001f804f8007e048e001f83568007e06e2001f818f8007e1806001f803f8007e06d6001f80588007e01aa001f80568007e0cb2001f82ba8007e0ae2001f82b68007e0ad2001f82b28007e06ae001f81b18007e0492001f808b8007e122a001f82708007e15e6001f81b08007e08fa001f82c28007e14a2001f82b18007e0ace001f82b58007e13c2001f82b78007e0ae6001f82f48007e0c52001f84e18007e0c0e001f81ac8007e06a6001f80768007e065a001f80318007e04ce001f82798007e06de001f85ee8007e16e2001f80ae8007e003e08328076c0d4c01db00ad0076c11f401db06590076c277c01db09e10076c15bc01db05730076c17a401db06290076c210401db09c30076c181c01db0bbd0076c17ac01db0c070076c007416e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d8285800760a12001d82838007614a2001d81b8800761222001d82b1800760ace001d82b5800760ade001d800e802160af6008582be802160afe008582c08021614be0085834c8021608be0085823780216010a00b1826e802c6038a00b1811b802c6013e00b18565802c60cf200b185bb802c6125600b18566802c606da00b182ca802c609ae00b180b5802c6024a00b18260802c6169600b18257802c603ea00b183de802c6147a00b182d1802c615ba00b1819f802c6022208fa804fc1604013f067b004fc13a406c100858000802160cb2008582ba802160ae2008584888021617ee008581b880216003a008582bf8021608de008582bd8021608be0085834c8021614be008582c0802160afa00858528802160ac6008582b3802160ad6008582b7802160ae6008582f48021610820085818f802160ada008582b4802160aca00858286802160a16008585af802161182008582758021603b20085812180216064e008580428027e133e009f82eb8027e10aa009f84928027e06be009f85728027e0566009f81b08027e061a009f854b8027e0102009f83b98027e016e06bc8042c1964010b0a510042c158c010b05670042c15ac010b056f0042c15f4010b0a5f0042c1604010b050d0042c142c010b01d90042c13ac010b02430042c304c010b05950042c15cc010b05e90042c2104010b05750042c15c4010b09110042c0dc4010b056d0042c007c010b05a30042c0444010b0085004fc0c3c013f) (ReplayFast.packedGroup 0 0x1d80008007617ee001d818f800760cb2001d82ba800760ae2001d82b6800760a1a))))
def a5 : List (Nat × Nat) := [(0,0xfe0798304120021), (14,0xfe0798240042010), (15,0x7101f40e1057827c13a084), (48,0x1c0c2fc0f304001fc0f206e032017807c03b), (49,0x2aa04d816c09f04c825c10807601f00dc05e004), (69,0x1e60cf05d827c1360990480210082021), (79,0x1c407982f4120010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8190058c275c016303790058c0f3c016305750058c15c40163059d0058c159c016305630058c291c0163055f0058c2c4c0163084d0058c109c016309e10058c15bc016305730058c17a4016306290058c270c016306070058c161c01630bf70058c192c01630b1f0058c27740163031f0058c1434016305090058c13f4016304fb0058c132c016300b1008dc292c023704eb008dc13dc023704f5008dc204402370a49008dc1094023703e9008dc108c02370135008dc123c0237015f008dc032402370967008dc100c02370aa9008dc03bc02370391008dc01040237041f008dc0ae402370ac9008dc075c023701e5008dc2c3402370635008dc07240237070d008dc232c02370335008dc0ccc0237098d0432403be080600ef840c803be0ade00ef82b9803be0bd200ef8314803be0cb200ef82ba803be0ae200ef82ce803be0a1a00ef8284803be0f7600ef80e2803be066600ef812a803be046a00ef85e7803be07ea00ef8438803be064600ef80a781d82016304d30058c1344016304cb0058c0004016300050058c161c01630bf70058c192c01630b1f0058c0d5c0163001d0058c0c7c0163050d0058c1424016305050058c13fc016304fd0058c140c016304fb0058c14040163031b0058c00ec016300750058c107c016302b90058c02c401df00ed0077c1acc01df01c50077c1f2c01df0ac90077c14e401df02350077c1c2401df02a90077c1e6c01df0a950077c12cc01df04bb0077c12ac01df06db0077c13e401df05350077c07f401df02970077c0a5401df07350077c242401df07250077c0b3c0e4d00ed832c803b60aea00ed82b8803b6102200ed82c3803b6057200ed81bc803b6079e00ed82ce803b60ace00ed82b1803b6148e00ed82af803b6162600ed8213803b60b0600ed840c803b613c200ed82b7803b60ae600ed82f4803b60c5200ed84e1803b60c0e00ed8325803b6163e00ed84eb803b606ae00ed827e803b609f600ed8280803b6080600ed85b7803b6084600ed8064803b6084a00ed806a803b602ce00ed8554803b60d2a00ed8484803b6106200ed8154827b201ab0125006ac119401ab00ad006ac115401ab04ff006ac018401ab08f7006ac054401ab0315006ac200c01ab06df006ac157401ab049503cd4032602be0ae88058c161c016302b90058c20640163056f0058c15cc016306590058c270c016309e10058c192c016304270058c160c016303570058c13b401630b330058c2924016301ff0058c1094016303330058c0934016304230058c0cdc0163048f0058c057c01630bdd0058c100c016304650058c0494016308650058c056c0fb50005800e800160002000582c080016000a00b18538802c60cf600b18274802c6007203e88002c0074000b00010002c2fdc000b031f0002c0014016304270058c00e40163003f0058c0ee401630acb01cf4001617ee0005852f800160b02000582bf800160afa000582bd80016003a0005800080016063e00058286800160a160005827e800160a0600058002802c6099e00b1826f802c609b600b1826e802c6046200b1803a802c603b200b18423802c60e8e00b1839c802c6048600b1828c802c60dc200b18552802c6067e00b1815c802c6057e00b18161802c6058200b18159802c6016200c98248803260ea200c9824b803260a2200c9838f803260aa600c9806480356083600d5821180356083a00d58318810920193057f0064c15ec0193003f0064c0e6c0193095901ce402c6061e00b1825a802c60af600b182bf802c6015a00b1800e802c6000200b185fb802c60d8e00b18593802c6041200b18106802c60c1a00b18374802c60c8a00b18042802c6007e00b181cd802c6072a00b184d680e2a010b03db0042c108c010b03f50042c25ec0841000585fb8001614be000582be80016003a0005800080016063e00058286800160a1200058002802160b820085803c8021600ea008580e280216046e00858357802160e12008580fc802160956008580c980216093606da803cc297c00f30581003cc143400f3050b003cc076400f30847003cc1ce400f30243003cc128400f304b5003cc082c0d8d0075832c801d60aea007582b8801d60ada007582b4801d60aca007585af801d607560075801a80e42000b001d0002c0004000b06590002c15d4000b05710002c15b4000b05690002c1594000b00790002c001400eb04c3003ac2d7c00eb03ab003ac00d407210005803c800160af6000582bf80016015a000585fb8001614be000582c0800160afa0005800e8001600020005818f800160a1a00058285800160b6e000580ec8001604860005819380016000a0075801f801d6001e0075822f801d608de00758460801d610ae0075800f801d6182600758586801d60716007581ca801d6096a00758088801d600160075832a801d611f2007581598182a000b0a5f0002c1434000b050b0002c1604000b01d90002c090c000b03270002c15f4000b057b0002c0c7c000b06590002c15d4000b05710002c1674000b03cf0002c0de4000b03910002c159c000b00410002c001400eb0563003ac107c00eb0a47003ac215c00eb001f003ac304c00eb055f003ac2c3400eb03f5003ac107400eb0b13003ac216400eb030b003ac12d400eb000b003ac0fa400eb0655003ac177400eb00750042c0ac4010b0a730042c278c0835007985fb801e614be007982c0801e60afe007982be801e60af60079800e801e600020079818f801e60a1a00798285801e60a12007980e2801e6159600798260801e6046e007985a5801e6095e007980fa801e60f7a00798255801e60dc20079851e801e6160e00798042801e607560079840c801e607ea007981ed801e60076007982b7801e600f200b1820f802c60ae600b18495802c6055600b18163802c6058a00b18154802c60bd200b18306802c6084600b1830a802c60d7200b184aa802c60f2209168042c1604010b00390042c003c010b0b770042c022c010b03a50042c0ed4010b03af0042c002c1359) (ReplayFast.packedGroup 3 0x59d008dc159c02370563008dc291c0237055f008dc2c4c0237084d008dc109c023709e1008dc15bc02370573008dc17a402370629008dc270c02370607008dc161c02370bf7008dc192c02370b1f008dc27740237031f008dc0d2c02370501008dc01d402370391008dc01040237041f008dc0ae402370ac9008dc0c64023701d7008dc2c340237058d008dc0724023706e3008dc0ccc02370255008dc0fd40237005f008dc046c028b0bcd00a2c2f6c028b035300a2c27640841011b832c8046e0aea011b82b88046e1022011b840c8046e0ade011b82b98046e0bd2011b82138046e1492011b82128046e179e011b809a8046e02a6069c8058c0074016300010058c0014016305830058c19640163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14582ef8051605520bf8808dc196402370575008dc15c402370001008dc2044023700b1008dc007402370005008dc160c02370819008dc275c02370379008dc0f3c0237) (ReplayFast.packedGroup 0 0x14581ab805160cb201458285805160a0e01458388805160d4e014584f6805161226))))
def a6 : List (Nat × Nat) := [(2,0x1c407f03cc120021), (58,0x3cc18009c04c0240042011), (60,0x1c407982f014a0a004f8274128090), (66,0x3e01e60f006002b815007f02000f806e00e), (88,0x1fc0f305e8240080021), (100,0xd6065d0e281fc0fa079037013c076037), (106,0x38195501e60de05d02d814009f04e023810808003f81e40dc06402f00ec06e004), (118,0x1c507f03cc1c20c005d02d814009f04e0264080011), (119,0x7e03e01e60c005c02b013e09903f81900bc04f02000ec06c00e), (141,0x7f03cc1740b704c0240080021), (162,0x197438a10007e83cc19e0bc05b828013e099)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x819000bc1674002f03cf000bc0de4002f064b000bc15bc002f09dd000bc275c002f09e1000bc270c002f0567000bc2c7c002f0573000bc181c002f0563000bc291c002f055f000bc2c4c002f084d000bc02c4002f00170031c1a8c00c700630077c01d401df03910077c076401df054d0077c010401df023d0077c14dc01df03330077c093401df041f0077c0ae401df06df0077c306c01df03150077c1e6401df04a90077c12c401df05f90077c03b401df06570077c0acc01df020d032a403b6080600ed81fa803b6084e00ed840c803b60ade00ed82b9803b60bd200ed8314803b60cb200ed82ba803b60ae200ed82ce803b6069600ed8280803b6149200ed8212803b6084600ed8247803b602be00ed8556803b613b200ed84f5803b6068600ed8554803b6044e00ed826281caa00c700050031c005c00c706a30031c02c400c700010031c196400c705750031c15c400c7059d0031c159c00c705630031c192c00c705830031c161c00c703570031c007400c70bf70031c0c7c00c704ff0031c13ec00c700630076c0ae401db00ed0077c107c01df003b0077c292c01df04bf0077c076401df08470077c1bfc0e8d006380028018e002e006383518018e01620063800e8018e0002006382c18018e0cb20063840c8018e13ae006381bc8018e079e006382ba8018e0ae2006382ce8018e0ace006382b18018e148e006382af8018e1626006384268018e084e006384f08018e0ade006382b98018e0bd2006383148018e0b0e006385fb8018e0c960063858f8018e063e0063827e8018e1666006385228018e00c600ef8126803be0dbe00ef8211803be038600ef85b7803be161a00ef820f803be0bea00ef801d803be149600ef825f829e201db06590076c15d401db05710076c167401db05670076c158c01db031f0076c140c01db02b90076c107c01db003b0076c292c01db04bf0076c076401db08470076c153401db0a790076c14dc01db024d0076c07c401db05f50076c1b1c01db0b0d0076c2f2401db07a700a44018e06f2006381e78018e0cb2006382ba8018e0ae2006382ce8018e0ace006382b18018e148e006382af8018e16260063858f8018e0a1a006382858018e1666006385228018e0666006381288018e049a0063836f8018e047a006381fa8018e0806006380e18018e064e006380928018e0aba00638031803b600a600ed804881d82002f00b1000bc0004002f0427000bc0014002f001d000bc2fdc002f031f000bc1964002f0575000bc15c4002f0811000bc03bc002f0403000bc046c002f0153000bc108c002f00170076c0d4c01db01690076c107c01db0bcd0076c03b400e9015380008054e003a015380028054e0cb2015382ba8054e0ae2015384088054e01de015382018054e0236015380588054e0b3a015382b38054e0ac60153840c8054e06ae0153818f8054e0a12015382838054e09fa015380a98056e09ca015b85b78056e083e015b801d8056e1496015b825f8056e1186015b84f68056e055a015b838b8056e04ee06e680a9c01d402a7039100a9c010402a7041f00a9c0bd417990017832c8005e0aea001782b88005e1022001782018005e015a0017822a8005e079e001782ce8005e0ace001782b18005e148e001782af8005e0b060017840c8005e13c2001782b78005e0ae6001782f48005e0c52001784e18005e0c0e001782c38005e0c960017858f8005e13ae0017818f8005e0696001782808005e00c2001782328005e024a001780a88005e02b60017847b8005e13d2001780a98005e0722001780208005e002e015d820f8057615ea015d815c805761832083c80a9c196402a7081900a9c275c02a7064b00a9c0de402a703cf00a9c15d402a7057100a9c167402a7056700a9c158c02a70a4700a9c157c02a70b1300a9c204402a7040300a9c02b402a7046500a9c115402a7056f00a9c15cc02a705e900a9c278402a7058300a9c18a402a709c300a9c181c02a7006100a9c054402a7012500a9c200c02a7055d00a9c27a402a7032300a9c23dc02a7031500a9c161c02a70b1f00a9c0d5c02a7031f00a9c052402a700d500a9c230c02a709ed00a9c060c18090149832c805260aea014982b8805260b3a014982b3805260ac60149858f80526063e0149827d805260a020149815c8052605160149820f805260db20149801d8052603060149852580526118604f8808dc109c02370583008dc196402370819008dc27840237056f008dc15cc023705e9008dc18a402370a49008dc109402370423008dc057c15d100ef832c803be0aea00ef82b8803be000200ef8408803be016200ef800e803be000a00ef82c1803be103200ef84eb803be06f200ef81e7803be0b3a00ef82b3803be0ac600ef8523803be0abe00ef8589803be109a00ef8213803be13c200ef82b7803be0ae600ef82f4803be0c5200ef84e1803be0c0e00ef8325803be17ee00ef8286803be0a1200ef8359803be023600ef826e803be0f7600ef80e2803be0a7200ef811a803be066600ef81fa803be064600ef80a4803be149200ef8212803be179e00ef8211803be01de0153809a8054e08ea015382478054e02be015380a78054e02ba015385df8054e0efe015385708054e0ef60153820d8054e068a015381938054e00be015381968054e0d9a015380ce816320293000100a4c2fdc029301c500a4c0014029306b300a4c13740293053900a4c0fd4029307bb00a4c0ccc029300b100a4c00740293058300a4c19640293081900a4c275c0293037900a4c0f3c0293057500a4c15c40293059d00a4c159c0293056300a4c291c0293055f00a4c2c4c0293084d00a4c109c029309e100a4c15bc0293057300a4c17a40293062900a4c270c0293060700a4c27740293058700a4c0c7c0293050b00a4c141c0293034b00a4c14040293014500a4c0d4c029309d900a4c2aa402930a6900a4c0be40293042300a4c107c0293080d00a4c01840293003b00a4c0cf40293015700a4c292c0293077700a4c0cec105d) (ReplayFast.packedGroup 3 0x11b81fb8046e0866011b82028046e16ba011b80888046e029e07548031c143400c7050b0031c08fc00c7024d0031c155400c7023d0031c0c9c00c703330031c14dc00c7000f0031c00e400c7031f0031c13f400c70063008dc1e6402370b0d008dc17d402370203008dc03bc023704bf053c403be076a00ef81d2803be074600ef80b5803be022200ef823b823e2016303570058c1aec016307f70058c1d44016305530058c143c07590063818f8018e092a006380e18018e0bf20063803a8018e11820063832b8018e05660063810681952002f0001000bc0014002f0583000bc161c002f001d000bc2fdc002f031f000bc1964002f0575000bc15c4002f050d000bc142c002f04fd000bc109c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x63801c8018e0162006384648018e008a0063801f8018e0b0e006380318046e0772011b81cf8046e15f204368005c1964001708a90005c002c023709d705334018e163e006382868018e0a160063811e8018e064e0063811f8018e049a006381998018e0a6e006380078018e008a0063818f8018e00c6011b836f8046e067e011b815c8046e0cfa) (ReplayFast.packedGroup 1 0x18e17ee0063800e8018e000a006380008018e0b06006383518018e0a1a006382858018e047e0063829b8018e00160063818f8018e002e))))
def a7 : List (Nat × Nat) := [(5,0x1c507982fc15c09f02780e802200f), (11,0xfe0798240080021), (49,0x7f03f41e60bc05d8268120021), (88,0x7141e60bc050026810a01c), (118,0x1fc0fc079830016c0ae056829811006402f014009e04001f005802200e), (119,0x3e01e60c005702b013807f027810407c03801800a803800e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d8265806761192019d82c3806761162019d827f8067609f6019d827e80676104e019d842e806760a1a019d8284806760af2019d81dc80676073e019d821b806760882019d84208067609d6019d827b8067609ea019d815c806760bd2019d820c806761232019d81f8806761056019d858f8067600c6019d80e2806761592019d83a580676155e019d80eb8067609560b0c8031c05c400c704690031c15e400c704450031c141400c705030031c103400c704550031c028400c707e50031c02dc00c700bb0031c04c400c701470031c259400c70a010031c163c0b25000380028000e002e000384648000e003a000380078000e008a0003801f8000e0072000380008000e0b0e000381ab8000e17ee0003818f8000e09fe0003827d8000e09fa000384138000e10ba000382808000e00c6000380778000e0006019d805880676163e019d80ce806a614ca01a981cf806a6086e01a98220806a6083201a983a3806a60e7201a9815c806a615f201a98158806a608de01a98186806a6159201a9836f806a6123201a9827c806a6085a01a98206806a6038601a980b8806a6055201a983f2806a6161a01a985b1806a6016e01a980cc806a607c201a984c780fc2033b006300cec0074033b001700cec00fc033b003900cec2fdc033b031d00cec06740353033300d4c029c035300a300d4c21b4035307bb020040676002e019d8002806761192019d800080676003a019d801c80676001e019d80318067601de019d80c0806760b0e019d85fb80676063e019d8001806760162019d858f80676008a019d801f806760b06019d81ab8067606aa019d827f8067609f6019d827e80676104e019d82808067602ba019d82b580676102e019d82b3806760ac6019d85c280676097e019d83a3806760e72019d80d68067609f2019d8489806760aaa019d840a8067602be019d805d806760262019d80aa806760326019d809280676128e019d856280676062a019d836f80676067e019d815c806760ece019d831481662032708c900c9c160c032708b100c9c1a0c0327058b00c9c10cc0327044500c9c210403270af900c9c305c03270c1500c9c2e8c087d018181a9806060cfa018180b58060602ca018185e6810fa02bf05d500afc2a8c02bf035300afc19f402bf016500afc2f34087d015d8464805760b06015d82c3805760cb2015d82b78057613c2015d84e1805760ae6015d82f48057617a6015d8303805761082015d8314805760572015d82c5805761592015d82348057602d6015d80ad8057602aa015d82ea80576071e015d82008057615f20a7680adc1d9c02b7006100adc0494080100ef8464803be0b0600ef832c803be077200ef81d4803be149600ef81da803be08de00ef8051803be0ac600ef8234803be02d600ef8059803be0ace00ef80aa803be0ad600ef82b7803be13c200ef84e1803be0ae600ef82f4803be0c0e00ef831480182000700010001c0014000705870001c2fdc0007031f0001c005c0007001d0001c01140007000f0001c018c000700ef0001c2c7c000708c90001c00fc000705830001c0d5c000706590001c075c00070b0d0001c000c02b7056f00adc278402b709c300adc15cc02b705e900adc2f4c02b7084100adc0ae402b7057900adc162c02b7060700adc18a402b7046900adc05ac02b7009300adc0e3c02b700a300adc018402b7015502ea4024e0bd2009384208024e0af20093827d8024e0a02009380e18024e0236009383718024e09f2009381998024e1186009382bb8024e08f6009385ee8024e02aa00b28001c0c7c000700010001c0014000700170001c0074000700450001c003c000700630001c03bc00070bf70001c075c00070b0d0001c0c64000708c90001c160c000705870001c0d5c000704ff0001c13ec000704fd0001c209c0007056b0001c205c000705670001c11bc000705630001c2e14000700030049c10dc012705990049c2f4c012704330049c028c0127067d0049c279c012708290049c11a4012709270049c18a4012700b30049c055400c1000380e18000e097e000382378000e0ace0003858f8000e09f6000382808000e0572000383718000e06660003808d8000e0aa60003827c8000e0562000383e68000e052e000383768000e0e7e000380d48000e0676000381a98000e02a6000383a48000e0e96000381978000e09c60003840a8000e01660003840f8000e08aa0003805e8000e0006009385408024e0126015b84618056e0882015b809a810fa02a7018100a9c075402a705b902e04046e0552011b80c182c1a01df05830077c0d5c01df03550077c196401df050d0077c141c01df04ff0077c124c01df06bb0077c20ac01df07f70077c274401df09a50077c129401df04a70077c128c01df079b0077c154c01df05e90077c2f4c01df08170077c1cec01df04d70077c143c01df00bf0077c210401df02b30077c0cbc01df042d0077c10ac01df06070077c2a5c01df062905d14018e003a0063800b8018e0072006380008018e000a006382c38018e17ee0063832c8018e00c600ef80ec803be00ea00ef8525803be011600ef82b1803be13a200ef82b58159a00c700050031c1a8c00c700170031c232400c7001d0031c003c00c700450031c00fc00c700390031c000400c705830031c161c00c70bf70031c0c7c00c7050d0031c142c00c704ff0031c13ec00c7023f0031c08f400c705370031c0ccc00c7024d0031c0c9c00c705550031c02c400c7000b0031c018c01df011b0077c054c01df00ef00adc19e402b70b8b00adc12fc02b706ff03a3403be163e00ef8286803be0a1600ef811f803be049a00ef82aa803be047a00ef8193803be066600ef829b803be057200ef836f803be038600ef80a4803be161a00ef8101803ba02a7038b00a9c182c02a7039d00a9c044402a7047b047c4052603860149825f80526161a014982fa81fea02370b1f008dc0ee402370a65008dc0e7c02370437008dc1fec023702b9008dc17d4023706df008dc070c1619) (ReplayFast.packedGroup 4 0x193800b8064e000a019384648064e0352019382aa8064e063e019385fb8064e00020193800e8064e00720193801f8064e008a019380078064e0006019380ce8064e0146019381988064e0b06019381aa8064e02ca0193809a8064e0baa0193805e8064e028e019380aa8064e12c6019383c38064e0ab2019385ee8064e0ae6019382b78064e0ad6019382b38064e102a019382b18064e024a019384058064e170a0193818c8064a0353031f00d4c2fdc0353000100d4c00140353001700d4c00740353003900d4c00fc0353004500d4c003c0353000300d4c0674035300a300d4c13d4035304f700d4c132c035308c900d4c160c035308b100d4c06b40353068300d4c162c0353043f00d4c11140353084100d4c305c035305e900d4c3054035301a900dbc053c129501ad818f806b617ee01ad8000806b6000a01ad800b806b6003a01ad801c806b6007e01ad8022806b6001e01ad8001806b6033a01ad8051806b609ea01ad827b806b6066201ad8265806b6119201ad82c1806b606aa01ad8234806b602d601ad82ea806b6017201ad80a3806b602aa01ad80d4806b60bd201ad8420806b617a201ad82bb806b608fe01ad84b182f72035306b300d4c003c0353050d00d4c14240353057300d4c266c0353056f00d4c15ac0353056700d4c158c03530b8500d4c071403530aaf00d4c14e40353032300d4c22a40353081300d4c21c40ead))
def a8 : List (Nat × Nat) := [(1,0xfe07982f0120021), (49,0x38b83f81e60c005b01f80fa07902080ec06002d), (73,0x6af07f03cc1c20de062830014009f04e826411c08704202000c80540278104070030), (119,0x1c507f03cc1800ba04e010406001c), (141,0x1c20c9050026412c087), (164,0x3cc1c20bc05d827c13a09a04c825c10803a), (169,0xf306c83141780ac04c8250112087), (173,0x38185f81e60ba05b02000fe07903701900bc03e), (174,0xcba1c507f03cc1800ba050027c13a09a04701fc0c004101f00c0030011), (175,0x14007c03cc1800bc04e81fc08203e01d80e006e030), (192,0x3e01e60bc04e82040fe041), (201,0x3f81e609d04801f4076021), (206,0x1c507f03cc1800bd050027c0fc06002080c0038018), (212,0x3f81e60b704e8240076021)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x535001fc0a54007f0347001fc0144007f003f002ac205400ab04dd002ac071400ab0aaf002ac14e40f4900518464801460cfa005180b580152007f0573001fc15bc007f0817001fc1154007f06b3001fc119c007f0829001fc11e4007f0623001fc160c007f0505001fc140c007f0501001fc1754007f00bb001fc02f4007f080b001fc04f4007f003f0028c305400a3014b0028c260400a300510044400fe0ae6003f82b7800fe102e003f822a800fe0d66003f82b5800fe0ace003f8414800fe1056003f823c800fe0c46003f82c3800fe06ae003f8282800fe0a06003f827d800fe0a02003f801f8022e16fe0980800ec188c003b0587000ec06cc003b08c9000ec160c003b08b1000ec2b24003b06df000ec1554003b0815000ec0c54003b001d0045c162c011704330045c1114011708410045c305c011700550045c3054007d005581ab801560c46005582c3801560bc6005584648015609f6005582808015606a6005580b2801560cfe0055839f80156087e00558157813e2007f0455001fc11e4007f05d5001fc23ec007f00bd001fc04ac007f0789041c4007602d6001d809282db2000700010001c188c000705870001c2fdc0007031f0001c000c003b0479000ec00dc003b003d000ec0074007f0573001fc20ac007f099b001fc20a4007f056f001fc15ac007f0567001fc158c007f0b83001fc0154007f0a45001f401561192005582c1801560b0e0055827f8015609f60055827e80156104e0055819f801560572005582cc801560866005583148015608d20055801c80156080a0055812681eea007f056b001fc159c007f0563001fc1a8c007f0623001fc161c007f01b3001fc2324007f0583001fc1414007f0503001fc1404007f0b33001fc2b24007f06df001fc299c007f0555001fc2054007f01c3001fc0444007f003f002ac05ac00ab0039002ac02cc00ab00cd002ac305400ab00b9002ac055400ab08f9002ac1dec00ab0ad1002ac123400ab005504c0400fe0c46003f82c1800fe0222003f81ab800fe0b0e003f82f1800fe1192003f827d800fe0a02003f81bf800fe07a6003f8219800fe148e003f82af800fe1626003f82ae800fe1326003f8029800fe0ef6003f805c800fe0166003f81a9800fe02ca003f833f800fe0e7e003f821f800fe055e04f8801cc05ac00730125047d400760c46001d82c3800760366001d8464800760b06001d832c800760aea001d82b8800760ada001d81a5800760a02001d82f4800760c0e001d85e980076120e001d8420800760572001d82c58007608d2001d80b5800760166001d805c80076023a001d80988007602aa001d8002800761592001d836f800760dba001d818a8007604a2001d800b80076003a003982d2800e606ea0039840a800e6104a003982b1800e60ad600398088800e6173200398523800e613ae003984f0800e616f20039847d800e6080e003982af800e6024200398114800e616260039841e800e607ca003984c9800e600b60808800ec2324003b0841000ec162c003b016b000ec11a4003b0583000ec0d54003b0125000ec2c24003b0ac503144005e071a001785ae80e2a000b06230002c161c000b01b30002c0d5c000b029b0002c1d3c000b02b90002c13f4000b04fb0002c077c000b01dd0002c2914000b0a410002c1b8c000b04a90002c19b4000b06f50002c1494000b027d0002c1c3413a5000385fb8000e0002000383118000e0b0e000380d98000e1192000382c18000e063e0003832c8000e0aea000382b88000e0ada000382b48000e0aca000385258000e076a000382b18000e02d6000382b38000e0ad6000382b78000e13c2000384e88000e0ae6000382f48000e0c0e000383148000e000a0003856b8000e07620003815c8000e0006001780ef8005e1672001783718005e074e0017818a8005e024a0b088002c188c000b05830002c1964000b0a4b0002c158c000b05670002c15ac000b09e10002c15bc000b05730002c17a4000b06290002c0d5c000b05870002c2744000b05e30002c2324000b03b50002c1a8c000b01b30002c13f4000b04fb0002c0c5c000b0005000bc0774002f0a45000bc2904002f02b9000bc07ac002f017b000bc19b4002f0b07000bc14940e150005818e800160cb2000582ba800160ae2000582b6800160ad2000582b280016000a001781268005e14a606e08002c05ac000b04690002c292c000b06230002c1964000b05750002c15c4000b056d0002c0e9c000b01250002c1d9c000b08fb0002c0544000b03310002c1164000b04770002c0224000b05370002c0e8c000b0b2b043a4000e02d6000385648000e0dbe000381d38000e062a0003809282c2200030bf70000c0c7c000306590000c00040007001d0001c0014000705870001c160c000700170001c00e40007003f0001c01140007000f0001c000c0117019d0045c024c011704eb0045c13b4011700750045c19e401170a4b0045c0ae4011705630045c159c0117056b0045c15bc011709e10045c270c011709d10045c15cc01170b1f0045c022c02bb0b3300aec17a402bb060700aec2b2402bb033300aec210402bb062900aec29dc074d0093818f8024e17ee009380008024e000a0093800b8024e003a0093801c8024e007e009380228024e001e009380018024e033a009384648024e0b06009382c38024e06ae0093832c8024e01de009380c98024e102e009381c78024e08220093820a8024e0ade009384f08024e1386009384e88024e0572009382348024e02d6009382b98024e163e0093804980576161a015d80eb805760dba015d8199805720327000300c9c13dc0327031f00c9c2fdc0327000100c9c00140327001700c9c00740327003900c9c00fc0327004500c9c003c0327019d00c9c0cc4032708c900c9c160c032708b100c9c0d54032700a300c9c06a40327055500c9c064c035b040b00d6c10fc035b057700d6c2a8c035b016b00d6c0494035b044500d6c2104035b013100d6c2014035b0c1700d6c305411f5) (ReplayFast.packedGroup 4 0xe1192000380008000e0c46000382c18000e0b0e000381ab8000e06aa000385fb8000e063e0003832c8000e0006001d80778007608f2001d801e80076003a005182f48014617a600518420801460b16005182348014602d600518059801460262005180a380146007e005183148014613c20051824180146090a005180608014615ee0051840b801461286005182a9801460676005185fc815da007f08c9001fc17a4007f0841001fc162c007f0469001fc05ac007f00b3001fc0554007f0583001fc181c007f0659001fc1414007f04ff001fc13f4007f0503001fc13ec007f0501001fc23ec007f0765001fc0484007f0123001fc165c007f081b001fc04fc007f013b001fc205c007f09e104c0400760002001d8311800760006001d807780076007a001d8464800760b06001d82c38007617ee001d818f8007609fe001d827d8007609fa001d8413800760ae6001d8414800760ade001d82b580076102e001d82b3800760ac6001d85c180076003a003f819f800fe0572003f82cc800fe0866003f833e800fe0c52003f8234800fe00c2003f80aa81752003b0573000ec15bc003b056b000ec159c003b0817000ec0d5c003b0623000ec161c003b082b000ec178c003b01b3000ec1434003b0509000ec13fc003b04fd000ec140c003b001d001fc0c64007f079b001fc2a54007f0495001fc12cc007f0b9b001fc2c5c007f0525001fc207c007f))
def a9 : List (Nat × Nat) := [(0,0x7f03cc120021), (1,0x38a0fe07982700fe05402080f8060021), (2,0x38a0f807983841760a004f8270136091), (11,0x5f81e60b6057026010007f03c817809e018), (28,0x3000fe079037017808203e01e00e006e030), (31,0x35787141e60c005d01fc0dc05402080f8078030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x384648000e0b06000381ab8000e063e0003827f8000e09f60003827e8000e104e000380018005e17c60017800e8005e01120017833e8005e002e008b83518022e08de008b8045802fe0ad600bf82b3802fe012600bf82b1802fe018200bf82ea802fe02aa00bf8072802fe017e0121806680486149e01218021804860866012182cc8048617a6012184148018201cb00e50090c249c02430bd304f340336122600cd8298820ba017f04ff005fc188c017f05d5005fc0554017f0765005fc04fc017f081b005fc04f4017f046f005fc23ec017f06a3005fc02fc019b008b0066c15ac019b05670066c2324019b05870066c0d5c019b04fd0066c0d2c019b04fb0066c1404019b08150066c1154019b00390066c2dfc019b012b0066c1a0c019b058b0066c2dd4107500bf81ab802fe06aa00bf835d802fe105600bf82a9802fe017e003e8065c13d4019701a30065c1fdc01970b4705a04005e063e001785fb8005e0002001780018005e0c46001782c38005e03660017800e8005e01120017800b8032e082200cb840b8032e008600cb80458032e071e00cb823d8032e0bfa00cb825f8032e082e00cb850e82e82002f08c9000bc0c7c002f0bf7000bc0004002f0003000bc188c002f0587000bc06cc002f001d000bc0224002f067d000bc0d5c002f0be3000bc160c002f050d000bc142c002f04eb000bc0764002f07f9000bc1534002f023d000bc14dc002f05e3000bc0934002f0327000bc028c002f033f000bc0a14002f00c5000bc032c002f0195000bc1aac002f06f5000bc0644002f00170066c0444019b038b0066c010c07ed001784648005e0aaa0017833e8005e0b060017800b80336008600cd821980336080a00cd81f58033608ee0038800bc0e6c002f038d000bc0e2c002f0387000bc005c019b014f03494032e063e00cb80008032e17ee00cb80ec8032e018a00cb81ab8032e0c4600cb82c38032e0ff200cb82f18032e17c600cb80d98032e119200cb82c18032e09fe00cb827d8032e09fa00cb84138032e0a0200cb85868032e0bf200cb80d18032e165600cb81148032e0dea00cb85f28032e0e6e00cb81848032e02fe00cb82a98032e09f200cb8065803360bd200cd82cc80336008600cd84f980336073200cd85bd80e1a019708c90065c160c019708410065c2aa40197058b0065c1984019700f70065c034c01970b030065c2364072d00c5827580316097e00c582e7803160f7200c580d1817e2014707f90051c0764014706df0051c028c018b04bf0062c070c018b07b905864028e09fa00a3860d8028e0f3200a382fc8028e095200a380d181bd2011306230044c161c011301b30044c0d5c0113050d0044c142c011304fd0044c13ec011305010044c0a6c011302b90044c1d3c011300890051c1a8c014704eb0051c07640147085f0051c08f401470ac90051c1b7c014707b70051c0524014707990051c13e401470c1b0051c12a401470b4902fc402260c46008982c3802260572008981ab8022617c6008980d9802261192008982c18022606aa008980448028e08de00a380458028e0ad600a382b38028e012600a380608028e014600c584f3803160d0600c580628032e08fe00cb82f48032e02d600cb84208032e0baa00cb80a38032e02aa00cb85e88032e00c200cb806580332014706230051c161c014703570051c2f8c0147046f0051c022c0147056b0051c024c0147029b0051c2324014705830051c00fc014708290051c030c014708410051c162c0147016b0051c1754014701470051c0554014700610051c032c014700cd0051c2f440147033d0051c14bc0147022100514033609ee00cd832b8033617b600cd81a28033611ea0aa88061c2324018705830061c3054018700a90061c029c0187016b0061c0604018704f7021f4030608ce00c182aa803060b6a00c1840f80306097e00c180e28145a015305830054c30540153046f0054c2324015308b10054c1414015305030054c1754015308fb0054c0554015307650054c04f40153013f0054c20e4015301270054c048c015305930054c162c0153044502c74028e0c4600a382378028e011600a382b58028e102600a380498028e007e00a384cd8028e0ace00a384648028e0b0600a385ed8028e045200a381168028e104200a384d98028e103e00a382338028e014600a98420802a6182a00a98053802a60cea00a9821f802a6070200a982af802a602d600a98589802a6132608f88053c0594174500a382338028e08de00a382c58028e0aee00a3854b8028e13ea05d48049c188c012705830049c2f94012701110049c08841025008b82c18022e0cb2008b82b78022e13c2008b84e18022e0ae6008b82f48022e0c52003e8044c0d5c011306230044c161c0113029b0044c1d3c011305830044c1964011304fb0044c1404011308170044c15bc011309e10044c270c011305730044c17a4011308410044c18a40113003f0044c11ec011305fd0044c105c011301a30044c1f1c011308310044c1bd401130275027c40076063e001d832c8007609f6001d8199800760152001d8053800760146001d82a680076102e001d82008007607e6001d80288007613a2001d859d800760086001d8586800760822001d80eb8007605720ac88001c2324000700010001c188c000705870001c2fdc0007031f0001c1964000705750001c15c40007056d0001c15a4000705650001c0074000700030044c0ccc011300a70044c028c011300890045c03bc011703a70045c0154011707bb0045c2b5c076100898464802260002008985fb80226063e0089801b80226007a008980288022600aa008981cb802260f760404802ac188c00ab0587002ac06cc00ab02b9002ac00140db9005181c7801460f760400800ec0d5c003b0355000ec0c7c003b0659000ec279c003b09c3000ec02fc003b00c3000ec15ac003b0553000ec159c003b0525000ec1aec003b0563000ec0eb4003b0b83000ec00f4003b0bd3000ec0ae4003b02a9000ec2fe403fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf859c802fe159200bf8118802fe047200bf8045802fe0dea00bf824c802fe093605c08045c127c011704a102e0400de0de60037824b81bda000700010001c188c00070bf70001c0c7c000706590001c15d4000705710001c15b4000705690001c13ec000705010001c0d5c000705870001c06cc00070003001bc0cb4006f0be3001bc1f54006f04a3001bc178c006f0b43001bc005c006f0b83001bc167c006f0081001bc1684006f08e5001bc069c09f1001d832c800760aea001d82b8800760ada001d82b4800760aca001d856b80076072e001d801b80ec2002f07d5000bc128c002f05e3000bc13ec002f0501000bc1d4c002f0b19027c4000e17ee000380008000e0c46000382c38000e0366) (ReplayFast.packedGroup 2 0x183057f0060c16040183023b0060c297c0183057d0060c15ec018306230060c1414018305030060c079c018302310060c08cc018305c10060c13240183049b0060c131c018306f10060c1bd4018301c10060c14ac018306850391402fe14be00bf82c0802fe0afe00bf82be802fe0af600bf80d9802fe053600bf815c802fe105a))))
def a10 : List (Nat × Nat) := [(1,0x38a0fe07981fc082021), (11,0x79833c18a0b0050026412208e), (14,0x1e60e004e0260082021), (27,0x1a00b0050024411c085), (40,0x3cc17c0ba04f80e806c018), (42,0x38a0f8079838417c0bb050027c138091), (68,0xe283f81e60e1050027c13a09103f810407c030), (69,0xf305e02e011a085), (73,0x31a07141fc0f305882440fe06f), (81,0x7983781a00bb05b02b81560a004f827412208e), (83,0xc003f81f40dc05e02080ec070030), (84,0x7020e283cc18008003f81b80a804101f00ec070030), (95,0x7101e60e1067828013e091), (96,0x1c407f03cc19c0bc050027c13609704a0244118085), (97,0x7020e283cc18009d03f81b80a804101f00ec070030), (98,0xf305d82b81560a004e8268132091), (101,0x1c5067833415a0a004f8274132091), (102,0x3e01e60e005b827c13a099), (114,0x38a0f307001fc0be04f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa784998029e09d600a780ec8029e0ff200a781218029e136200a7851e8029e064e00a782fc8029e092a00a780ca8029e0f1600a7819e8029e014e010980af80426016e010980a3804260212013f83db804fe0566013f8160804fe17a2013f837a804fe11ce013f8420804fe0322013f82f4804fe0ae6013f8411804fe0ade013f82b5804fe0ace013f8409804fe103e013f83fa820820213031f0084c0004021300030084c160402130bf70084c297c021300810084c24bc021309330084c13ac0213057d0084c1fe4021309b10084c28f40213050d0084c142c021301d90084c090c021305f90084c029c021307b90084c13540213057b0084c1b84021302330084c08c4021301950084c0cfc02130acb0084c229c021301810084c1a640213057f0084c188c021304ff0084c13ec021304fd0084c209c0213065d0084c0424027f013b009fc1bd4027f0191009fc0484027f0a4f009fc010c027f03f7009fc10cc027f0599009fc0f74027f0a61009fc26bc0bed013b8311804ee0382013b814c804ee0e46013b82a08174a021304950084c188c021306f10084c186c021308e70084c1a840213029d0084c15040ba500a7827f8029e09fa00a781968029e0f8200a784738029e054e00a7814e81972010300010040c000c010308a70040c2fdc01030a5f0040c16040103057f0040c15f4010306230040c0c7c0103050d0040c13f4010300810053c0714014f04dd0053c26a4014f09b10053c28f4014f06e10053c0cfc014f0a390053c08e4014f01dd0053c2904014f07dd0053c05ec014f08730053c0484014f0a4b0053c00f4014f00a70084c0cb4021308910084c1bdc021302a50084c0a9c0a6100a782be8029e135200a782c08029e14be00a780e28029e136200a783708029e148200a784398029e03ba00a782bf8029e047200a783ee8029e147a00a7819f8029e09ba00a782868029e0a1200a7811b8029e064600a782bd8029e08be00a784538029e0c4600a782858029e0a0e00a7827f8029e09fa00a7827d8029e021200a7840f8029e027600a782c58029e086600a782ec8029e108200a784958029e057e00a781638029e0bd200a7840e8029e0e2200a780888029e014e043e809dc15fc0277046f009dc15ec0277045f009dc1a640277016b009dc049402770aa3009dc00e4027709af009dc23fc02770155009dc1224027700fd009dc146c02770553009dc122c027702a902e84042614be010982be804260b02010984d48042613620109851e80426067e010982bf8042608de010982bd8042608be0109834c80426114e01098311804260cb2010982b3804260ad6010982b7804260ae6010982f48042617a601098420804261256010982c5804260b2a01098084800e20243057f0090c11bc0243057b0090c117c024306990090c1964024305750090c15c40243056d0090c15a4024305630090c167c02430add0090c159c024305a30090c15ac0243056f0090c15cc024305e90090c21040243058b0090c05ac024309af0090c17dc007100818001802060afe00818237802060af60081822f802060d320081800080206114e008185fb8020614be008182c0802060afa0081831180206063e0081832c802060aea008182b8802060ada008182b4802060a1a008182838020609f6008185c180206003a008182b1802060ace008182b5802060ade008182b9802060bd200818420802060b16008180b580206024a0081805f802060b2a00818095802060102012184d880486147a012183cb80486067e012180848048611f60121819680486021e012182d18048615ba0121803980486137e05a08087c1604021f057d0087c15ec021f09290087c28fc1649010982b3804260ad6010982b7804260ae60109832c804260aea010982b8804260ada0109827f8042609fa0109827d80426068e010980848043e0222010f859a8043e0b46010f815382d4a0103012b0040c1964010305630040c159c0103056b0040c15bc010300bf0040c1654010308a70040c15cc010305e90040c21040103058b0040c05ac0103057f0040c11bc0103057b0040c117c010306990040c297c0103057d0040c188c010305750040c15c40103056d0040c15a4010305050040c140c010305010040c04ec010301270040c0c340103049f0040c067c010301a10040c022c010301210040c1684010305910040c08c4010304db0040c1b8c0103059f0040c2b940103033f0040c0204021f09790087c00e4021f09af0087c043c1301013b8095804ee114e013b82b1804ee0ace013b82b5804ee0ade013b82b9804ee0bd2013b8420804ee0b16013b80b5804ee0d32013b82bf804ee0af6013b8311804ee0cb2013b82ba804ee0ae2013b82b6804ee0ad2013b8184804ee030e013b80c4804ee0b3e013b82a9804ee01fa013b84db804ee0b46013b8452804ee0b42013b8040804ee15720aa28095c1604025706590095c15d4025705710095c15b4025705690095c19ec025704e902d04049e0cb2012782b38049e0ad6012782b78049e017e012782ca8049e114e012782b98049e0bd2012784208049e0b16012782bf8049e0af6012783118049e0aea012782b88049e0ada0127827f8049e09fa0127827d8049e0246012781878049e0362012782d18049e135a012781968049e00fa012783778049e054e0b348091c05ac0247056f0091c15cc024705e90091c110c024706230091c1964024704ff0091c13f4024704fb0091c1bc4024706f50091c0cb4024701c10091c0a8c024702a10091c2a8c02470b350091c0474024708ad051d403060cb200c182b1803060ace00c182b5803060ade00c182ca8030614be00c182be80306024200c1856480306018206e28090c229c024305630090c159c0243056b0090c15bc024305730090c17a4024308410090c162c0243057d0090c188c024306590090c15d4024305710090c15b4024305690090c1434024305070090c0c3c024301b10090c168c024309ad0090c2b74024300730090c26fc0b41) (ReplayFast.packedGroup 3 0x30040c0004010308a70040c1104010305790040c2104010305e90040c15cc0103056f0040c15ac010305670040c268401030bf70040c297c010305810040c15fc0103057d0040c15ec010306230040c0c7c010304ff0040c13ec010304fd0040c209c0103085d0040c14340103050b0040c1254010309a30040c077401030b4b0040c0fc4010302430040c0714010304b50040c19dc010306550040c1edc0103033d0040c0acc0103042d0040c2464010301710040c041c010307e50040c051c138d000380008000e0c46000385fb8000e063e000382868000e0a1600038001802060af6008182be802060afe008182c08020614be00818453802060d320081822f8020608de008180408029e125e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8182be802060c460081818f8020609fe0081827d8020609fa008184138020610ba00818285802060a0e008184d880206010200a785868029e10a200a780e48029e0f7a00a7833b8029e07c200a7826e8029e0f6200a784398029e0aa600a7819d8029e057e00a781638029e01fa00a783888029e123200a780b88029e139e00a7809881f920103) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x81800080206114e00818220802060af60081822f802060af200818420802060bd2008182b9802060ade008182b5802060ace008184d08020617ee0081852f802060afe) (ReplayFast.packedGroup 0 0x2060006))))))
def a11 : List (Nat × Nat) := [(1,0xfe07981fc082021), (64,0x1c407f03cc1c20df0420104060021), (96,0x17443880fe079837819c0bc050027c12809104602140fe041), (135,0xe203841600af050027c11c084), (144,0xba21c407c03cc1800ae05401fc0bc041), (145,0x19741fc0f3070828012208e04602200fe0790278104076037), (147,0x2fc87101fc0f3070828013e09104602200fe041), (149,0x2e887101e60bd), (157,0x7c03cc1a20cf05c02c415c0ac0530290122030)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14982b7805260ad6014982b3805260ac601498523805260abe01498589805260e7201498317805260346014980ca80526085a014981f8805260b1a014982298052600ba06b4809fc1434027f050b009fc1a8c027f04eb009fc1534027f01d9009fc08f4027f025100624017e014e005f81968017e17ee005f80008017e0c46005f80408017e0b0e005f80d98017e0006005f82bc8017e1082005f82f48017e1056005f81ab8017e0bc6005f84148017e1336005f84648017e0b06005f81c18017e07aa005f82b98017e0ade005f82b58017e0ace005f82b18017e148e005f82af8017e1626005f818f8017e09fa005f81a58017e0a06005f815c8017e00be013f809f805260d46014982748052609da014982758052607e20149833b80526000a0149802a805260d02014980838052603fe0149836f805260666014981288052614ce01498206805260a4a014985ac805260386014982e48052613fe0149829a80526068e0294809fc017c027f0331009fc029c027f0001009fc188c027f0081009fc161c027f0003009fc15e4027f0841009fc17a4027f082b009fc0d5c027f05e3009fc2324027f0bf7009fc0c7c027f013f00a4c19dc0293010700a4404fe0c46013f82c3804fe0572013f81a0804fe065a013f80d9804fe0af2013f8420804fe0bd2013f8415804fe06ae013f82f1804fe1192013f827e804fe09f6013f818d804fe027e014b80ce8052e1592014b818b8052e03ae014b80f08052e03ca014b837a8052e13a6014b859881c3200bf0bf7002fc000400bf0623002fc020400bf0587002fc0ae400bf00a7002fc0cb400bf0003002fc232400bf0441002fc11a400bf01b3002fc15e400bf0841002fc17a400bf082b002fc0d5c00bf05e3002fc266c00bf0583002fc0e0c00bf03d5002fc15cc00bf056f002fc15ac00bf0567002fc158c00bf0a47002fc157c00bf0b13002fc0c7c00bf014b002fc054400bf0419002fc11bc00bf013f002fc2b2400bf01d7002fc2c3400bf058d002fc072400bf082d002fc0ccc00bf0255002fc042400bf03ff002fc172400bf005f00aac055402bb022900aec10f402bb0be500aec05e411f1015581f08055608de01558196805561192015582208055608d2015582bc805561082015582f48055609fe0155827d8055609fa015584138055610ba015581f8805560e46015585ed805561232015580b88055613ea05d4809fc1064027f046f009fc188c027f0587009fc0ae4027f032d009fc2324027f0441009fc11a4027f01b3009fc15e4027f0841009fc17a4027f082b009fc0d5c027f05e3009fc266c027f0583009fc22c4027f0383009fc0f54027f0573009fc15bc027f056b009fc159c027f0563009fc291c027f055f009fc2c4c027f0311009fc13f4027f040d009fc0524027f0c1b009fc04fc02ab00a100aac163402ab021d00aac086402ab022100aac0f8402ab03f100aac10f402ab0be500aac017402ab017900aac03e402ab096f00aac241402ab08af00aac033c10c501518311805460b0e0151815c80546036601518286805460a1601518351805460a9a015180ec8054610be0151811e80546049a00a280a5c2fdc0297000100a5c188c0297008100a5c161c029702b900a5c029c0297032d00a5c06cc0297000300a5c15e40297084100a5c17a40297082b00a5c0d5c029705e300a5c266c029708c900a5c160c0297038300a5c0f540297057300a5c15bc0297056b00a5c159c0297056300a5c291c0297055f00a5c2c4c0297031f00a5c14340297050b00a5c0ee40297067700a5c11e40297010700a5c10340297014900a5c1a8c02970b3300a5c00140297023d00a5c299c0297033300a5c1b7c0297032700a5c1724029701c300a5c2c340297055d00a5c080c029705f500a5c19cc029703f100a5c1bd40297006d00a5c0c240297018b00a5c247c07c101498206805260c46014982c38052605720149819680526119201498220805260af201498420805260bd2014984158052606ae014982f1805260b060149820c805260142014980848052607c20149809f805260432014981108052607e20149821e8052617ca014980bc8052617c2014984b7805261062014980698052605520552809fc1034027f0419009fc0284027f0109009fc0f84027f0623009fc161c027f02b9009fc0cb4027f01b3009fc15e4027f0841009fc17a4027f099b009fc20ac027f0583009fc0e0c027f03d5009fc15cc027f056f009fc15ac027f0567009fc158c027f0a47009fc157c027f0b13009fc0ffc027f0741009fc2614027f05c9009fc20b4027f06dd009fc0c54027f0319009fc2544027f0a15009fc0244027f0229009fc2f940ef501098196804261192010982208042608d2010982bc804261082010982f480426133601098415804260c46010982c1804260706010981ea804260ae6010982b7804260ad6010982b3804260ac601098523804260abe0109858980426045a0109810e80426044a0109821e8042617ca010981ff804261366010980bc804260b9208f88083c188c020f05870083c0ae4020f01b30083c1434020f05090083c13fc020f05030083c1acc020f0ac90083c0714020f04dd0083c0014020f079b0083c08d4020f05390083c1254020f04b30083c1e94020f0191037a4029e17ee00a780008029e0c4600a780408029e0b0e00a780d98029e06ae00a780018029e063e00a785f18029e002e06768040c000c010303d50040c15e4010308410040c17a4010305730040c15bc0103056b0040c159c010305630040c291c010300010040c2fdc0103031f0040c13fc010304fb0040c13f4010308270040c15f4010305810040c297c010309a10040c029c010309b10040c28f4010301070040c1664010300810084c0cb40213010f0084c0ffc021309cd0084c28140213007d0084c2a9c08790107818f8041e00860107801e8041e0d1e010785658292a014f05810053c15f4014f00030053c0004014f0bf70053c0c7c014f09a90053c1fe40ced) (ReplayFast.packedGroup 3 0x5f84648017e1056005f84cd8017e0bc6005f80d98017e0882005f80538017e065a005f802f8018e086e006380238018e00860063801e8018e0d1e006385328018e1496006380668018e081a0063809f8018e0832006382378018e08aa006380508018e0fca006380848018e016e0063805e8018e07c2006380a58018e02920063827b8018e09ea0063848c8018e00c603f080a5c10640297038300a5c0f540297057900a5c2104029705e900a5c15cc0297056f00a5c15ac0297056700a5c158c02970a4700a5c157c02970b1300a5c0c64029701d700a5c025c02970b0d00a5c16340297017b00a5c0174029706f500a5c068c07e1014981c18052607aa014982bc805261082014982f4805260ae6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3842e8000e0006005f82bc8017e07aa005f84208017e0bd2005f82b98017e0ade005f82b58017e0ace005f82b18017e148e005f80408017e06ae005f84588017e0b0e) (ReplayFast.packedGroup 0 0x380008000e0c46000385fb8000e063e0003827f8000e09f60003827e8000e104e))))
def a12 : List (Nat × Nat) := [(1,0x7f03cc082021), (131,0xe283e01e60e106802dc1620a004f8270132091), (132,0x7141fc0f305d02c415209103f010407c03c), (168,0x38a0f307083401780bb050027c13a091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6385fb8018e037a006380318025607d20095810c802560452009581fa80256084200958057802560b92009584ef80256177a00958211802560102009583e38025613da009585988025604ea0095813b8025603ae009582a580256099e07388040c02bc010306070040c17a40103034b0040c1404010301610040c2f74010308ed0040c053c010308dd041e4018e0006006380008018e0c460063818f8018e0b0e006381ab8018e17c6006380c88018e07b6006380de8018e0722006380248018e065a0063832c8018e0aea006382b88018e1022006382c18018e1032006382b78018e0ae6006382138018e1386006383038018e13ae006383258018e06f2006381e78018e0b3a006382b38018e0ac6006385238018e0abe006385898018e0622006385fb8018e08a6006380328018e0e720063832a8018e099e006381898018e067a006380408018e084a0063804a8018e066e006382928018e0f6e006384328018e0d42006384408018e060e006382558018e0952006380b18018e138a006383388018e00c6009980758281a0103033d0040c000c010300010040c188c0103031f0040c161c010303570040c2f8c010301910040c0f6c0103046b0040c0c240103032d0040c160c010308190040c15bc010305730040c109c010306590040c270c010306070040c275c0103064b0040c0de4010303cf0040c15d4010305710040c1674010305670040c158c01030a470040c157c01030b130040c0c44010302b50040c0acc010309ed0040c22040103017f0040c09d4010302770040c0064010309c50040c15740103054b0040c108c010301690040c281c010300e70040c03a4010307830040c111c0edd00658311801960322006581ed8019608a60065832c801960aea006582b88019610220065823880196065a0065840c8019613c2006582b7801960ae6006582f4801960b06006583148019613ae006583258019606ae006581bc80196079e006582ce801960ace006582b180196148e006582af80196162600658285801960a0e0065827d801960a020065818c8019603ae00658586801960b1a00658598801960956006582548019600ba006582a98019609f20065803280206084a0081815a802060d4e0081829e8020606a6008181a28020605c6008183ba8020608420081808c8020613be0aea8032c196400cb05750032c15c400cb08110032c017400cb04530032c11c400cb08190032c275c00cb03790032c0f3c00cb059d0032c159c00cb05630032c291c00cb055f0032c2c4c00cb05090032c04d400cb00630032c026c00cb005f0032c1a7400cb04030032c0ccc14e90063809a8018e08a60063832c8018e1032006384f08018e0b06006382b78018e0ae6006382f48018e0a12006382828018e0a06006382808018e11a6006384c08018e1282006384448018e0132006382018018e14ea00638199823aa0093031f0024c0004009306230024c161c009303570024c2f8c0093032d0024c1964009305750024c15c4009300030024c204400930bf70024c06cc0093064b0024c178c009308190024c2784009309d70024c160c009303790024c0f3c0093059d0024c159c009305630024c291c0093055f0024c2c4c0093056f0024c15cc009305e90024c109c0093050d0024c14240093034b0024c1404009304cb0024c0cc4009304f70024c13d4009304250024c0fa4009301350024c012400c703910031c019400c703db0031c114c00c700630040c075c010301e10040c2c34010306f50040c12ac010304a90040c05fc01030aaf0040c154c010304030040c017c010308890040c234c10790065827a80196065a006583118019610320065811680196043a006580c880196172e03f48031c188c00c703910031c13d400c703e90031c13dc00c704250031c0cc400c704d30031c161c00c703570031c2f8c00c7032d0031c196400c705750031c15c400c708110031c160c00c708190031c15bc00c705730031c270c00c706070031c06cc00c7064b0031c178c00c709e10031c17a400c703110031c141400c705030031c140400c704530031c018c00cb08d30032c260400cb00810032c1bd400cb07450032c025400cb03370032c0ac400cb08650032c220400cb00d10032c058c00c900958311802560b0e009580d9802560cb20095827f8025609fa0095827d8025613da0095837f8025616620095815c8025615920c1a8040c188c010304f50040c0fa4010304f70040c1094010303310040c0c34010301a50040c263c08350065832c8019609fe0065827d80196067a0065837f80196140e0065819b8019601d2006584a08219200c704530031c196400c705750031c15c400c706230031c204400c701350031c161c00c703570031c2f8c00c7032d0031c160c00c708190031c15bc00c705730031c270c00c706070031c06cc00c709d70031c0de400c703cf0031c167400c705670031c158c00c70a470031c157c00c70b130031c0c4400c700eb0031c050c00c7005f0031c100c00c70ac90031c0ae400c708810031c058c00c709c50031c21ec00c70a070031c106c00c7033d0031c06940e89005f804d8017e00ca005f80568017e08aa005f84a78017e012a005f84058017e089206708024c000c009300010024c188c009304f50024c0fa4009304f70024c1094009303310024c134c009304cb0024c0c7c009305870024c0d5c00930be30024c0cb40093031b0024c1964009305750024c15c4009308110024c160c009308190024c15bc009305730024c109c009309c30024c181c009309e10024c17a4009306290024c2fdc009301b30024c192c009305e30024c275c009303110024c0c74009305050024c0c5c00930b890024c1e0400930b0d0024c012400bf030b002fc065400bf01d7002fc2e6c00bf0b17002fc1d1400bf0337002fc2d6400bf03db002fc0ac400bf0779002fc1ca400bf0453002fc220400bf0327002fc1e8c00bf0211002fc058c00bf0773002fc211400bf014d002fc156c0805) (ReplayFast.packedGroup 3 0x9982b7802660ae6009982f4802660b06009983148026613ae009983258026606f2009981e7802660aea009982b8802660b3a009982b3802660ac600998523802660abe00998589802660442009981168026607ea009981ed80266015e009982e48026608a6096a804ac0fa4012b0421004ac17c4012b0105004ac0d4c012b06fb004ac04640eb1006380248018e063e006380008018e0c46006382c38018e06ae006385f18018e065a0063832c8018e0aea006382b88018e0006006384088018e1032006384e18018e13c2006384eb8018e0c96006382c18018e06f2006381e78018e0b3a006382b38018e0ac6006385238018e0abe006385898018e0ade006382b98018e0bd2006384208018e084e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x379004ac0f3c012b0575004ac15c4012b059d004ac159c012b0563004ac291c012b055f004ac2c4c012b030d004ac0694012b01a3004ac0654012b041b004ac0fa4012b058d004ac0174012b0099004ac1084012b0105004ac1bec012b0119004ac1794012b09df004ac0584012b0095021240266065a0099832c802660c460099840c8026613c2) (ReplayFast.packedGroup 1 0x4ac0cb4012b0659004ac188c012b0819004ac2784012b056f004ac15cc012b05e9004ac160c012b0629004ac275c012b064b004ac0d5c012b))))
def a13 : List (Nat × Nat) := [(36,0x7141fc0f305e82e813a021), (47,0xaa81c509682e80fe07a01e00ec06e0300148090032004), (49,0xe283f81e60ba04e8260112021), (50,0x38a0f305e02e816209f04e826c12208903f810005a019), (64,0xd5e0fe07981fc0fa07103201500a004f01d80c005e00e), (74,0x38a0f305e02c413a09104681fc08003b), (76,0x38a0f307882c412207f02000ec05a00c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc70026c0284009b08810026c0084009b09c50026c029c009b04230026c02bc009b02210026c013401cf05af0073c1e9401cf04610073c074401cf02350201402be0aa600af81ed802be0a0600af8280802be084200af8368802be01f600af80b6802be0a9600af819d82652014f00df0053c11b4014f01690053c29fc0eed00a1831180286032200a181ed80286065a00a181d5802860b0e00a183258028606ae00a182f1802860b0600a181bc80286103200a185dd80286084600a180838028608da00a1820180286009a00a1805680286177a04208031c017400c700490031c2fdc00c700010031c188c00c705870031c06cc00c700030031c192c00c703570031c178c00c706590031c15d400c705710031c167400c705670031c158c00c7031f0031c13fc00c70b2f0031c107c00c702b90031c018c014306f50050c06440143009b0050c1a84014305250050c09d401430a370050c2fe40c2d009b824a8026e0952009b83cd81b7a00c706230031c161c00c702b90031c06cc00c703570031c178c00c704fd0031c13ec00c701ab0031c06f400c707250031c020400c708310031c0abc00c705250031c1f3c0e19005d8196801760cb2005d82ba801760ae2005d8001801760002005d8311801761022005d8024801760756005d82398017617ee005d82c3801760366005d83258017606ae005d82f1801760b3a005d82b3801760ac6005d821380176063e005d827e8017600c6005d8186801760356005d80de8017607d2005d804c8017600ba009b85978026e083e009b815c8026e0102009b813f8026e04fa009b832b814ba0103066d0040c2d5c010304b30564401760c46005d82108017607d2005d832c801760aea005d82b8801761022005d82c18017606f2005d840c80176084e005d802e802060836008184f680206020a008180408026e0846009b85de8026e0666009b80568026e0f7604028040c1964010306230040c160c010308190040c1084010309df0040c0fa4010304270040c27840103056f0040c15cc010305e90040c18a4010305870040c192c010303570040c178c010305090040c141c01030b7d0040c1394010302ad0040c1c64010303db0040c0d4c1419005d832c801760aea005d82b8801760c46005d8408801760b06005d840c801760ade005d82b9801761386005d83038017613c2005d82f4801760c52005d82c3801760366005d84eb801760c96005d81ab8017606f2005d81e7801760b3a005d82b3801760ac6005d8523801760abe005d8589801760a4a005d80cb8017604fe005d813e801760a8a005d8586801760b1a005d829e801760386005d802e80206084a0081837080206026a008180b0802060206008181998020611be07648031c0cb400c700030031c000400c706230031c012400c703ab0031c196400c705750031c15c400c708110031c109c00c708190031c278400c7056f0031c15cc00c705e90031c160c00c706290031c2fdc00c705870031c06cc00c7064b0031c0d5c00c705e30031c275c00c703790031c0f3c00c7059d0031c159c00c705630031c291c00c7055f0031c2c4c00c7031f0031c141400c706f50031c018c01030b9b0040c05ec01030b590040c2c3401030081004dc088401370229004dc0134013703f5004dc1e8c01370457004dc02bc013705c9004dc1ca401370319016540206031a008182a9802060c46008182c18020610320081832c8020613ae008183258020606f2008181e7802060aea008182b8802060b3a008182b3802060ac600818523802060abe008185898020602f6008182ae80206018e008180c88020607b60081818480206065a008182138020613c2008182b7802060ae6008182f4802060c52008182c38020606ae008182f180206062200818281802060a0200818210802060da2008184ef8020601f6008180408026e1102009b80b68026e132a009b819d8026e01be009b82118026e09ca054a8040c140c010304fd0040c05ec0103018d0040c14d4010301910040c06cc010305050040c1404010302b90040c0a54010307350040c084c010302190040c20b40103079d0040c072c010301cf02e04018e0006006380008018e0c46006380c88018e07b6006380248018e07560063832c8018e0aea006382b88018e1022006382c18018e0b0e006382ce8018e0ace006382b18018e1032006382138018e17ee0063818f8018e0722006385978018e08d60063820f8018e0572006380268018e0842006384ef8018a009b06230026c0644009b03db0026c0c24009b032d0026c1964009b08190026c2784009b056f0026c15cc009b05e90026c160c009b06290026c275c009b064b0026c0de4009b03cf0026c15d4009b05710026c1674009b05670026c158c009b0a470026c157c009b0b130026c0884009b02290026c0fd4009b08710026c0fa4009b00af0026c1724009b07550026c0264009b04530026c01b4009b00070026c1dbc009b004d03384018e0c46006380c88018e07b6006381968018e0b0e006383258018e06ae006382f18018e10320063832c8018e1386006384f08018e13ae006382c18018e06f2006381e78018e0aea006382b88018e0b3a006382b38018e0ac6006385238018e0abe006385898018e0ade006382b98018e084e006382108018e00c6008181f4802060432008181fa80206015e008182e480206177a008180408026e0846009b82128026e0f9e009b84188026e055e009b813a827b200c704210031c0e4400c706590031c206400c709e10031c15bc00c705730031c17a400c705830031c18a400c703570031c13f400c704fb0031c0ca400c70063004dc1094013705f1004dc20c4013702f5004dc09d40e19006382398018e026a006380b08018e12ee0063850882192009306590024c15d4009305710024c000c009300010024c188c009308110024c2fdc009305870024c06cc0093064b0024c0d5c009305e30024c109c0093031f0024c2f8c009300490031c025400c706f50031c2d1c00c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa18384802860dce00a1818680286035600a180e280286038600a181f480286080600a1858680286013200a180568028616d600a182108028613da00a185de80286055a04228026c018c009b005d0026c134c009b04cb0026c0cb4009b00030026c0004009b06230026c0124009b03ab0026c1964009b05750026c15c4009b08110026c160c009b08190026c15bc009b05730026c109c009b09c30026c181c009b09e10026c17a4009b06290026c275c009b064b0026c0de4009b03cf0026c1674009b05670026c158c009b0a470026c157c009b0b130026c0c44009b0bf70026c0c7c009b050d0026c1424009b05030026c0c24009b01910026c0634009b017b0026c0f6c009b05530026c1574009b) (ReplayFast.packedGroup 2 0x1360cb2004d82ba801360ae2004d8001801360002004d8311801361022004d85fb801360b0e004d80d9801360c96004d81ab801360bc6004d82c18013606f2004d840c80136084e004d818f80136065a004d802e801360996004d82698013600c6004d8026802860dea))))
def a14 : List (Nat × Nat) := [(36,0x38a0fe07982e813a021), (38,0x38a0fe07982e8162021), (64,0xde06b03401980a004f82701300910470234110084), (77,0xde06d02e814009f04e0238112087)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f70002c1bd4000b032d0002c0c34000b01ab0002c0fa4000b00050029c290400a70b0d0029c157400a705f50029c2dac00a704b50029c0cc400a704ed0029c275400a704250029c0ccc00a702510029c093400a7087f0029c0fd400a704030029c172400a70053002dc240c00b7088b002dc01bc00b70091002dc016c00c7076d0031c260400c7045d0031c116c152100058027800160092000583518001600020005831180016000600058213800160cb20005840c8001613c2000582b7800160ae6000582f4800160b06000583148001617ee000582c3800160366000583258001606ae000582f18001613ae000581bc80016079e000582ba800160ae2000582ce800160ace000582b180016148e000582af8001616260005818880016063e00058286800160a160005818380016092a000583388001600c6000580e18001603920005820180016000a00a180508028e110200a385978028e09d600a382a68028e047a00a3829b8028e03e200a28050c188c014305e30050c06cc014306f70050c1bd4014301ab0050c0fa40143030d0050c14340143050b0050c0ae4014306dd0050c0ccc014302510050c0fd4014305f90050c01640143023d0050c0cc4014304eb0050c13b4014309c10050c19b4014303db0050c09f40143022d02974001617ee000580318001603860005824a80016000200058311800160b0e000580d9800160006000583258001606ae000582f180016063e00058027800160dea00058024800160cb2000582ba800160ae2000582ce800160ace000582b18001603b2000580f580016165e0005833680016083e0005813e800160f9e00048031c125400c700010031c0c7c00c706230031c161c00c700030031c192c00c703570031c178c00c70bf70031c06cc00c7004f0031c1bdc00c706f50031c06ac00c700490031c160c00c706590031c15d400c705710031c167400c705670031c158c00c703110031c142c00c7005d0031c220400c700630050c0764014301df0050c2cbc0143066d0050c1b8c01430b070050c14940143028b0050c14c4014306d90050c1394014307090050c134c014306a50050c083c0bcd006380018018e0002006381888018e063e006385fb8018e0c46006382c38018e00920063802e8018e11020063824a8018e0c96006381ab8018e0bc6006380d98018e009e0063837b8018e0dea006380d58018e0d46006382c18018e0cb2006382ba8018e0ae2006382ce8018e0ace006382b18018e0a1a006382858018e0a060063836f8018e0dc2006381458018e04a2006381268018e0db2006382fc8018e0f4e0063811e8018e03f6006382698018e09d60063838482cba009f00490027c1a8c009f00010027c188c009f05830027c000c009f08190027c15bc009f05730027c109c009f06590027c270c009f06070027c2784009f064b0027c161c009f03570027c15d4009f05710027c1674009f05670027c158c009f03110027c2fdc009f031f0027c13ec009f05010027c018c009f01bd0027c013c0143017b0050c12a40143017f0050c0e440143005d0050c13e4014308810050c271401430b2f0050c13ac0143054d0050c0764014306550050c24c4014303330050c0cf4014304250050c058c01430bdd0050c055c140d004f80018013e0002004f83118013e00c6004f80c88013e07b6004f80de8013e065a004f81848013e0092004f85fb8013e0b0e004f80d98013e1032004f832c8013e13ae004f83258013e0b06004f81bc8013e079e004f82ba8013e0ae2004f82ce8013e0ace004f82b18013e148e004f82af8013e1626004f818f8013e1482004f85868013e0aba004f8027802860dbe00a1837080286050a00a181998028604a200a1812680286161600a183948028607ea00a182018028607d200a18193802860b9200a183398028600da091e8027c0004009f06230027c000c009f064b0027c2c34009f00490027c2fdc009f0a410027c018c009f01910027c0f6c009f01bd0027c0cb4009f06a30027c160c009f08190027c15bc009f05730027c109c009f06590027c270c009f06070027c2784009f05e90027c18a4009f05870027c06cc009f09d70027c0de4009f03cf0027c15d4009f05710027c1674009f05670027c158c009f0a470027c157c009f0b130027c0c44009f031f0027c1434009f050b0027c0d2c009f03150027c0284009f08810027c013c014f02850053c07c4014f07290053c1534014f023f0053c196c014f02050053c2cbc014f04cb0053c13b4014f03e90053c1c8c014f03f50053c0714014f01d10053c1094014f05af0053c1724014f0a210053c2f140845004f83118013e06f2004f81e78013e0cb2004f82ba8013e0ae2004f82ce8013e0ace004f82b18013e148e004f82af8013e1626004f82ae8013e1482004f81848013e09fa004f85648013e0dba004f82018013e009a004f81998013e04a2004f80278029e031a00a781fa8029e0aa600a782e48029e018e00a783ec81dea014303150050c2904014301b30050c188c014306590050c15d4014305710050c1674014304fd0050c0ae401430ac90050c1b740143004d0050c0944014301cb0050c074401430bbb0050c2aac014304230050c0d4c13d5006380248018e17ee006380008018e0c46006382c38018e0366006380018018e0c96006381ab8018e0cb2006382ba8018e0ae2006382ce8018e0ace006382b18018e10320063818f8018e09fa006385bc8018e17c6006385978018e083e0063815c8018e00ba006382548018e14820063856481e6200bb02b9002ec06cc00bb06df002ec077c1059004d8520801360f3206de8024c2fdc009300010024c188c009305870024c06cc009300030024c192c009303570024c178c009306590024c15d4009305710024c1674009305670024c158c009308190024c0c7c009304ff0024c13f4009300490026c013400bb0b79002ec2e0400bb0b2f002ec107c00bb02b9002ec026c00bb0b0d002ec1f2400bb06df002ec2b240f31) (ReplayFast.packedGroup 3 0x49840c801260ade004982b9801260bd2004981a5801260a02004984d180126096a004984ce8012607d200498378801260dea004981fa80126065a0049819c80126038200498451801260842004980858012611c6004980b38012602b200498515801260eb200498080820f2000b00010002c188c000b00030002c0de4000b03cf0002c1964000b05750002c15c4000b059d0002c159c000b05630002c291c000b055f0002c2c4c000b08190002c15bc000b05730002c17a4000b04270002c2fdc000b031f0002c142c000b05050002c0d2c000b05030002c1404000b03570002c161c000b05830002c192c000b09d70002c2784000b05e30002c06cc000b06290002c0124000b06a30002c013c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4982ba801260ae2004982ce801260ace004984d0801260a1a00498285801260b020049812180126064e004982bd80126114e004982118012608ca004982bf80126015a) (ReplayFast.packedGroup 0 0x49852f801260dc20049818a801260afa0049856480126067e00498311801260cb2))))
def a15 : List (Nat × Nat) := [(2,0xe283f81e6021), (36,0x7101e60a004f826812208e04582200fe040), (38,0x1bc0d605d82d814009f04c023810c084), (46,0x38419e0bb050027c12c091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa10051c0d140147095f02124001e0c46000781fa8001e0222000782bf8001e08e6000782bd8001e114e000782118001e08ca000780568001e1032000782b78001e0ae6000782f48001e06f2000781e78001e0cb2000782ba8001e0ae2000782ce8001e0696000781968001e1762000781f48001e10e2000780278001e1086000784e08001e0b8a0007807a8001e01e2000780368001e113a000780038028e027a05a88050c00040143031f0050c2fdc014300050050c15f4014305810050c297c014300490050c06bc014304910050c28f4014306230050c000c014304270050c15ec0143057f0050c1ef4014303db0050c229c014304230050c0244014303f50050c2554014304210050c018c014306590050c15d4014305710050c1674014308770050c0724014306e10050c0764014303ab0050c11cc014301250050c02b4014308190050c15bc014305730050c17a4014305670050c158c014303110050c02fc014308810050c2cbc014301690050c2ea40143017b0050c0cb401430bb10050c1bd4014309570050c0fa4014308710050c0c34014305f704e040246000a009182bf802460b02009185fb8024614be0091818f8024600020091802480246035e009182be80246039200918370802460476009180ec8024609220091851e80246114e00918311802460cb2009182ba802460ae200918001802460b3a009182b3802460ac600918286802460a0a0091827e802460a0600918494802460442009180fa802461472009183428024609ba0091829580246165e0091805f8107a009300050024c15ec009300030024c0004009306230024c229c009304230024c1194009306590024c15d4009305710024c1674009305670024c268400930bf70024c297c009305810024c15fc0093057d0024c20640093056f0024c15cc009305e90024c110c009305630024c109c0093031f0024c1414009305030024c0124012303190048c0764012301dd0048c29040123023b0048c0eac012309a90048c11cc012303910048c2cbc0123044d0048c107c012300bf0048c1074012300770048c0cb40123008f0048c0fd4012301b10048c22940123021d0048c0884012303e90048c0f6c012304210048c19440123052b0048c2ebc012306530048c114c012308ad0048c1a14012303390048c0c8c1561008f81968023e060a008f82bd8023e0c46008f84538023e0846008f82328023e0afe008f80568023e06f2008f81e78023e0cb2008f82ba8023e0ae2008f82ce8023e0ace008f82b18023e148e008f82af8023e1626008f840c8023e0ade008f82b98023e0222008f84c98023e1356008f80a78023e00da008f804e8023e025e008f85418023e011a008f82108023e02ce008f84718023e0c0e008f806e8298a011b032d0046c1194011b06230046c2064011b056f0046c15cc011b05e90046c1414011b05030046c1404011b02290046c08b4011b03e90046c0f6c011b0a9f0046c114c011b09fd04c0401de0c460077820e801de060a00778211801de084e00778056801de06f2007781e7801de0cb2007782ba801de0ae2007782ce801de0ace007782b1801de148e007782af801de16260077803b80236011a008f81fa8023e0222008f84c98023e011e0091815380246169a009183778024607d20091843880246061a009180458024613820091826d80f6a011f06230047c1404011f00850047c136c011f04c70047c022c011f0a350047c0a8c0ddd008d8282802360a06008d80d8802360d12008d801b80236054e052a803bc119400ef0623003bc2cc400ef0187003bc126c00ef0497003bc014c00ef0553003bc0f6c00ef0997003bc08bc00ef00fd003bc0fa400ef004f003bc0fd400ef01b1037e4013e00e2097e8024c00140093057b0024c000c009300010024c188c009308a70024c108c009304650024c109c009301250024c15fc009304550024c02b4009306590024c15d4009305710024c1674009305670024c268400930bf70024c297c009305810024c15f40093031f0024c14340093050b0024c090c009300490027c0c24009f004f003bc2b2400ef06e1003bc0c5400ef0231003bc071400ef0391003bc014c00ef0b0d003bc268c00ef04b5003bc267400ef03e9003bc0fd400ef008d003bc064400ef018f003bc1bcc00ef0553003bc0ce400ef0063003bc108400ef0167003bc01dc011f010b0047c1f84011f00f70047c04cc0eb5008d81fa802360cb2008d82ba802360ae2008d82ce8023607b6008d843b80236123e008d80478023200c704ff0031c13f400c702a70031c0a740cb9005b8038826e200a7050d0029c141c00a704990029c126c09ad004f82bd8013e0c46004f84538013e0846004f82328013e0afe004f80568013e0b02004f82be8013e061e004f83008013e0362004f80dc8013e0376004f83028013e1352004f80c38013e0312004f85908013e0722004f80428013e0aa6004f81a28013e059a004f80708013e12be04248024c0004009306230024c1964009305750024c15c4009300030024c1674009305670024c0014009309a10024c14340093050b0024c2fdc00930a5f0024c1604009302430024c15fc009304270024c15ec009300ad0024c229c0093057d0024c158c0093031f0024c0124009f030f0027c1804009f01b10027c1814009f09a90027c1fe4009f04c90027c2cbc009f041f0027c013c00a70b2d0029c2d3400a7022900424013e0c46004f81538013e0546004f80428013e0a82004f826d82c72009300030024c0004009306230024c0014009308a70024c108c009306590024c15d4009305710024c1674009305670024c268400930bf70024c297c009305810024c15fc0093057d0024c15ec009305630024c109c0093031f0024c142c009305070024c2b24009306e10024c08c4009301c50024c0124009f0b0d0027c1fe4009f008b0027c2cbc009f06f50027c107c009f00bf0027c0b04009f02a10027c0b24009f041d0027c106c009f07110027c18c40849) (ReplayFast.packedGroup 3 0x3819c8000e061a000381528000e0626000383be8000e08420003808a8000e01f20003803d8000e021a051c8000c0c7c000306590000c15d4000305710000c13fc000304fd0000c2fdc000300010001c188c000700030002c109c000b059d0002c0014000f057b0003c15f4000f057f0003c1604000f0a5f0003c229c000f04230003c1194000f00490003c1244000f03070003c1254000f01af0003c0724000f07bd0003c28f4000f06e10003c0f6c000f03190003c0764000f03ab0003c0244000f03f50003c21dc000f09550003c1084000f00630003c0284000f041d0003c1974000f060d0003c001c014706f70051c2cc40147017b0051c154c014706150051c0e44014700e10051c1f440147))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x382b88000e0b3a000382b38000e0ac6000380008000e14ba000382c08000e0afe000382be8000e063e000382488000e035e000380e48000e0f7a0003851e8000e0dc2000381ed8000e05760003818c8000e03b2000384408000e0756000385978000e0042000382398000e02f6000385838000e09ba0003837b8000e0de2000382988000e0e12) (ReplayFast.packedGroup 0 0xe114e000382118000e06220003820e8000e0c860003832c8000e0aea))))
def a16 : List (Nat × Nat) := [(0,0x3f81e6021), (1,0x3880f30670300160091043810005e021), (39,0x7f034013c07603801b80bc05a029), (41,0xf305e02e0112085), (45,0x1f00ec06e02f01680a401c008), (59,0x7f03e01e60e106702f81780bb05b82c01540a004f824411408502000f0076037), (70,0x2500f307882c4122079035010006e02f), (71,0xe203cc16209104281fc09e04001e00bc034019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x425000ac18e4002b0347000ac1b0c002b0421000ac0bc4002b0423000ac0adc002b0353000ac0fd4002b0659000ac15d4002b0571000ac1674002b0567000ac2684002b0563000ac1604002b057f000ac15ec002b031f000ac1434002b050b000ac1424002b04fd000ac0f04002b0bd5000ac1934002b00150034c294400d3029b0034c01a400e302430038c0c6400e301db0038c01c400f70b15003dc2c3400f7007b0048c068c012306f50048c2954012304ab0048c12b4012302370048c2acc012304cf0455401ee091e007b82bd801ee0afe007b81fa801ee0156007b840c801ee0ade007b82b9801ee0bd2007b832c801ee0aea007b82b8801ee0b3a007b822a801ee0696007b8280801ee07d2007b8438801ee11b6007b8081801ee11de007b841e801ee026e09688038c109400e3048f0038c108400e3057b0038c15fc00e300ab0038c0de400e303cf0038c196400e305750038c15c400e3059d0038c159c00e305630038c291c00e3055f0038c2c4c00e309a10038c160400e3057d0038c0c1400e304c30038c267c00e30bed0038c1aa400e308ab0038c0f6c00e3087f0038c03e412010069814d801a607ea00698055801a600d200718249801c617da05f88034c0c9c00d303470034c108400d303f50034c196400d305750034c15c400d3059d0034c2c5400d300690038c0c2400e3006b0038c0f6c00e308770038c03e400e308790038c01b40e0d006b80c8801ae02fa006b847382c3200d30b050034c1bdc00d306f50034c089416010025801080096083e00258001800960cb2002582ba800960ae2002582ce800960ace002582b180096063e002581d58009600d2002585168009607220025852880096004a006b805f817fa00d3057f0034c000400d30a5d0034c15f400d304fb0034c140400d300030034c2c6c00d300210034c107c00d302ef0034c109400d304750034c18e400d302b70034c1b0c00d307950034c15ec00d303f50034c02ac00d306590034c15d400d305710034c167400d305670034c268400d305810034c0c7c00d3050d0034c142c00d3092b0034c2e9c00d3029b0034c2eac00d30bad0034c2c5400d300230034c090c00d300690035c2c1400d706f50035c08941601006980c8801a602f600698391801a60cb60b0c8011c13f4004705030011c153c004704bd0011c1254004704b30011c0a4c004706f50011c06340a6900218001800860cb2002182ba800860ae2002182ce800860ace002182b1800860b02002182be8008600020021818f800860042002381d58008e165e0023801d8008e0052002385288008e0bfe0023815e8008e135200238522821f2004300030010c1964004305750010c15c40043059d0010c159c004305630010c16040043057d0010c00040043031f0010c006400430a510010c0084004703910011c00b4004705ff0011c0af4004701d90011c06cc15910021832c800860aea002182b8800860b3a002182b3800860ac60021800c8008614a2002182bd800860afe002181fa800860156002181bc80086079e00218523800860abe00218589800861342002182c0800860afa0021818f800861596002184378008617d60021859e80086168a0021826e80086097e002181e0800860936002182638008607d20021843880086060a0021818c800860e1200218354800860046002181ed8008610ee0021818a800860ec6002180388008600d60756800cc196400330575000cc15c40033059d000cc159c003309a1000cc158c0033031f000cc010400330031000cc0e4400330acb02ff4000e0cb2000382ba8000e0ae2000382ce8000e0ace000384d08000e00020003852e8000e063e000383218000e000a0003800180066083e001984888006600820019801d8006607220019856580eaa000700010001c2974000706430001c00140007041d0001c15ec0007057f0001c0fd4000700ab0001c1964000705750001c15c40007059d0001c159c000705630001c16040007057d0001c0c7c000703110001c229c000704230001c220400070003000cc0cb4003300190010c1244004301af0010c0724004307bd0010c28f4004306e10010c0f6c004308770010c0cfc004303190010c0764004303ab0010c2cbc004304730010c008400d3017b0034c137400d308730034c1c2400d3033b0034c0c4c00d300630034c108400d302290034c070400d303e90034c1bd400d308430034c0c3400d3006903be4018e01f20063806b8018e02ee0063828f8018e023e0aec800cc0fd400330311000cc000400330a5d000cc190c00330005000cc220400330003000cc0cb40033041d000cc196400330575000cc15c40033059d000cc159c003309a1000cc158c00330581000cc15f40033057b000cc0c7c0033050d000cc142c00330007000cc0e4400330b2f000cc006400c707f90031c076400c7078b0031c24cc00c706010031c28f400c70b4b0031c2c3400c702430031c0cf400c703e90031c0cfc00c702310031c08cc00c7030b0031c12d400c707b90031c135400c700490031c064400c706670031c08b400c705d30031c1bd400c705330031c108400c703430031c0ce400c703530031c147c00c7011f03bb401260af6004982bf8012607ea004980558012606f2004981e7801260cb2004982ba801260ae2004982ce801260ace004982b180126148e004982af801261626004981ed8012610ee0049844280126123e004980368210a000708a70001c190c000706590001c15d4000705710001c1674000705670001c2684000705630001c000400070a5d0001c16040007057d0001c15ec0007031f0001c14340007050b0001c140c000705010001c000c009300070024c2cbc009307f90024c0764009306010024c2d2c00930b0d0024c090c009302310024c08cc009304b50024c239c009307b90024c1bc40093061b0024c1354009306a10024c1b5c009306d50024c0b94009302dd02994001e0afa000784d48001e038a0b4a8002c0aec000b06390002c16ec0c1d) (ReplayFast.packedGroup 3 0x1582c0800560afe001582be800560af60015818f800560c86001581e08005605ae0015831c80056083e0015801480056006200158016800560756001585288005607220015859e80056168a001580da8005609ba0015825f80056030a0015811d800560d0a0015811981c22000706590001c15d4000705710001c1674000705670001c2684000700010001c2974000705810001c15f40007031f0001c13ec000705010001c000c002b0b1b000ac0084002b041f000ac0094002b0069000ac005400e304dd04ad401a60a1a00698285801a603b2006986098090a002b0391000ac0094002b0001000ac2974002b057d000ac13ec002b0501000ac000c002b0b1b000ac0084002b041f000ac0bbc002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x198286800660a1600198284800660032002181d580086165e0021801d8008609ba002180e28008614a20021811b8008603ea0006800cc005400330003000cc000400330a5d000cc196400330575000cc15c40033092f000cc0064122100158001800560cb2001582ba800560ae2001582ce800560ace001584d0800560ac6001580008005614ba) (ReplayFast.packedGroup 1 0x66002a00198001800660cb2001982ba800660ae2001982ce800660ace001984d0800660ac6001980008006614ba001982be80066063e))))
def a17 : List (Nat × Nat) := [(1,0x3880f306002b8080021), (2,0x3fc1e60e106702f815c09f), (3,0xe203e81780a004f8264122086), (10,0x3880f30600278080021), (12,0x3880f30600184080021), (17,0x7983781a00cf050027813809b04c824411c04e), (36,0x7101e60c005702a009e04001800b403200a), (49,0xf207103081780b004f01800bc05201d), (52,0x1e60e106782f81780bb05b828013e09d), (53,0x1e60d005f02f01760a90500244112084)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f10016c1a64005b057f0016c11bc005b00290016c1f04005b00b30016c02e4005b07950016c183c005b06870016c0cfc005b00050016c1604005b057d0016c0c7c005b050d0016c142c005b05090016c19e4005b001d0016c224c005b08a70016c1374005b01c50016c1cf4005b02370016c13b4005b03230016c001c005b08430016c1ef4005b08730016c0f5c005b03a30016c0fb4005b03ef0016c0fac005b033b0031400a600020029852e800a60f2a00298002800a60f8a002981a9800a60afe00298001800a608de002982bd800a608be0029834c800a60fe2002982c0800a60afa0029818f800a60a160029827f800a609f6002984d1800a609d20029800a800a60cf20029800e800a6112600298453800a6135200298003800a60fba0029839e800a61362002980bd800a610e600298448800a6160a00298298800a601660029814f800a6023a00298381800a60cd6002981a2800a60052002d8219800b607ba002d849c810c20053003d0014c149c0765001582c08005609d2001580018005600020015852e80056063e0015856580056126608c08001c000400070a5d0001c16040007057d0001c15ec0007031f0001c14340007050b0001c141c000704fd0001c13ec00070003000ac2a6c002b0abb000ac2b8c002b0529000ac139c002b0643000ac00540053060f0014c1a1c005300290016c0c04005b01d90016c090c005b002d0018c2c34006305f90018c072400630b3f0018c081c0a45002d82c0800b60006002d8273800b60a1a002d8285800b60002002d852e800b615c6002d82be800b60af6002d8294800b60c86002d8014800b603b2002d8121800b6063e002d8565800b61536002d800a800b60c1e002d8343800b6067e002d855d800b6065a002d84f8800b605e6002d81a9800b61436002d84dd800b60c46002d832c800b60aea002d82b8800b60ada002d82b4800b60aca002d84d1800b6096a002d832a800b6067a002d8016800c60062003581b5800d606de003581b6800d606c200358487800d6091e0a128018c0c7c006300010018c000c006309bb0018c15f400630a1b0018c2a6c00630ae30018c27c4006303530018c2aec0063032d0018c00540063002d0018c1604006304e70018c15ec006305290018c190c006300290018c2b2c0063057f0018c01040063038b0018c0e74006303990018c0e24006300ab0517400b60afe002d82bd800b61102002d81f5800b6086a002d8218800b607ee002d8055828ba005300010014c000c00530ae30014c15f40053057b0014c14a4005306430014c0c7c005309bb0014c188c005300210014c0714005305070014c0c7c005300010014c000c00530ae30014c15f40053057b0014c14a4005306430014c188c005309bb0014c0084005300db0014c297400530a9b0014c00540053060f0014c1a1c0053033f0014c2aec0053032d0014c27c4005302f30014c0d4c005305810014c139c005304d90014c286c0053050d0014c142c005305090014c08dc00530b4b0014c1ef4005304ab0014c1d340053033b0014c00a4005b08810016c10cc005b03dd0016c10d4005b04310016c0fdc005b00d90016c1194005b048f0016c0434150d0029832c800a60aea002982b8800a60ada002982b4800a60aca00298008800a6122a002981b5800a606da002981af800a600c603628008c00ec002300110014c176c005303a50014c0edc005303b30014c0e84005304650014c123c0053010d0543400860cb2002182ba800860ae2002182b6800860ad2002182b280086004200298547800a606b60029802080e12002b0001000ac000c002b0ae3000ac15f4002b057b000ac14a4002b0643000ac0c7c002b0abb000ac0cb4002b09f1000ac0bcc002b0353000ac1604002b04e7000ac1364002b0a9b000ac26ec002b0623000ac2974002b0659000ac15d4002b0571000ac15b4002b0569000ac1594002b050d000ac142c002b0509000ac141c002b0af3000ac086c002b00150014c00a4005b02370016c07d4005b0b4b0016c036c005b00210016c2cbc005b0a8f0016c167c005b0ae50016c0ed4005b035b0016c0ecc005b03850016c03e415790029818f800a600020029852e800a6000600298571800a60afa002982bd800a60a5200298321800a6002a0029855d800a604360029826c800a615e60029818e800a6065a002984f8800a605e6002981a9800a61536002984dd800a60c460029832c800a60aea002982b8800a60ada002982b4800a60aca002980e2800a6004200298597800a6151e002982cf800a6076a00298529800a606b6002981d9800a615ca0029807c82af2004308810010c0e5c0043003501d8400660b02001982be800660a0e0019827d800660a02001983cb800660f3a0522800ac1604002b04e7000ac15f4002b050b000ac141c002b0301000ac0764002b0b27000ac2674002b06e1000ac07241619000380008000e14ba000382be8000e0af60003818f8000e0cb2000382ba8000e0ae2000382868000e0a16000382838000e0b3a000382b38000e13420003800180056002a0019800c80086083e0021815d80086004200298497800a6003e0029842d800a6098600298118800a600f204d68010c0c7c0043057d0010c000400430a5d0010c000c004300150010c00640043041f0010c0aec004306390010c00940043050b0010c1424004306e50010c0bbc004304250010c0bc4004304230010c16ec004304210010c150c0043041d0010c1964004305750010c15c40043059d0010c159c004305630010c0eac00430a2d0010c008414a100258286800960a120025826e80096038a0025811b80096042e06e28010c123c0043057f0010c11d4004306590010c15d4004305710010c1674004305670010c2684004305810010c15f40043057b0010c06c4004308a50010c2b24004306e30010c28f4004303e90010c08ec004301c50010c08cc0043068b0010c0e44004306fd0010c0f6c0043044d0010c0cb4004304530010c1a5c1515) (ReplayFast.packedGroup 3 0x2d8249800b6147a002d815e800b60576002d81ca800b60086042e8014c000400530a5d0014c1f14005303530014c15fc005300030014c11bc0053057b0014c117c005306990014c1fc4005305810014c0c7c005307950014c0014005300290016c1f04005b00b30016c0474005b002d0018c13ac00630acb0018c0764006308c10018c229c0063073d0018c24c400630031001ac0fac006b0431001ac0fdc006b07e70214400c60006003183e0800c600020031852e800c60f8a003181a9800c60af60031822f800c60d32003183f8800c6008600318462800c60716003181cc800c60712003181c9800c6021a08c68016c15ec005b00030016c117c005b00010016c2974005b07c50016c0d4c005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31d0018c000c006300010018c29740063057d0018c0c7c006306590018c15d4006305710018c15b4006305690018c1594006300430018c00f400630a6d0018c294c006303af0018c0af40dc5002d8001800b60002002d852e800b60b02002d82be800b6063e002d8286800b60a16002d8275800b61596002d80ec800b60486002d82fc800b60c0a) (ReplayFast.packedGroup 0 0x63))))
def a18 : List (Nat × Nat) := [(1,0xe203cc080021), (8,0x3f01f00f3078038015c0a804e02000c205802780dc042011), (10,0x7101e60e0056827c13a021), (12,0xe203cc1820ac0540270130084), (16,0x3cc1c009c04c0240080021), (18,0xf3077837817c0b7057828013e099), (20,0x7101e60f0057027c09e021), (22,0xe203cc15c0ac04f827409c021), (24,0x7101e609f04e018409c021)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4330034c25cc00d303530034c04c401650041800a801060006004185f9801060afa0041826e80106149a004180178010614a20041843780106063e004182c080106097e004183dc801060b7e0041844f80106119e004180008010614ba00418285801060a12004184cc80106057e06e48018c0ca4006300290018c15fc006300030018c11bc0063057b0018c117c006306990018c1fc4006305810018c0004006304ff0018c13f4006304fb0018c2cd40063003b0018c02cc006300310020c04c40069003b82f4800ee1082003b827d800ee09fe003b827e800ee166a003b81a9800ee02ea003b8320815da006b05e9001ac2104006b0029001ac0054006b0003001ac1a64006b0001001ac2974006b0581001ac15f4006b031f001ac0b5c006b0639001ac22f4006b0895001ac2f4c006b08a7001ac2cf4006b069f001ac1374006b04bf001ac00cc006b058b001ac0614006b03bb001ac1b9c006b033b04b9400c6023a003182f4800c61082003182c0800c609d60031800a800c6000600318000800c614ba003182bf800c60afa003182bd800c60c7a0031831d800c6068e00318019800c617a600318016800c60aee00318081800c6004a003183ae800c60b16003181a1800c609be086a8016c0bbc17990029800a800a60afe00298001800a608de002982bd800a608be0029834c800a60fe200298000800a614ba002982c0800a60cb2002982ba800a60ae2002982b6800a60ad2002982b2800a616d20029844c800a6174a00298453800a60c72002982b1800a6068e0029816b800a605a6002982b3800a60c7e0029831d800a60ad600298013800a60ade002981da800a6075e002981d9800a60ae600298041800a602f2002982f4800a6016600298420800a6023a002982f2800a6075a00298012800a60aee0029817781982004b01470012c04c4004b00b70012c05e4004b00830012c117c004b04550012c0d2c004b05010012c2574004b048f0012c24f4004b09650012c1adc1079001580018005600020015852e800560b02001582be80056063e0015832c800560aea001582b8800560ada001582b4800560aca0015800a800960052002580188009605760025831c80096005a00258012800d609d20035845282d7a006300290018c0054006300030018c000400630a5d0018c16040063057d0018c0c7c0063050d0018c1424006306790018c0074006301b10018c1374006301c50018c26a4006302370018c1b84006301f50520400b60052002d800a800b60afe002d8001800b608de002d82bd800b608be002d834c800b60fe2002d8000800b614ba002d82c0800b60afa002d818f800b60cb2002d82ba800b60ae2002d82b6800b60ad2002d82b2800b60a16002d8284800b609fe002d827e800b609f6002d815d800b60c72002d8372800b60b76002d8012800b6068e002d81a9800b616be002d85c1800b60362002d82b1800b60256002d82d0800b60dc6002d851e800b60ace002d8118800b60d16002d82b5800b60116002d8029800b61142002d82cf800b60ade002d837a800b60166002d82b9800b60672002d8151800b6023a002d859a800b611ae05528014c0054005300030014c000400530a5d0014c16040053057d0014c0c7c0053050d0014c142c0053092f0014c13ac00530acb0014c0764005308c10014c090c005302bb0014c18e40053021505644005600060015834c8005600020015852e800560b02001582bf800560afa001582bd80056063e00158286800560a1600158016800560f2a0015801480056000a0015800a800c6006200358275800d61596003580ec800d6118200358121800d6064e003582fc800d60c0a00358185800d6096a00358424800d60dc20035826a800d6099e00358119800d6006a003b85e9800ee06f6003b81e8800ee07d6003b81fb800ee072e003b82b9800ee00e6003b82b7800ee0ad6003b82b3800ee0ac6003b8523800ee0abe003b8589800ee0076004181ee8010610ee004184428010610860041803681f8a00770001001dc297400770581001dc0c7c0077022d001dc1b5c007708e7001dc0b94007702dd0299400d6114e003582bf800d6000600358237800d60af60035822f800d60d32003583f8800d600020035852e800d60b02003582be800d6063e0035832c800d60aea003582b8800d60ada00358285800d6008e00358021800d6071600358527800d60712003581cd800d60ac600358039800d60ace00358573800d60ad60035805c800d60262003582b7800d60fd2003582b9800d6010e0035843a800d60bd200358116800d60dae00358420800d611ce003581a1800d605c200358172800d6137a076a8018c0054006300010018c29740063002d0018c1e54006300050018c00a40063057f0018c000c0063046f0018c15ec0063045f0018c1a64006307f10018c16040063057d0018c0c7c0063050d0018c1424006306790018c0074006308930018c229c006304dd0018c0714006309a90018c08dc006309b10018c0c8c006306e10018c08e4006301dd0018c2904006307dd0018c05ec006308730018c1824006305310018c0a94006306f50018c0c3400630031001ac00f4006b0ae7001ac0e8c006b00b90421400c607d6003181ee800c610860031803781eba002b0001000ac2974002b002d000ac1e54002b0005000ac00a4002b0003000ac1604002b057d000ac0c7c002b050b000ac13a4002b00150018c19e40063001d0018c229c006302290018c26a4006300070018c26c40063017b0018c21cc006306f70018c0a940a61002d8000800b614ba002d82c0800b60afa002d818f800b60062002d8275800b6005a0035800a800d600d200048018c000400630a5d0018c00c4006b0035001dc0014085d00358001800d600020035852e800d60b02003582be800d6063e0035815e800d616720035801a800ee1256003b84d4819e2006b0003001ac0c7c006b0659001ac15d4006b0571001ac15b4006b0569001ac1594006b0b5f001ac02fc0039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x318014800c6002a003182bf800c6000600318237800c60af60031822f800c60d32003183f8800c600020031852e800c60b02003182be800c609fe0031827e800c609f600318280800c600d2003182b3800c60ad6003182b7800c60ae60031859a800c600620035831f800d616360035801a801b606a6006d8098802ca00d305810034c13ac00d300150034c15fc00d300030034c11bc00d3057b0034c117c00d306990034c1fc400d300010034c297400d3057d0034c0d4400d3031f0034c158c00d30a4d0034c2fcc00d3002f0034c00cc00d3086f0034c137400d304bf0034c294400d307b90034c229c00d307dd0034c16fc00d3081f0034c227c00d3033b0034c010400d305cb0034c10c400d3) (ReplayFast.packedGroup 2 0x29801a800a600520031800a800c60006003182c0800c60afa00318018801a6001e00698041801a61142006985f7801a606d60069834582cf2006b0029001ac0054006b0003001ac0004006b0a5d001ac1604006b063f001ac0b5c006b0639001ac22f4006b0895001ac2fac116d))))
def a19 : List (Nat × Nat) := [(10,0xe203cc13e021), (18,0x1c0c2820f305d81f40f207102080ec06e02d), (20,0x1c407983c015e021), (22,0x1fe0fd079838417809d), (29,0x35783fc1e60f005d82b0102041), (32,0xba01c4079838413a021)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d0039c0dbc00e703650039c0d8400e700b30039c123c00e704550039c13d400e70bc90039c02d400e700bb0039c02f400e701310039c051c00e7093f0039c0d7c00e708750039c2bf400e70a010039c24ec00e7098902d5401be0006006f8464801be06a6006f8017801be0002006f8175801be00b2006f812b801be0aaa006f8129801be0666006f8176801be0b06006f81ab801be063e006f80d9801be00de00738449801ce003a0073830e801ce002e00738196801ce045a00738114801ce01660073805c801ce00e200738025801ce10860073853d801ce007a03a28025c224c009706590025c15d4009705710025c15b4009708750025c012c00e70a4b0039c00f407b9007181d4801c6007a04108037c0a7400df00030037c0d5c00df031f0037c0d4c00df00010037c00bc00df02eb0037c016400df01b30037c1d3c00df08c90037c095c00df05550037c094c00df03330037c0b4400df04fd0037c140c00df04fb0037c2f8c00df032d0037c08b400df02290037c0b9c00df07a70037c17f400df00b30037c02d400df006d0037c1c3c00df0c1b0037c2c3400df006f0038c01c400e70073003cc05fc00f30269037c401ce08a600738001801ce06ae0073818f801ce0aa60073829f801ce0dea00738184801ce141e0073846a80fea00e30a7b0038c010c0711006f81ee801be008603868036c000c00db03570036c0c7c00db01b30036c1d3c00db04fd0036c140c00db04fb0036c140400db00690036c14fc00db04f90036c1bd400db0b590036c05ec00db0535014a401a6036600698001801a606ae0069818f801a60a4a006980c6801a61736006980ca801a6161a006980e181e1200b3002f002cc0ccc00b30001002cc0b4400b30003002cc232400b30357002cc0c7c00b308bd002cc226400b30895002cc223c00b308b3002cc225c00b3029d002cc2f8c00b3032d002cc08b400b30229002cc00a400b30be9002cc22dc00b30467002cc010400b30015002cc2a1400b3002b002cc1aec0aa5004180018010606ae0041818f8010609fa0041827d8010609ba00418020801660d760059838581efa008300030020c0d5c0083031f0020c13f4008305030020c13ec008305010020c2c54008300350020c05ec0083018d0020c2c34008305350020c13e400830279014a400d60e960035837a800d6038e003580ca82c32005f00030017c160c005f03570017c0004005f031f0017c22d4005f05b10017c16ec005f08bd0017c2264005f08950017c223c005f08b30017c225c005f02810017c2f8c005f074f0017c08b4005f02290017c2fa4005f08b70017c00a4005f002b0017c0054005f04dd02f0400ae08ce002b818f800ae0006002b81ab800ae17c6002b8196800ae0b06002b81aa800ae0d66002b8052800ae150a002b8025800ae0166002b82a9800ae016a002b805c800ae0176002b8292800ae1306002b848f800ae0fd2002b8425800ae1736002b8228800ae00b2002b80ca800ae161a002b8183800ae0b4e05c28014c0eec0053003301ee40056077e0015801981012000700010001c0c7c0007050d0001c141c000704fb0001c14040007057d0001c160400070a5d0001c000c002b07f1000ac0054005300290015c00bc005708a70015c00ac006b0b1b001ac00d4008308990020c2254008304eb0020c2fac008304dd0020c233c00830b450020c2cf4008301e30020c267c008301850020c21840083089f0020c14c4008302990020c1bbc008306f50020c1c8c008302e70020c16ec00830289038e400d600020035852e800d60afa0035827d800d60a0200358015800d61636003581a9800d6005e00358453800d600520035800a800d600060035834c800d60fe2003582bf800d60af60035831c800d605de00358361800d6068e00358018800d60ac60035802082e920063046f0018c117c006306590018c15d4006305710018c15b4006305050018c13fc006304fd0018c140c006304fb0018c1404006305670018c168c0063056b0018c15bc006305730018c17a400630b350018c21040063007d0018c162c006305770018c02cc0063048f0018c0474006301310018c051c006306b70018c1f7c00630adf0018c2604006300f303ae400ae005e002b8453800ae0052002b800a800ae0afe002b8001800ae08de002b82bd800ae08be002b834c800ae0fe2002b8000800ae14ba002b82c0800ae0afa002b818f800ae0cb2002b82ba800ae0ae2002b82b6800ae0ad2002b82b2800ae0c7e002b831e800ae0c76002b8307800ae0cf6002b81a3800ae05b2002b8015800c6004e003182d9800c6054e00318018800d615b200358348800d6076a003581d2800d6075e0035802b800d600e600358006800d611f2003583aa800d60fda00358037800d60cea00358484800d60cae003581d6800d605b6003583fa800d611ce003583ee80e82006300150018c000400630a5d0018c00a40063063d0018c183c006302d90018c16cc006303470018c16040063063f0018c19ec0063063b0018c00bc006308a70018c15fc006300030018c11bc0063057b0018c117c006306990018c1fc4006306590018c15d4006305710018c15b400630bcd0018c0104006305630018c159c006305a30018c15ac006300570018c01cc0063056f0018c15cc006305950018c17a40063000d0018c2104006308f90018c162c006307ed02bb400be0052002f800a800be0afe002f8001800be08de002f82bd800be08be002f834c800be0fe2002f8000800be14ba002f82c0800be0afa002f832c800be0aea002f82b8800be0ada002f82b4800be0aca002f85b4800be15b6002f845e800be09d6002f826e800be0c72002f8016800be0082002f83f7800be068e002f82b1800be0d82002f8561800be0c6e002f82d1800be0c7e002f83d6800be005e00318312800c606da00318518800c600ae003181b7800c602e208f88014c0054005300030014c000400530a5d0014c0c7c005300290018c19bc00630b290018c1b0c1179) (ReplayFast.packedGroup 3 0x36d003dc0dbc00f70365003dc29ac00f7048f003dc234400f7093b003dc115400f70057003dc24fc00f70a01003dc248c0b55000f8007801ee17ea0a50803cc0d8c00f3004501fb401ce11820073818b801ce0cf20073818d801ce000600738464801ce0aaa00738199801ce09fe0073827d801ce09fa00738413801ce0a0a00738281801ce0a0200738039801e616ca007985e9801e60866007982cc801e6086a00798208801e6017a00798414801e616c2007984c0801e608f60afc8039c12fc00e700030039c232400e705550039c0ccc00e703550039c000400e703510039c196400e705750039c15c400e7056d0039c0d2c00e700450039c29ac00e70a510039c0d6400e7035d0039c233400e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x738460801ce06360073818b801ce00f200738007801ce00e6007b823b801ee0166007b80a3801ee00f6008380228020e17a6008382198020e086a008382088020e1052008385b08020e091e008384688174200f70555003dc0ccc00f70477003dc02cc00f70147003dc04c400f700bb003dc02dc00f7034b003dc0da400f70359003dc0d7400f7) (ReplayFast.packedGroup 1 0x6f8001801be1192006f81a9801be005e006f8000801be05d6006f802c801be04ae006f82aa801be04a6006f818e801be0666006f8176801be06a2006f8037801ce0cf2))))
def a20 : List (Nat × Nat) := [(1,0x7101e6021), (7,0xf3057027413209002080c405e021), (10,0x3cc1c00b604f010406c021), (20,0x3cc1c00a804f0104050021), (21,0xf3067830013a099048821010004101e00dc05e02d0148084030010), (23,0x1e60f1070033c1800be0570200082021), (24,0x5f907e03e01e60f006002b810006e02080f8076037), (26,0xd005b828013a0990488238110084), (32,0x7c03cc1dc0e006f034019e0b704e8264122021), (37,0xf307002b815009c02080dc04e021), (44,0x3cc1e20e006f033c1800ae04f0200082021), (52,0x1e60cf064829813e09d04c8244108021), (54,0x3cc1dc0de068033c14c09f04e8264122021), (55,0x2020f3078838019e0c0057010406e021), (56,0x3cc1c00ba04e0104074021), (60,0x3cc1c00ae048010405c021)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4180208012e117a004b833c8012e1182004b815e8012e1186004b80258015e116a0057836e8015e0dc6005780eb8015e0386005785868015e0d76005784158015e0aa6005785e98015e0a1e0057802280d9a009700030025c23240097002f0025c1cf4009703570025c0c7c009700410025c19e4009708c10025c230c009700790025c003c009708bd0025c0334009704f70025c0c6c009700010025c0af4009703530025c1414009704ff0025c13f4009705030025c0ba40097004b002bc124400af0493002bc1aec00af00b1002bc14d400af05ad002bc1b3c00af01ed014a4012e0002004b81298012e0666004b80018012e1192004b82aa8012e097e004b815e8012e0b06004b81ab8012e063e004b827f8012e09fa004b827d8012e0a02004b827c8012e00960057802b801c604e2007185b1801c6160e0071818a801c603d2007180e1801c60e7200718586801c6061a007180cc801c60bfa007185c3801c60166007182b7801c6023a007182b9801c60bd20071859a801c61082007185cc8162a00af0501002bc13ec00af0003002bc0d5c00af04f9002bc2c7c00af0001002bc0af400af0505002bc13fc00af00570038c2c3400e305ad0038c09a40529005780018015e1192005782aa8015e097e005780008015e057a005782c18015e06ae0057818f8015e09fe0057827e8015e09f6005780eb8015e0dbe0057839c8015e062a005781868015e03320057825b8015e0bfa0057814a8015e0166005781358015e023a005785b18015e170e005782b78015e0ae6005782f48015e166a005784208015e1732058a8025c2c7c009704bf0025c060c009702730025c09bc00970b0d0025c0a54009701d70025c12dc0e710041800180106119200418017801060e7a004181a98010606ae0041800080106063e0041827e801060a060041827d801060082004b83598012e0096005781748015e05d60057802b801c6036600718038801ce003a00738039801ee0bc6007b803d801f60a4a007d85ac801f60e16007d814a801f616aa007d8256814d200f70003003dc0d5c00f705e3003dc0c7c00f70017003dc13fc00f70503003dc13ec00f70501003dc1c0c00f704f9003dc2e6c00f7018d003dc06ac00f706c9003dc2c1400f705fb003dc125400f704b7003dc138c00f7053d003dc1e7c00f70295003dc134400f7026d0396401ce00060073835d801ce1056007383fb801ce0aa6007385e9801ce0a1e0073801e80eb200e300010038c015c00e302530038c000c00e308c90038c0d5c00e3031f0038c13f400e304fb0038c0c6c00e304f70038c01bc00e306bb0038c20ac00e307f70038c02c400e3049d0038c154c00e3070b0038c2f4c00e301e90038c143c00e300430038c2c1c0725006f827b801be063e006f8001801be06ae006f85f1801be0366006f8282801be09fa006f827d801be0a02006f82f1801be00da006f837a801be168e006f80c8801be1836006f8391801be0f42006f8598801be09f2006f850e801be09aa0ad28036c178c00db05050036c13fc00db01950036c069400db053f0036c16b400db0b0d0036c09a40529005780018015e06ae0057818f8015e0a1a005782858015e0a0e0057844c8015e112a005783a18015e17c60057827b8015e097e005784618015e0d46005783dc8015e173e0057848e8015e0e46005782fc8015e125a0057811e8015e03c60b9a8025c117c009700030025c160c009703570025c0c7c0097050d0025c141c0097004b002bc226400af0895002bc225c00af0be3002bc13dc00af04bf002bc230c00af00a5002bc0cb400af0b9d002bc2fa400af08b7002bc1c8c00af05e7002bc02cc00af092d002bc138c00af00b7002bc2e6c00af05c1002bc0c3400af0321002bc1dcc00af076d002bc015c00db05ef0036c0414081d004b80008012e0006004b82c18012e116a004b822f8012e0d66004b81ab8012e063e004b852d8012e057a004b81418012e0dba004b83718012e0e9e004b818a8012e00b2004b84498012e003a004b80528012e002e004b80e18012e1666004b81968012e161a004b80388012e0966004b82ea8012e1736004b858b8012e0176004b80258254200b30003002cc0d5c00b3031f002cc1d3c00b3050b002cc141c00b30be3002cc13dc00b301d7002cc2c3400b304a9002cc1bd400b301ab002cc069400b301e3002cc17ec0e250041800180106119200418017801060e7a004182c18010600020041818f801060cb2004182ba801060ae2004182b68010600820059845a8016600b2006d800a801b6102a006d82d2801b6080a006d815e801b60ad6006d82b1801b60086006d801e801b60dba006d8371801b613a2006d81c6801b61496006d80eb801b603860b0c802cc000400b308b5002cc000c00b30357002cc0c7c00b300590036c296c00db02bd0036c1eec00db0ac90036c0a0c00db06e30036c007400db01d70036c1d3c00db01c90586401660006005981ab80166063e00598286801660a120059844c80166112a005985f18016609ee0059826e801660cc60059857f8016603ee08ba8020c000c008308c90020c00bc0083073d0020c0d4c008303570020c00040083031f0020c0ba4008302eb0020c0164008302570020c093c008308990020c225400830be30020c13dc00830a230020c010400db01bf0036c1e34173500598199801660006005982c180166119200598000801660cb2005982ba801660ae2005982b6801660aaa0059800a80166104a0059840a801660812005982038016604a6005982b5801660b360059803e8016617320059808e81752005f03530017c000c005f03570017c0004005f031f0017c1964005f05750017c15c4005f056d0017c140c005f04fb0017c1404005f02d10017c00bc00b302eb002cc016400db02570036c01bc00db08150036c169400db04050036c15ac00db05630036c011400db00430036c00f400db09d10036c294400db038d0036c292c00db06950036c2f7c00db006d0039c08b40f4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6df0020c0c54008300410025c132c009704d10025c13d4009707a30025c1c84009707290025c0c340097019b0025c13e4009703350025c272400970b870025c15bc009708650025c15cc00970b350025c2f4c009709df0025c0114009700470025c231c06c1004180018010606ae0041818f8010609fe0041827d801060e72004183a3801060336004180cc801060be206fe8017c000c005f03570017c0004005f031f0017c1434005f05070017c00bc008306230020c09640083025f0020c0984008308bd0020c19e4008308c10020c2184008302bd0020c2c7c008306e30020c1b74008301c30020c075c1619002f8001800be1192002f81ab800be0002002f818f800be0b06002f8017801060e7a) (ReplayFast.packedGroup 2 0x20c00040083050b0020c1424008307150020c0d1c008300030020c2324008305550020c160c008306790020c01e4008308c10020c003c008304bf0020c22f4008303570020c0c7c008306590020c1414008304ff0020c13f4008305030020c13ec008305010020c1e7c00830b0d0020c075c0083))))
def a21 : List (Nat × Nat) := [(23,0x4041e60e006782b8082021), (32,0x10007983c01c00de06503001740b6057024011c086042010407c021), (44,0x7e83cc1e00d0067827c13a09b04b824411c021), (54,0x1e60ee06f033c18a09d048823811a084), (55,0x3f41e60f0077037819e0c005d02d815c09f04e8244108021)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x2781e48009e0cca002780138010e034a03b4801ec13f4007b04fb001ec0cc4007b061d001ec22ac007b02b1001ec12fc007b070d0376400ce05de0033815781cfa005f00010017c0034005f06c30017c000c005f07f70017c0104005f029b0017c188c005f08c90017c003c005f002b0017c05e4005f0175021f400ae0006002b8292800ae0aa6002b82c1800ae1192002b8458800ae0002002b818f800ae0166002b8098800ae003a002b81de800ae07f6002b81fe800ae004e002b849a800ae074a002b819d800ae05620834800ec02cc003b011d000ec034c003b0505000ec140c003b010d000ec2a24003b08f5000ec2d9c003b058b000ec10fc003b00ff000ec164c003b044502c74003e0006000f83fb8003e0536000f80008003e0d86000f81ab8003e063e000f82828003e0a02000f81e38003e17de000f80138003e16b2000f81d98003e097e000f81588003e034a000f852b8003e0d8a071a8006c000c001b08c90006c0d5c001b00010006c0c7c001b002f0006c1b04001b03330006c003c001b06230006c0074001b08990006c2254001b08970006c2f8c001b032d0006c0034005705530015c14fc0057050f0015c00ac006700470019c00cc007b03c9001ec0f0c007b0469001ec037c007b07f7001ec230c007b0b41001ec0f2c007b0309001ec062c007b047b001ec00a4007b0a810573400ae0006002b8287800ae063e002b81ab800ae1132002b85f1800ae065a002b844a800ae0c46002b82c1800ae1192002b827f800ae09f6002b827e800ae104e002b85e9800ae0866002b82cc800ae0852002b8415800ae08d2002b8420800ae1186002b85a0800ae0aee002b80c5800ae08f6002b80b8800ae0052002b8059800ae01fa002b808e800ae13ea002b8290800ae116e002b811482aa2001b031f0006c000c001b03570006c003c001b001d0006c2264001b0be30006c0cb4001b08970006c223c001b08950006c188c001b05830006c0c44001b00010006c00bc001b06c10006c0ccc001b08c90006c13fc001b04fb0006c13f4001b08270006c1434001b050b0006c141c001b05250006c1aec001b02990006c0634001b0b9b0006c2c54001b00350006c2d24001b030d0006c0654001b05550006c0054001b07430006c2fa4001b08b70006c17e4001b06a30006c13ac001b023d0006c078c001b07930006c00f4001b03c50006c2f4c001b04330006c1664001b04350006c00340057099b0015c20a4005700430015c05c400570aa90015c00ac008b022d01ee4010e06f6004381a58010e0c06004380bc827fa007b0033001ec2b9c007b03cb001ec23840785001d800180076001e001d8311800760b06001d800080076005e001d8360800760666001d84648007606ae001d818f800760a16001d8284800760aa2001d815e800760366001d812b800760e2a001d82aa80076068e001d816880076051a001d8141800760e9e001d802080076003a003d8292800f6008a003d8023800f60086003d801e8015e160a005781848015e031a0056801ec000c007b0623001ec160c007b0525001ec0c7c007b08c9001ec0114007b08c5001ec00f400e300430038c011c00e303570038c13ec00e305010038c2cb400e3068d0038c17f400e306f50038c2b9c00e3011d0038c01c400e703b30039c0e6400e704e303c7401c60a0200718001801c60a4a007181ab801c609f600718346801c6063e00718596801c60c46007182c1801c611920071827e801c60eb6007181a1801c60df200718387801c609c6007183c7801c61126007181d6801c60fce03a28022c188c008b04310022c10cc008b04110022c10a4008b00cf0022c05e4008b046f0022c231c008b096f0022c0fac008b0b2b01ee400760006001d8007800760c46001d82c1800760002001d8285800760a12001d801780076057a001d838a800760506001d816880076068e001d82a8800760d82001d8199800761192001d82a980076003a00458022801c6086200718219801c60822007181ee801c601a600718237825ba008b00030022c003c008b06230022c160c008b00010022c142c008b05090022c00bc008b02bd0022c1c54008b02830022c06cc008b031f0022c0b44008b001d0022c2c14008b03090022c1404008b04fb0022c0d5c008b074f0022c13e4008b05530022c0104008b03470022c1b04008b02570022c1544008b03330022c2324008b00470022c010c008b003d0022c0344008b00450038c015c00e30be30038c032c0e45005785f880e62008b03b50022c0ecc008b00f70581400760a02001d827d800760366001d80018007606ae001d818f800760e9e001d827c800761192001d827e800760e16001d833280076161e001d80d280076037a001d85aa80072008300030020c0d5c0083031f0020c13ec008305010020c0cb400830b4304484003e0002000f80178003e0d82000f81998003e0006000f82858003e0a12000f845e8003e0aa2000f815e8003e0496000f812b8003e0e2a000f82c18003e05a2000f81488003e051a000f81438003e001e0041835d801061056004183fb801060aa6004185e9801060a1e0041802280d9a001f00010007c142c001f05090007c1c54001f03470007c000c001f05830007c19e4001f00790007c2304001f000f0020c22f4008308c90020c0d5c0083031f0020c1414008305030020c13ec008305010020c010400af0495002bc070c00af07a1002bc1b7c00af0319002bc012c00af04cb002bc133400af04e3002bc1cbc00af07a7002bc1b6400af0309002bc060c00af0553002bc13e400af0869002bc17f400af00570038c15cc00e3056f0038c15ac00e308170038c26cc00e308150038c21dc00e304550038c025c00e3009d03f44015e0006005782c18015e0c5a0057827f8015e09fa0057827d8015e166a005785e98015e008a005780238015e16f6035e8025c070c009704bf0025c28cc009707490025c060c0a61
def a22 : List (Nat × Nat) := [(6,0x1e60e006782b8082021), (7,0x1f80f3070833c19a09e04881c0082021), (14,0x1c5c1f80f80798300100071027812408203e01e00e006002f), (19,0x7c03cc19e0cd054828013c09104701e0082021), (21,0x7e03cc1c20d0066830015c09e04001c408203e01e00e0060021), (23,0x7e03cc19e0cd057027812204101f00f0070021), (25,0x3fc1fa0e106f034019a0a0), (30,0x7e03e01e60e106f034019a0c8050024408203d), (32,0xf3078033c15c0910420104062021), (37,0xf807983801700a004f8274132087)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1557 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1557 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1557 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1557 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1557 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1557 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1557 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1557 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1557 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1557 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1557 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1557 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1557 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1557 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1557 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1557 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1557 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1557 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1557 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1557 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1557 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1557 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1557 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1557 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1557 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1557 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1557 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1557 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1557 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1557 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1557 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1557 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1557 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1557 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1557 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1557 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1557 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1557 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1557 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1557 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1557 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1557 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1557 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1557 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1557 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1557 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1557 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1557 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1557 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1557 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1557 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1557 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1557 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1557 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1557 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1557 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1557 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1557 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1557 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1557 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1557 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1557 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1557 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1557 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1557 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1557 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1557 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1557 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1557 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1557 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1557 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1557 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1557 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1557 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1557 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1557 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1557 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1557 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1557 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1557 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1557 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1557 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1557 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1557 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1557 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1557 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1557 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1557 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1557 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1557 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1557 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1557 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1557 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1557 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1557 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1557 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1557 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1557 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1557 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1557 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1557 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1557 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1557 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1557 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1557 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1557 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1557 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1557 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1557 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1557 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1557 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1557 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1557 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1557 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1557 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1557 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1557 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1557 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1557 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1557 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1557 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1557 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1557 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1557 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1557 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1557 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1557 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1557 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1557 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1557 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1557 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1557 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1557 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1557 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1557 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1557 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1557 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1557 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1557 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1557 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1557 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1557 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 22, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1557 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9110) : outRef i%2≠0 → outRef i/2<1557 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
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
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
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
              · by_cases he42_43 : i<2752
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
        · by_cases he44_48 : i<3072
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
        · by_cases he62_66 : i<4224
          · by_cases he62_64 : i<4096
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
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
  · by_cases he71_107 : i<6848
    · by_cases he71_89 : i<5696
      · by_cases he71_80 : i<5120
        · by_cases he71_75 : i<4800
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
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
            · by_cases he77_78 : i<4992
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
        · by_cases he80_84 : i<5376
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
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
      · by_cases he89_98 : i<6272
        · by_cases he89_93 : i<5952
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
        · by_cases he98_102 : i<6528
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
    · by_cases he107_125 : i<8000
      · by_cases he107_116 : i<7424
        · by_cases he107_111 : i<7104
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
        · by_cases he116_120 : i<7680
          · by_cases he116_118 : i<7552
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
      · by_cases he125_134 : i<8576
        · by_cases he125_129 : i<8256
          · by_cases he125_127 : i<8128
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · by_cases he132_133 : i<8512
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
        · by_cases he134_138 : i<8832
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9110 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9110 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9110 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9110 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9110 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9110 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9110 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9110 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9110 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9110 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9110 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9110 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9110 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9110 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9110 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9110 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9110 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9110 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9110 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9110 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9110 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9110 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9110 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9110 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 21, newAt (1536+i.val)<9110 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1557) : newAt i<9110 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
