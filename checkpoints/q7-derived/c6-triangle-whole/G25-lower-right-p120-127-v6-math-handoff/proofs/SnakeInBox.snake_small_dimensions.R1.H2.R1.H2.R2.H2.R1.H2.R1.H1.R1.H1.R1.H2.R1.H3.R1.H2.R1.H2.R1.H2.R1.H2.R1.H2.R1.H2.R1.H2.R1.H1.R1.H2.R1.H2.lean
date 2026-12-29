import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3c8a2f38b3a2b98a810ec11662f28b6a2cd8ae229f0b3c2ce3e942cd3e842cb3e762d98b322b78a7825239c018739a01853998184399629d8ad629c28a82bc28982ba288e29b092824d05f482d05e882105e081d08cc23608c035a0d943560d5428e0a2c28a0a2424f090823c08ec14f else (if page < 2 then 0x19ed5e019f964b19dd57c55ed5db599965155fd5128c8631a8c423058bda2de8b462bc8a8cc7f3200ca93208c2c49490f730f910949d10fa4d711004944a363eb4a303eaa2f48b3c7e920e4e7620c8e75467c6641904f541900650410c64f3ce062f3cdc65543b46543d0c63740bc64a else 0x8c2e2fb8b922d68b062a94a0d28b4a396f85ed232e8c522fa8b8e2c0446513044ad67144b5673419905d5e610643dacf6a3dd15923dbcf6e5e54f715640f705eba32d8c4e3098be62e28b522bf8a9cc5b5c64b5b2d395e92d489d02775588275d58427596d527655861a0467919e067c)) else (if page < 4 then 0x6ff9bd2780dc0c74c9bd96e25cd96e0dcdb6e11d8e6e1dcd77629d887351cd07345c696de1b8c6dfdb7a6de5916644d911644190f641190364094bd52f94c55dc94bf532177660114c0531d4c95ddd80560ca37a8cc62e6506d8218db63308b097294e0971c4dd53818dda36c8cbe315 else (if page < 5 then 0x75a9d7475a5c7e71ddc7671e9c748561c7c86a1c75856db9c6e6d6925a46140865e15e857213765254a2799d4e853c14f57841d7d4e2d3904e3dcc448d12934a612944a5d29b70fdf19714df7370e5f01716dfa470edf0b7da5f687bd9ec67b25b906e51ec57d11f1a7b05ebe7509be8 else 0x565141f4f451c344d90693ed0f753a00e2e317cb5c28ec9e020fc7c91a204700ddc263045e10b843e22484462288432225844a22988aa26189b9ffa8721ff8871a1c77fee1c9894e2457f0dfc27f2a1bd7e21f877e4df2e7cb5f3579d5e7387de1c587e21f678b9e3586c5ddb7796196))) else (if page < 9 then (if page < 7 then 0x2e0cb702bd0af12bbcaea2b80ad82b40ab82a40a8229c8a62294490c240c8f022cc8a31d247471d0c73e1cd87301c9470d1c0c6f61b986d81b2457115c056e159c55e155454d144450113c84e013304b7120a119541984f613184760d981260217ea5f5d7c15df17415cb170e5ab95ae else (if page < 8 then 0x60b58295ff57fa5fdd7625d7d755583560757555d457495cb5711462517d45b514d44b50e1430435d0d5434d0ca430d0a94251023408501f40690134008fef3f20f0f3c34f0b3c10efe3bb4ed73ac8e993770ddb3764dd53720dc236d0d98362cd7d3018c043008bf32f78bcb2e98b96 else 0x642d908641590164318fe5b7579b60697ca3ec57c85f197ad5c695a928e17155bcd6d61ce47381cdd3c441393452d0d0494d0c9c73d689b24b3c9c63d6524b26f8f5749247c738b47bd4f3c7c24744e1f3874d7e35c0d6f1ee87b21b2c6bc1aec2900a34288058415105382c6060a3bd)) else (if page < 10 then 0x8361e235380a006d9e1153258c7a1f587e172690e51f60cee5210e4233a4ceb45ed97b55ea0058992263898a251890a236882a1f0876df7d771a0b8774df7c81e1dcb7de20777c89d4d8191d5b7c860177551f1b8059c9972b1ea272bdea1818593e64f5925649193f64999186455912 else (if page < 11 then 0x5dc16b95bb56432be492c5eb17905c4d5d85f097c504a5831529a0e750e563781d533d8050000612d8448ed63ad8eb23ab8ea63a88e9e3a68e963a48e8e3a18e8239e8e7639c8e6e39a8e663968e523938e463908df9837679d572699da5b4cadee87d3de13854a02c82bdcfd6d9997a else 0x76adee975920f67e6565a3035f63698d12632d1da5313df5d7b858278999daa3e7e0b4836d0d25d1065c4ebcf78352c93b36649ea40c9ad40015c9b8355df47880ca269a869e3570d5a0030011003c7991e6139c4e6d1ce4734f8446297005bfcdeb43650283c494a3206d816605d818)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x75f14160a5cf1b3070afb24b886465159697c459206dbe0d0414d06a33f1843012d6af0561def824a0dc5df584260c1f64868e26782ccb57589da505dd4f607ab519851954817d7102632a0c0c86920d7756012855e5df86135d2a7b7050b5e2ce9859bdc7083fd7d34f41eda76920f2 else (if page < 14 then 0x6bfdb016ec5bb36835a0e818221582c9cff73ee14d678c2135bf5da685fd9cc6d8deae0d01a0f6845a1567919cb67419e68359b4d6d5d9f68541eea6bbdaec7d95f5e86da0cb80b60946991af3612994f01c93520c363b84a19c347eedc4a05a40492618dfb4a7807a4b143f17e50406 else 0x5981712d102b037fc7840c1811d4b013ba4ec440433b0cf233a8de637f432e08302094af12c406743ca0f783fd45e918245f517e0f083fc104419c077075307602fb1dd43030699fb5651a09d81299e58255b486b35e6086f81df83a1ad16b2e0e983adf9c77b9ced63fd9f968019f7)) else (if page < 16 then 0xb505ca30793b382807cb0c2dace64799523c654fa37d42c260d103607a0e4081ed37f1dc820f4e00de34acc27d09ec5f56b120267f2df963631d3c46c5cf76785ac964b122e768ccb6079d9e20cf1dea8221f2564bdfba65c997565b16943240937266076c17b47504b09e291da8ce7 else (if page < 17 then 0x8b205b179c22b3a7cc1964a46ca6d29c9325563b6075dd6b08b80750bd83006dcde8a5afd93101cc38f390e3b9189977e31896b379fc1a50cb01f24de0cd870547db065dd27087d9cd0addbc825c91c16555337277e1cd31155da40a8f1459156d25c514a54ced23e436d70f56dc1f0 else 0x3d60f470ab4e05380deaf270d28d164922a53f164c26811a775391a9264866a5e201b715d96796f0cc7701d05ba64c01fc71fc97525102b30b110106bc0c132635bbf7ec11ad3910dfa08bc2691d9c1ac07413a21d8c3c133d852e6b1c98c67f1ac60854e7939e022a3eb857415cc30f))) else (if page < 21 then (if page < 19 then 0x4cd923670cdeee7ac190e38ec7cd3ca21b42d55f5b67e893512e1d0a14dc4cd1280a532195ef85fecf067eddd6678a219b7f4cde20178c921a4514100c406f0fc8960100831607b0cb20b1cf4a012858237d9358070c6674d642ae0b74b2e0ed878110803a5161878006f020d521428c else (if page < 20 then 0x324435910205880b7c9912c7c953497c092099c2023d789900574c6525685e00e48f5d0c5c5c340e8604191498e3e04b233df4f450774a04187818017b863b18e896537bc3210a942a6161517c258549e0f382b426a92474a212b2252c75d4dcd2811da10402c106274148b5446ad92e else 0x7814833d451ac0eaccbb6748cdf3c845d726d91af0ef069a060d4ba2571e442544e3c256d07c654d2bd46c94980c781747271e4225c1a4c3ed4e971e80f4d1d9534210004271e8d9005e7a0bd64f1ae8167c38d07912290200df90cf991b5054e81650d12f1f3d7810e601fe18c09e5)) else (if page < 23 then (if page < 22 then 0x5af1138081dba4680c12b3d2da655258c41519c75c79f8c644398b2226245aa7ecd224731db490e4c6682bf8b200c100a81a3924631860b74914ce6788a0e6787cc441b9c3f027520c018241a2217d409573057524bcc0f2bf069035b4d6e2d8609170499fe43c476b1668f3e727442a else 0x1ae847232959d5862514f3d9038b26201ad101c0832d4477f070040c2ce1e124d9460a080de881dd8e2f0ffc9421de16385ea163946b8c8c4444e080555d8006fdaeb2d2d1420755b553254c0b4eb0766055c16a0c91bad06641e900f85040a5813005ae10d24d1653322d8027bd1efb) else (if page < 24 then 0x409c5ae19d09ca51049cb18953ff257d4802d2143b51ec29518751145de498f352041a536524d535504609a9e0c24f924c642918682f14d3534991715c935364e90674f65de65db5dd2773d140422580638fd977162595f25018000135a1801e1c4e01308662954b8765799678075a19 else 0x23be6bb457b0220f11160059900e096315f066f26e49ba1751a492bdc77018a5a4b04bc9a16bc866115fdb4e15dc5b2021c5d30a9c5c117345c2)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x47984af23588a12280f6d148a3e48f923e48f9166a5a3e249393cc9e8f923e45ca63e48f923e48f90e0c683478c18f63e4615469202f63e40e599f98f923e433123e418ee3e40b04b5a1a8a3e47f60f70426a3e419cd8278f909c34b202758f902ba0000cdf05bc75965ac6930be9960 else (if page < 2 then 0x8f900a48f923e48f923e48f905828f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f912748f923e48f923e48f923e414823e409be3e401363e48f923e48f910fb27523e4192da8865ea3e48f91951278e3e409b11e74e323e43d863e41e4e3e4 else 0x8f923e48f923e4021e3e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4147e3e48f923e48f923e48f909c28f923e4795a3e48f923e48f923e48f923e467d23e48f923e48f900a68f923e48f923e4269a3e48f923e48f923e48f923e402963e427163e48f923e48f912d5)) else (if page < 4 then 0x8f923e48f923e48f923e4274858f12b86953e61e4f7f5a3e415fa3e48f923e48f90db78f923e48f923e452907ef8f923e48f904ad7cc23e48f911328f923e48f923e48f923e48f923e48f923e402ea3e48f923e48f923e48f91c828f923e4688a3e48f923e48f923e48f923e48f923e4 else (if page < 5 then 0x8f923e48f902708f923e427423e48f923e48f923e48f90f318f923e48f923e48f923e48f923e48f919f51a623e48f923e48f923e44daa3e48f923e48f923e48f923e48f923e48f923e48f906ae8f923e48f9116b8f923e48f906db65123e48f9058865f1a7c8f90b8a8f923e48f923e4 else 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e40a8a3e48f909d18f909c48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f9126b359a3e41b6a3e48f923e48f923e4))) else (if page < 9 then (if page < 7 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f90183 else (if page < 8 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4)) else (if page < 10 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else (if page < 11 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else (if page < 14 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4)) else (if page < 16 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else (if page < 17 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4))) else (if page < 21 then (if page < 19 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else (if page < 20 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4)) else (if page < 23 then (if page < 22 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4) else (if page < 24 then 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4 else 0x8f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e48f923e4)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x6202f01680a65e1299784765e119978446080fc06202fde02f013803e5a12996847e5a11d9684665a111d603b015802f580bc05600bd603b01780afb01780ac017ac07602d015f602d015802fb01780b40572908fca423b2908cca42234809c04a009ce037017809f7017809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809e3e1118e84663a111b603b00f806fb00f806c0176c07601d00df601d00d802fb00f807403719088d900c805401364032017004d701b805c00f5c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805e8804401a009a20110078026200f00680271016804401b3405a01d006cd00e804401b6807402200db403a00d005cd00880340176804401a00be804401a00b9202900c8026480a4022009920190088026900c804401348064012007,0x9cf09a2098c09760960094a091c08ee08d808c208ac089608800852082407f607c9079b076e0741072b071506ff06e906bc068e06610633060605d805ab057e05680552053c050e04e104b3048604590443041503e703b9038b035e0330030302d602a8027a024e022101f301c50198016b013d011000e400b60088005a002d0000) else (if page < 2 then (0x1840a204d008f1030814409bc40a204f008f1030814409f4409e049008f1028813c093840a204f024e1028813c09b9e06f02f813f3c0de051027e902c81440938a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070020a0030010004101e00e0060020fc07602f00fff01f80ec06ff80ec06e02ffe04101f807ff810407e02ffe04101f80de080fc06e02ffe04101f80ee080fc07602f8203f01d80deec0f603b00ddd81ec07602bbb01d80ac0377603d01d80ae6e1299b84766c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f6e03f01b809e040e2041018f102080c4023c4062029008f102080c405304062029008f101880b4023c4082031016c101880b4023c406202d014e202d0148046080c405a029e203101780478810406202f820310178047880c405e029c405e029008f101880bc05b880bc05a011,0xb8d0b5f0b310b030ad50aa70a790a4b0a1d09ee09bf09910962094c09360920090a08f408de08c808b2089c083807d40770070c06df06b106840656062805fa05cc059e05700542051304e404b504860470045a03f603c703980369033a030b02dd02af02810253022501f701c9019b016e0140011200e400b60088005b002d0000) else (0xbc84b6f2129bc847ef211dbc8466f2111f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee2141b884bee2129b8847ee2119e206f02780bff81c40de02fe206f03380bf881bc0ce04fe206f03580bf881bc0d604ffa07103680b7881b40ca02dfa0710368197881b40d602df206902480a7881a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f20710348197c81a40ce029f20690338127881a40ce029f2071034819ec2141b084bec212db084a6c211fb08476c2119b08447f81840be01ffe06102f816fe81840ba01dc205d0268077e81840ba04dc205d02a8077c8164092019f206102c8067c81840b2049f205902a8067c81640aa049c205902a8067c81840b2055f205902b8067c81640ae049e2061028804788144092011c205102480478814409a011,0x9b809a2098c09760960094a0934090608d808aa087c084e08380822080c07f607e007b207840756072806fa06cc069e06700642061405e605b8058a055c052e050004d204a404760448041a040403ee03d803c203ac03960380036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xe105082741234209d04c8247841820a104ff0828413e091e1050827c1334209f04c82477c13e09b047ef827c1360979f04d825c11fbe0a104f825e8413e097047ef828413e09ba104f826c11f4209f04d825f7414209d04ddd827c13a09bd9050826412f4209f04c825edc13e09904bf88344162091a104f824411f9e0af04f823f3c15e091047e7827c12208faf04f824411f9a0ad0468216b413a08d042e6824411a085ad048823410b3a091046821724122089042d4824411208599048822410b020710308106040f2061020c081e40e20418103c81c40c30207d0308106040fa079020c081f40f20618103e81e40e30207f0308106040fe071020c081fc0f20418103f81e40c30207f03c81c6040fe07d03cdfc2f37f0a0dfc23ffc0f607701fc081fc0f6077be8586fa141be8467e81ec0ea05dfe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bbc85c6f2161bc8506f212f,0xac00a910a620a330a0409d509a609770948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004b104820453042403f503c6039703680339030a02db02ac027d024e021f020901f301dd01af0180016a0154013e011000e200b4008600580042002c00160000) else (if page < 5 then (0x3e41b20c904cfc83841b2099e106c8324133e20e10688247c41a20c9048f08344192091f10688334123a20cd0648247c41a20cd064f8834419e091f1070834419fa20cf0648247c41a20cf064f7833c18e08fdf067831c11fde0d1067813f7c1a20cf027ef834419e0c7fd076837419be20e90688327841b20d1064e8833c1920c7cd064831410b0006082f81780b80580102020c105882870417a0a1020e082f4162041c105f82f4083820bf057827fe817c0bc05d82c815409abb055826c0777e0bb05580eef41760ab01dfb02f81700b7059029812dec0be05c02dc1640a601b5b829c12e037bf05b829c06f720b704b80dee416e0a701bdf82e416e037f105882a4123e20c105882a7c41620ad048f883041620adb105682a4123820b105682a7c41620af048f883041620afb105782a4123820b105782a7c41620af056e082c415e0adb105782b41537e0af055829fbc1620af053d882bc14e08fb105782ac11f620af055829eec15e0ad055f883a41620a9e905882a414f6e0af054829f841820a104cf08284132091,0xc5e0c2f0c000bd10ba20b730b440b150ae60ab70a880a590a2a09fb09cc099d096e093f091008e108b208830854082507ce079e076f0740071106e2068c065d062e05ff05a90553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x192049bf01fde80f6c40635e02fad016d580aea40534e027a5012cf807e7403b3601b9900ccb805e5402b220118f007c68036240130a0058083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083fc1c20c18083fc1e20e18083fc1f20c18083fc1f20e18083fc1fa0e18083fc1fa0f18083fc1fa0f98083c41d20b18083c41d20d1f107683a4163e20ed0748347c41de0e9068f883bc1da0b1f107783b41a30107883bc1dbe20ef07683a7fc1de0cf057f883bc19e0afff07883bc15ffe0f1077833ff41da0cd056f883b419a0adfd07883b415bf20e906482a7c41d20c9054fc83c41d20a98083841b20a1e106e83641430107083741b301070837c1a301070837c1b3c20df06e8367fc1be0cf04fff83841be09fff070837c19ffa0dd0668277f41c20dd04efe83841ba0cd,0x9b1099c09870972095d09480933091e090908f408df08ca08b508a0088b08760861084c08370822080d07f807c8079807680738070806d806a806780648061805e805b805880558052904fa04cb049c046d043d040e03df03b003810352032302f402c5029602670238020801d901a901790149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x7982a013c02800f79827804601efe07982700fc01cfc07982700f801cf807982700f001cf307802700e001cf307002700c001cf3067027009c01cf3066027009801cf3060027008001cf3057027005c01cf3056027005801cf3054027005001cf304e008c039e609e04e0078039e60ce04c0138031e60cc04c0130031e60c004c0100031e60ac04c00b0031e60a804c00a0031f80f303e004fe01e6078009f983c00e0013f30700180027e60ce027004fcc19804c009f98300080013f305700b8027e60ac016004fcc150028009f9827803c013f304e0070027e609800c004ff81e609003f0043f01e609003e0043e01e609003c0043cc1e00900380043cc1c00900300043cc19c0900270043cc1980900260043cc15c0900170043cc1580900160043cc1500900140043cc12002300879827812001e00879827012001c008798240026010e283138a044808207fc0fffa07df903cf981cfc40e3de06fed036f481a7840c3be05fdd02eec8167440a39604b,0xb8f0b530b240ae80aac0a700a3409f809bc09800944090808cc08900861082507e907ad0771073506f906ca069b066c063d060e05df05b005810552052304f404c50496045a041e03e203a6036a032e02f202b6027a023e020f01d3019701680152013c0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x3f81f00f303f01e3f01f00f303e01e3f81e60f003f01c3f01e60f003e01c3e01e60f003c01c3f81e60e003f0183f01e60e003e0183cc1e00e00380183e01e60ce03c013bcc1e00ce038013bf81e60cc03f0133f01e60cc03e0133e01e60cc03c0133cc1e00cc0380133cc1c00cc0300133f81e60c003f0103f01e60c003e0103e01e60c003c0103cc1e00c00380103cc1c00c00300103cc19c0c00270103cc1980c00260103f81e60ae03f00bbf01e60ae03e00bbe01e60ae03c00bbcc1e00ae03800bbcc1c00ae03000bbcc1980ae02600bbcc1800ae02000bbf81e60ac03f00b3f01e60ac03e00b3e01e60ac03c00b3cc1e00ac03800b3cc1c00ac03000b3cc1980ac02600b3cc1800ac02000b3cc15c0ac01700b3f81e60a803f00a3f01e60a803e00a3e01e60a803c00a3cc1e00a803800a3cc1c00a803000a3cc1980a802600a3cc1800a802000a3cc15c0a801700a3cc1580a801600a3f81e607e011fe03cc0f8023f807981e0047e60f0038008fcc19c04e011f98330098023f30600100047e60ae017008fcc15802c011f982a0050023fe07982780fc01efc07982780f801ef807982780f001ef307002780c001ef3066027809801ef3060027808001ef3057027805c01ef3056027805801e,0xe7e0e420e060dca0d8e0d520d160cda0c9e0c620c260bea0bae0b720b360afa0abe0a820a460a0a09ce09920956091a08de08a20866082a07ee07b20776073a06fe06c20686064a060e05d20596055a051e04e204a6046a042e03f203b603870358032902fa02cb029c026d023e020f01e001a40168012c00f000b40078003c0000) else (0x62822410b4a089042ca822410b1a089042c582161c10be40ea055f2075032fd03c81d7d81bc0d7b40d602bf606d035ef03681af781a40cfec0be05bbe05b025dd02d806ef81740b7dc0be057ea05902adb009d7009d5009fd02080f6080f405bf407a03bf407601df407602d8203d01df901c8067c80e4053c80a4033e40820398203900cc101c80a7c80e406fc80dc033c80dc05304072037ea015ea0259402bd407be8057b01b80cf280a404b680a404b5808e7011ca023aa01d00af4032015d804ee013a804eb006802f600d005f80340173803c00f3802400f7004801e3005c6007ed4757,0x733071106ef06cd06ab069606810660063f061e05fd05dc05bb059a057905580537051604f504d404b3049f048b047704560435041403f403d403b30392037103510330030f02ee02cd02ad028d026c025802440231021d020a01ea01c901a9019601830170014f0130011e010c00fa00da00bb009d007d005d003e002b00180000))) else (if page < 10 then (0x4001fe0f307702fa020fc07c037c19e0c004fc041e60c105202500833a03d00f807803b015006bb817c0b0057829811dd00e106f83741920c606250018008002080f8060020a0030010004101e00e005e0208f013c07c02000f806802d1e02f016c07c03b010007c02de80c105d82dc148094b802000e2068027812406002f8f017807c02000f806802d6004001840bc05c0280082000e106082f81780b804f81025c06e01f00c005e02a0135800c205e02e01600a0020b001e40e206102f01600a0020b802000e206c0340140061cc0d6067031c10dc50268127cc167f60f3f7079fa83cfcc1d7e60e7f3072f9836fcc1afe60d5fd05e82b6f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe41720a9b90548267e41820b9c105c8267041720a9f905c82dee416e099b905b82a7041720b7f405e02e01640a404a528256f414b72095b9052de82e6b414a085a905282167412a0859904a82171414a085c504a82171411a085a504682165411a085,0xbeb0bae0b570b0d0ab60a6d0a1709c0095c090508a1085807f4079d074606e2068b063405d00579053d051a050504f004db04c604b1049c04870472045d04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e4019b01860171015c01470132011000ee00cc00aa00880066004400220000) else (if page < 11 then (0x70237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cb0e2e0e603371637683900c9c08db20da02d6b03438330099cb41e00ea03801abab1cb41d406aaa808a043002800ddac1f0078e28338081c506703038a04e02071418004ee202eb8803ae202db88036ed60fe03f76b07e01f38a1bb7581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d41606d315fe61126e6012665f125e4d117e4c11764b116e2d10ce1a0fe6190fdff81e8fec3cfc885f73ac1f407ab804f8274132096044798320091e60ed06603041620ab04579827813809b0457982f817609f04e80ebcc1e00e906402a3cc1e00ef06702c4157fe0f306782bc13ff00f307803a4191f20f3074036016ffa0f30760370179e60e006c8320131dc0bb05802bc14c08ee606b032018e086,0xa0709d509890957092508f308c1088f085d082b07f907ba078807490724070106de06bb06980682066c06560640061b05f605de05c605ae0596057e0566054e0536051e050604ee04d604be04a6048e0476045e0446042e041603fe03e603cf03b803a1037c0333031102bb027f023601fa01b10175013900fd00c10085003c0000) else (0x1f80f306e8330139f00f30748320151f20f30708304133fa0f30708334183e60f0077833815dabc1e607f02f815009f7401e609e00f7983c01da0cc0567982b81580ab04570307981fc0de064017c001e40ec07403081780b805801c0082000fd079838018209cd5e0f3030817c0a801f8003f41e60f006282f01590007c83cc1e00b805476b08083040f8078e046af079f983801ba0cc04e7982f017609f01780b40570007e83cc1d80bce2030417ff00da06b035015c0780177983800d40660320182e008003881b80d604d0180046f808003e81d00d805c01e4b00e206501e00c005a02afc07203781a80cc06402700b8045c408f017808201f00d00665c06e01f00c005e023e204d823c05701c009804001f00d4b00e206501d80bc05b8209d04d026411930058022009004001a00a0030013cc1780b80520253fc1e60f106f02fa000ff079838017c09eff07983c419e0be04fd0018008003f81040780370107503681980cb0457203501980c805a02b01500440128781c80d4066032008a1207203501980c8022e405a02b015004401200500180090f011004801400600242404401200500180096103a00f007003201200528207401e00e006402400a7a03a505f02f007c03cf387460be05e00f8079d20dec164032e886f20b20196f434f05802a806002ade069e0b001845e21a83600b11708660d802c69c323053029004c024c6c5f905700bafd174415802cbf45d105400a32f18d4180040be812c01697e10007d03d010007a03a4ea26083d00e930c1e8074,0x11bd11811145110910cd1091104510130fd70f9b0f4f0ed20e880e3c0de50d9b0d5c0d370cfb0ca50c680c450bef0ba60b420aeb0a940a2509ce0984091308c9088d081e07e207a6075c071306af0673060405ba0570050104b7046d041603bf0374032902f802c7027c024b021901e7019c016a0138010600d400b0005700250000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x7101f40aa052827c135c402080ff8811e01f008003e019007002e5c06e01f00dc06002f01500a6c0080030816009e049010007ed30270039698130018b5009c04c0070031e60c505e02e0152085d604f026012e086f107682dc15e0a9b705782a4122085ee05f02c015e0aa0477f83cc1dc0de05f7c03cc17a08102080b7880f305e80b7801bc0c005f027c13809a04c025804169c1f80f303e7202d015006e02200c805c014004f307001800b405602a4b807c03701800bc05400e003f983c419c0be057827bf41e60ec06e02ef880f306702ffcc1e007003501980c9dac2000f306682ec0f9dac2000f306483040f1f80f30768330159fc0e006f83681ac0ced620f3fd07983b01c20bcd5e0f303e81740ac01dee06f033c19a0c6047013b880f305e02bc14e08d04576b079833c17c0810388187cc1c20c005b81c40d2040014e782f81600af055029bcc1e00bb04f0100063c5079830010a040f306702780810007f83f41e60f005d82b3cc19c0be05d82780594006001c408203e01e00e0041e60ce04f007bfc1e60ee06f033bfc1e60ee07082fa000f9079838416e099aa8085005001bcc18a04d024ff03cc19c09efe07e83e01e60e006e0300176080e203cc1c20dc04e8267e41e60d806402dc151e60c105881c005c010e060f303f81c40de064bf00f306082e012802c01470307981fc0de064027f98304123f20f30740360183e60cc05601f40e206dfc07982b013803de283cc1820be05b82b8151fe0fd079838018209cff07c83cc1920c1,0x118b1141111e10ba10560ff20fcd0fa80f690f200ee40ea80e6c0e230de70d9e0d6e0cf10cbf0c500c070ba30b5a0b1e0aee0aa50a590a0d09d109880970093408e80892083b07e2077f073606ed06b00681062a05e1057d054e051204d6048c045a042b03fc038c034202f902b00264020b01bf019d0161011800dc0085003c0000) else (if page < 14 then (0xec06803341940c40467603701a00cd0620233c01800b105602a0121e00c005882b8158090d8068032418c0c40447403401920c60620222000f907b03d01d00b88003fc1f40f6077037a000fd07d03d01b80bcf807003641ac0d404c7c03641ac0d40640263e01c00d906b0350191700a004c82581280889401a00600290130022f008003c81d80d0058e006e83681a80cc04e7e03801ba0da06a03334016009104702301117c0b005782a814c08eee05f02c015e0aa0534b00d803001680a8019d00d80648318188088e806c03401920c40447403601a00c906302236017009904b0250111a00a00488238118088d0058028012208c0446c02e014009904a0222000ff07d03d81bc0bede05f028013e0960476f02f814009f04d023ae01600a90530290111f00f007483981c80c8f807803a41cc0e40547602f01600ad0520233b01780ad0550290119f80f007683a81c80acf007683a81c80cc0567f83cc1e20e1067c001fe0f306782fbe41e60f106c02dff41e60f106e02efa81740ac055822bb01820ad0548233b584001f40f607703780fdc50648216aa007c02200f0025f810007f03b01840b603e01dc7007601f00e8064019d00e077804001e40e206702c00dfc419e0be0578298123c407e83c41820afe203c419e0af05502463c03e01b808003e01a008801f901a80c8037014809c02400a0025e02300f805b82000f205801c00dc04a02000ccb009a03c01800b4054024e282dc06f55005e01f0078012f008003e81e40ec06801c60010407c03c01c00c005e02a013008001d0007e83cc1e20ad9700f806e03001780a805200e,0x1294124b120211b91170112710de1094104a10000fb70f6e0f250edc0e920e480dff0db60d6d0d240cdb0c910c480bff0bb60b6d0b240adb0a920a4809ff09b6096d092408db08920849080007b7077b073e070206c6068a064e05f505d20593052f04e504cd0476042d03f003a6034202d3023b01e401c10182012b00a100640000) else (0x8c00dc04001900a004400f2e02080dc05e02a008801ef808003e81d00b603b00ec700b803c010007402800b9601c40d803b01780b40491c03d816c07802000e80523807d030808003a01400643809c01e008003c014006bc02000f207603a01600717c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008bc02000f207403401600717804001e40ec07403400e220050010004401c00c0044780bc03e010007c02c00e8f017807c02000f806801d2e03700c005e02a013003ae007103701b00d00500185c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d10018008002200e00600223005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800c88014006002000880300110007f83cc19e0c1057e282f01600ad0550216000fd07d03d01d80bb8003e41ec0f406482e38417009904b02501110007e83e81e80dc05df082f813e09a04b023b7017809d04d02501190007083781b80d00504001c20de06e03601a11802c00800320160044041f80f80780380181b80bc050027412808cbc05002741340940464041fc0f807803801810107f03f01f00e00607f03c01de0ea07302bbf81800bf05d02b813dc00c00508278138098c40520250118088042f402e01520a60520223a01700b00548290111d00b00548298148088,0x1488143113da1383132c12d5127e122711d01179112210cb1074101d0fc60f6f0f180ec10e6a0e130dbc0d650d0e0cb70c600c090bb20b5b0b040aad0a5609ff09a8095108fa08a3084c07f5079e074706f00699064f060605bc0572052904df0496044d040303b9036f032502dc0293024901ff01b6016d012400db009200490000))) else (if page < 16 then (0x27406b02d80f807803b005f1025011802c0104052019008f102fc11e04001fc0ae02000fdf010007d03d01e40b803cfe07e83e81f00f407003701800bc8c016006e02000e806402d1c01e008003a01a00c80338417809d04d02501197609f04e824410bc506682165804d01e00bc05a02a014f101820419401c40ce03701800a40494101d80c005a02000e802fcc1e20c005f02040fa079e204b80e206701f00bc05b1803c818408201d00c80225c04f01f00c005e02a0137f83f41f20f607702f81777c04001f40f206c03580ee3804d01e008003a01a00a4a006e03001680a404c008be02000fa07403881ac0772802480e00600290130092f008003c81d80e804901c4b409402a00d003801800b8e812805401a00700300176003f81f40c204f00e8047cc19e0c5058028012208cff07d03e41dc0c105bf101fa0f106082e01610007f83cc1e00be0574b00d803c01800b4047c20c905e82a4140099f307802b8158041018c001f20f307002e0131700ad0548298122088ec05e02b41520910466c03141700a004c8217cc17c0b704f826406d0007e83cc1c00bb04e50017608002080ec0411802c010403a01900460827c13209604a02225803b01780b405200ce203cc19c0ad04f4001fa0f306682efe41e60f106082a7cc1780a904c8217fc1e60f106082bf9815c0a8053821b9816c0ae053821b5816c09e04b821b880cf027e002000c205e02e014008203e01800823c05e01f00dc04001f00d0066c0080030817809e049010006630069024811407002000c80525804101680a804801d008c60092038010006402c014bc02000f207603881940710007f83cc1e00de067027e3006102b80dc04001900a58010006102e015c0a0020,0x13ca1373130f12ab125411e4118d113610ed10b1108e103710140fbd0f660f100eb90e620e0b0db50d5e0d070cb00c590c020bab0b540afd0aa60a500a0709bd0973092908e00897084d080407bb0772072906df0695064b060205b8057b053e050204c6048a044e041203d603b3033602d2026e020a01b3015c010500ae00570000) else (if page < 17 then (0x15500520110050027e41e60e807082e2aa044009e049018008003a011aa801900880280137e8ba20ec05d82bc058028e205f823c08003f816c07c02000fec032417009904b02163005801c0080032013e2038413e09d04b023b8419a0bb04f82741291c03e816c07602000e80679f1bb6300380100064026008f907983c4192099aa8049008802801355009e0110078012aa04400a004901800bc0400110064700c204d01e008003a0140067101e20cf05782b411de20ec05d82bc15a0a4d5e0da06b03500fe06102f8153cc1780b8056826410b55005e01100780122004f02480c0040019008803a5c04f01f00ec06002f016809bb51c0e5006802480c0052026008f0307201c80d406603250410006102f01540780380190090041c081e605a02b0153c41920b705782a41491002780c004001100600238814104001f40c202000e80338811d05401a006002901000640117c04001f40e206b02e00eec008003e81840aa0500248083fc1e20e106c027c1231e02f00f807602000f807402de00c004001d00d005002200e00600238810006082741332803881940700300148023841600910470230111c408f00f805e02000f8064017c20cf05f027c12c091e204780fe05b010007c033c406082e0102031d5c1c5042e5c079830415e0ad01d6d807981e40b2019dd80da06b03535783801a805f02a013c03fab819804cbf00ac0165f805400a357033809db081a8054db60da02d65c06001032e02e80758d016c036c680ae0176d907003680c005ad600ce0660138099c409404600b00300148080032008,0x122d11ee11b2114c110d10b410430ffa0fb00f660f1d0ec60eae0e640e280de90daa0d370cd30c890c400bda0b910b520aee0a8a0a720a1b09cf0951091208c90872080e079d074606e20699063505ba057d052604dd0479043003d9039c0377032b02ec02ba0261023c021701f201cd01a80183015e0139011400ef00b000710000) else (0xbc02000fa07903380dc053c409701c40d603e01780a65803b01800b4048011005cb00fa06b01d80c005a0249601c40d603b01800b4049e20ee05f02ec15e0ad0535e010007d03c815c06e019bc02000fe07903a01a006f3c09204501c00c005a0290100074032011c680f605f02e016409601b7141f20f3020f983c0198061028813f5785801e608003e81840bc0500100067cc1e00a80480104063f20f306482a4133e60ae05602a0082031c004001840bc04f024810407c03c0100067cc1e00ae02080c4023c0c1f80f303881b40cc064dc05001f00c005e026010004401c008e283cc1c20cf06603201600af00871707f03cc0e206f027f0833417809d04a024700100071034013c09204101f00c005e020f3057013c02200f00244009e04901800bc040019008fa02f01700b2056826410b18030815407002000c8023880f9048f100e806102a80f004801f00cd540e200c005e02d00f80740331c01d80b404001d00c802e5803b01800b404801d005c041f20f305601f00c002ce203f41e80dc06682b414808ce205f823c07f038817807c027010007f8812808c01840920300148080033b80bc04e8268128091ff07c83cc1e20be057f983c015c0a802080c65c07103580f8076030017809a50071033810406e0290125540148064014009aa811804c00e0060029013008003201600a002a000c205e02b814006e02000c8052800e006002000c80580280110070022aa04400a0030017808003a0110045f010007d036015409a03ce205040ae0410130080032014f806002f015009804001f00d005801dc403f81f4041e60e00300100021780ad05502a412208ce204a023005802480c005202000cfc832416e0af0548290111760af056829012208cbf45d109402b015003701800980118d015c0a801b809f1b174415c0a801b809eaa009c01a00a004e3405702b007602bafc09000857e0798240021c408c80c005a024010007403200c,0x164415ed1596153f14e81491143b13e4138d130412ab127b123211b21169112d10e4105a10110fb80f3c0ecb0e7f0e360dac0d630cff0ca90c520c2f0bcb0b650b0e0ab70a6009fc097e090d08c4087b083207ce07770738069e062e05b2053f04e80484040903d9039d035402e3028d024401d101920146010700c800a300710000)))) else (if page < 21 then (if page < 19 then (0xf305f02ec15e0ad01d7982f816e0af05480dbc419e0bb05782981239e0c105b82bc1540a9ff07882ec15e0ad0535d828013e09d04602165007903280c00520268c016008201d00c805a5006801b80bc05a029ff07883b01d00e1067df010007d03d015403bfa0f306e03301760acf906482a414c0a40444700b804100e806803374813809000e00432416e09f04e82672f03001200400085d204f024003c010ba4098048006002174813c09c00f0072e9027013001c00c6682ec15e0ad054f3f07e03c00f8070e820f005401c0051c407883841820afe203f41c20c104cf101e20e1060827ff41e60f10708337880e106082c381808e5c0ae03901b80c803e01b80c005e02d0090038009fc0f006001fc0e206b02f014008203e0180082f008003c81d00d006002d015009003800c004b0010007103701b00a004101f00f00700308c04200700280100074032016008001800955025c06e03380f8076030017803800980080037010407c030017809804000ea082ec10007d036013408203b00e8066000e206e034013407c030017809801de807c03b01800b405402000e80680192808c02dc0d003701800a40400190044001e40e806803081780b005001c00827412c03d00f807603001680900177809402dc10007903280dc060029e406a03200dc05e02700900280090004101f00e005a01d00d00500230007d03c819c06e0300148092fc08003f81d80da06b01f00ee2007103080c00400110070022fc03b01780ad0460104062011bf02000fe07603701ac07c03b9700f8076030017809802200b8801c40c203000f804401c00cb002000fa06102f016004001d9701b808203e01780a802200e8003e81d00b603b01000740292e03881ac07c03b01800bc01d100278124060029010004401d0006102c013407801d00a00463806102d80ec04001d00a4400a002d010004401c0089401e40920300148090011f20e106082f817809f02047807c02000f805801a00b,0x168c164315fa15b11568151f14d6148c144213f813af1365131c12d31289124a120e11cf11901151111210d31097105810190fdc0f9f0f620f260ef60ede0e390da20d0a0c800bf50b750af80a7a09fd098109030886081507a4073506c5066205fe059a053404d0046c040803a4034002dd0279021501b2015b010400ad00570000) else (if page < 20 then (0x6001fc0e206702f014008203e0180082e012804001c40d806501c00a402200dae03400ec07003701800bc05a0290074a023009801800a404c02000c80580232407803001680a804802000880380197808c02dc100079034016006e02000cf102f811c04001f40c20250100077e816c07c03c01d80a804001d00cc001fc0fa07403701b00bc03b01bd5409700f806e02f01500a4022004aa812801c00c00520260120044015c40bc04601000790308080032008e205e0150079038816008203e014c001e40c205e028012405202000ce0010407c030010007403200f003f102000f1068010405e02d0148083000e804101f00c806002400e8067d00f807603001680a803e01d008d401a00c204901800a40320110076001e40e206e028010407c03c014ce01d406002d015008003a01a00660010407c03c0148098048019008df025808003e81ac076030016d54088014009e02d01480800237004001e40e206c03080a402300079038812406002901000665c07103380f806e03001780aaf811c04001f40b603b0100076f812c03e81e80e204101680aaec0fe07903880ec06e02f014e0010407c03000e806402c0089d01fc0d603e01d80b403528038812407002901200465003701800a4048019003cb00d8030016809003a0119401c409203701780a402328034012406e02f0148046c008003081540a001d00cca009203701800bc0520248e017007602000f80740191c01d808003a014008802e3803b0100074032011005c700fa04d0100074028011b801f40e206e03401400611c04e01840b603b00e8067fc1e20c105e02dc160040e2047808201f00d006401d1c02680ec04001d00c802e8207902a80f006402400cde00fe07d03c8160070037bc02000fe07903a016006f7803c81d00e206102480e23805c02080ec03e01d00cc600b0037010007c032014be02000fa074030816c0777807c01f40f206102b80de3005802b80dc04001900a71028208003e819406002d8e01840aa03b010007c03b000710370124052026008dc00fa071034014008202dbe02000fa06c02a8077cc1e00ac0540104063e80bc05902a4132085,0x1887180a178c170f169116151597152614b7144713d4136112f0127f120f119f112e10be104f0fdf0f6f0eff0e8f0e2b0dc50d610cfe0c9a0c360bd20b6f0b0c0ab50a5e0a0709b00959090208ab085407fd07a6074f06f806a1064a05f4059d054604ef0498044103ea0393033c02e5028e023701e00189013300dc009200490000) else (0x8c01e40c202000c8058011fe0fd06082e014009f0205c010007903881b80a0030014df805602a008203188018409a030016808002200ea003000f206102080f8078020d006782bc15a0910460222c008003081700b004f0104a009203701800bc05a0298e01f40c202d01000740340118003e81e40c205e028013405a019c680ae05401040631e01f008003e0130075f82f008003f81f40f207203701900bc05401f00e00440129401e4092030014809000f7c04001f40f206c02d8106000fa079024811408203e0180074033c4080030414118030812405202000e8066f012804001e40ec06701800a404d0006102f014009a02d00e80671a030417e0360176b032e871410b7804001f40f206802c00e31a02b8158041018c001820be05682a40811c02e008003a01a0064600b00380100064028007f405e02dc1640ad0548253880ff07083041411803c815406e02000f8067701b40d0067033418808c04565c05d02b815802bbf40a504280b00516e08003c819407803701900c0052014e203001000790328104060029e203000f207403401240820300100064029800ac04e010007a03b9700f807603001780b404c00eaa81c409702140dc03e01800bc01d4103681940780380190052dc14009f04c822010bac038a085032df80e203cc17be60bc05b82a413a085bb05802b41540a40464600b00490208074032011c0048016009e04902080f806002000c804401d8005802080f806002000e8064011fe0f905f02e016e0b204b00daaa013c05e00f0024a00de06701c00c00520249601b007803001680a4019a00c5058024411c085c680b6057010407f8d016c0ae054009f141700b605802b8152085e2a0fe07e01f00e206f017d040d004901c00c005202000c805b8183a81cc0e403501980c92006e02800f807602f016808003a0110076002000f206802c010407c03c010006401155028206801e00ec07003701680a4023800bb04001f40aa04101d808003a01a,0x169c164515ef158b154c14e81484142e13d71380131c12ac126d12231164110d10b6103910090fb20f410ede0e9f0e6d0e160dd70d8d0d430cec0c960c590c020b9f0b600b210aa40a4009b5096c09080895083e07f507c30791074806ff06a8061105a1053e04ff04a80451040803c9038a033402db026a0211018700fd007d0000))) else (if page < 23 then (if page < 22 then (0x35783cc1c007902d01640a94006001fc0f204101d80dc06180080034010406002d0148080011c406082e016009e04e0260121820b805682a414c088aa812c03600f0076030016803000d4104001e40e206701b80c0053da0b105702ac115fa0e106082f81700a002071007e01fe407083201820be05802a4140088020460092037010007c032014e806082dc15e0a90526001b008203b01780b4052020b802000f2071027812406002ffa07903881840920380100076a010007902480e006002901000666e09801b80c005202600f8064023c405f82bfd817c0b7053025806dc407b02f815e0a904b7101bc09f04d025811d100308124060019008803afd02b01500410188047880f305e80738814104001e40c205501e00e004001d8e017008202000e805001955038814101f00f006002f010007c0090107c83c4180011bc02000fe0790308154070037a082000c205502800f00700320120083880bf05ede010007f03c81600aa03801bd8010006102f01540a0020e202fc13fc407f82fffc1e60ee06782f813f7e04001fc0f406e027810403f8004f02080f8078038018008003e013c002080f807803801800bc0460200077030bc03f01f00f00390124033fe0fc07d03e01ec0e006f033c1800bee2050008203e01e00e005e020008c400e2061018007402200c0045d006e030411801c00c634057027808203faaa0f006601c0099740120010ba009800c5d004f007ae80270039fc0fc07c8300023740b4e022ba45a90115d22d3827804401eff07e83d01c20dc05df083701b00cf04f8247e01e00e406402e01600a90520222fd02b012004101880be000fa07902b80dc04001900a5540e204bc06002d00e80640232e03f81ac07603701800bc053e80c105c02c815a0a904a65c09702e815c0ac03700f806000e,0x14be146514011391132d12e41271120d11d1117b115810db1084103b0fd80f740f120ea20e310e0e0dc50d7b0d310cda0c8e0c5e0be00b890b090acc0a6809ea09c70963090c08e908c6087d0819079c071f06b9063c05cb0567051b04dc049d04780453042e040903cd03a80383034402fb02b2024201f60193012d00c900730000) else (0xafc5550095802aa8240024010a0030010007f02080ec070020f0068030015c0a8050024411c088ff07e83c41dc0e806783370010007903881b80d0061028012408203e0185c010007903881b80a0041014d401a00b005001c00c005202000c804401d5007f03c812408203801800a4040019b005001c00c004001900a004401c0089701b807c02f01500a401d9702220ba05702b00c804f01d80dc03a0120088012c008003081780b005000ec001840bc05b02800ec04001d00a6002000a004101e00e006002000880380112e033813c07c03001780a401d2c036013407803001680a403bdc0e1068033c1940c6057827ee8047013c09c04c017008203bfe07e03e41e00410180080023c408c82000fa06101800a404c02000e8023b01780bb05802bc15a0a48e01f40c203c0100074034014bf45d105602a004b2e03880f805e02a013003b8807d03c815404001f00e80663804d01d808003e01d00a7101fe0f3060813b8183f01e607d03881b40cdfe0f9060813b1b174415c0a802080c78814002080f0060020e0617007f03c00d806802080bf1a04a015006802080dc05e024a003701680a402200e006001f880fa05782b41358007f0280104078038018008002200e0047e83341780ad05502901196003e81840bc0580208077000fa07903b016008203e01e00e00612801b80bc05202400880237816e0a004f826811d8008003f81d80dc05e02080f80600208003fc1e60be04f007af808003e81c40ca05c01e5f416e08003c81d00b003c01b80c804001900a4400e2061018008003a011006001f8811e01f008003e01d008801e3806102d80ec04001d0067101820ae05602a0140090d003801800a404802000880380180088c01e4092037010007c032008aa811002800c004001700880200099781620a9048010005c010a003b018008003a019008803801755038812e09400c005e029008801a2006102680c004001d008801ff41f20f607403063804d01d808003a01a00ceaf07f03800c205f02a013f88140060010407803001070307801c3880f105702b4153c407882bc15a0a9,0x180c17e717a8174416d4167e15e7158314f9147c140013a9130212ab123b11b1114d10e9108610200fbd0f320edc0e780e390de20d7e0d270cea0c910c620c160bcc0b660b000a9e0a6109d70981092a08ad0856080d0790074606ef065705e60582052b04d4045803f40381032802b9024601e201a6014f00f6009f007a003d0000)) else (if page < 24 then (0x15541e60ac0165540e203cc15e09e04e8214080030016007c032011e203cc1c00df06002f017009f04e8144080011e203cc1bc0c005f02f016e0ab04f8274134096030810007c019f3070030017c0bb05b817c081c407c83cc1c00c005b82ac13a09a04b810007c019aa81c409604a005a0290130047cc1c00c005f02dc08003fd5e11c08c03cc13806102c80ec06e01d00cf983801800b704f0103cc1e20c005d81840ba04000ed801e60c005c01840bc05c0280103cc1c00c005b827813a040f8076030016809004001f00b004401c00baa811104280ec06e03001680a4048011e060f3037819009e02fed61c4079833c102079030c001e40e206c03081780a00300148080033e6021e061c507981f40f2064027812407603701800bc01df80f807983c0102041bf20fc07c03cc1e00c005702000dc04101f00ec06fabc1fe0f307802ec158081020f030a083cc17607d03c81c408203b01b80b7880f306002b815004f02000c005a0190057f83cc1c20ce05f02b813fc407982c412208503f813c08003c0178068033fc0f8079838419c0be05e02ec16e0b0055028013e091045021408003c01d80dfcc1780b80448217e01e60d106782e01620ae05602981480910185d10e203cc17b7e43880fe079838414009f048823011007f020dd10e203f81e60de06702f014009f04a024411808503f8107cc1780b80468217880f305e8240021c0c2fc0f304001fc0f206e032017807c03bf406082ec16e0a004f827410ba1c1fa0f305e02740e206d016eaf0bf03f81e608003f81f40c805402780fbf41e60f107082775783cc1c00608003f41e60e105e0277f41e60e106082f013bc0c2fc1780b803cc0fe07903b01c40d803e01d80e0061c507e83cc1e00bd05882b815808003c80ec05ddac1e60f006282f015808103c81c65007103281040700290137883341760b0056821ae8155038811e08c030414205801f007002c011f106683041760ad046021afc02a0130090040014008203e01c007803a019d5e0f006d03581a8070ba009801b808802e00a002648244114089b00090017807c02400f0027101e20af0568246bf00dc0320170050012e8030414201c00c5d0060828403c01cd5c1c4077029809c02e016007bb01760b0056823010dd00bb05c02b41520a4048821a000ff072035019e0be05be482a4114089,0x1ac11a8f19e8195018841821177c171616c0163315ea1587151614c0143813b8136c13131289127411cd118410dd10770fea0f5f0f090e710d720d360c9f0c6d0bd30b120ad60a990a0c09a9094308b6087a084807fe07b50701066905f6059f055604bc046603cc0380032702f8029f0262021601d70198013200e90086002f0000) else (0xe203cc1880c105f02f01760b805802a014809c04a8240118088042810003c01900a0046ec1600af0568290119c407f03e01e60f0070031015009c044020005001900a00478812807e03cc1e00ae05402000d002900e8064022004e203f81f80f305400a38811907e03e01e60f007003101580a804e02301140800248064028011fc079833015807101800b003a019008f1025812803901c40c803001680a402400a0040012380f307803801980ac03800f003a019fe07c03cc1e00e005602a010004901b8064028011f307802b0150031008de02500fe07c03cc1e00ac05402000920370180066500f807983c01580a803c012407003000cf101e60c1054829010a019008fe03cc1e00e0066831015809c046022b880fe07e03cc13801ce203f01f00f3078027010006c03401840bc05000c80538812e07f03cc1e00e00570180054026008fe03cc1e00dc066831015808c0454701e60ac01d8074034019008801b8817808c02000f20680308080033fa0cd06082b415208cb802000e206c03401840600118c03e01e60e002480e0032014008f0833c1820be04f825811d1c07983b01880ac046022807801d00d0064028011e203cc14808500f806402355038803c00f80740320110027101e60a404e8214032011e2047804001f00c8044017c409d04a02300f8079838010a06002c80f80780300148088032011aaa1c407c03cc1e00c005400f8060019008f9830015003e01d808c032011,0x10c80fae0f650ea60df40daa0cc40c470ba20b240a800a370992090708a3082607dc072a069f062f05be054d050404a0042f03d9033402dd0277022001c900f000630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1569 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9150 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000008000000000012590101101021112000000000000000010000000042120000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9151 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9151 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9151 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9151 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9151 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9151 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9151 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9151 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9151 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9151 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9151 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9151 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9151 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9151 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9151 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9151 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9151 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9151 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9151 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9151 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9151 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9151 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9151 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9151 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 33, refAt (1536+i.val)<9151 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1569) : refAt i<9151 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9151, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1569) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9151, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1569
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1070147c28340e89025d852e80976063a025d82ad809760962025d83f4809760bae025d82aa80976086e025d82ac8097617b6025d8263809760986025d826280976103a025d843480976148a025d84818097605aa025d8611809761872025d8001809760e6e025d802a809761876025d80f5809761136025d81e88097612a6025d84e280ff203d703ff00f5c051c07f50177823b805de05be017780f8805de0aae0177824f805de09aa017782eb805de09a201778265805de08ea017783cd805de047a01778262805de05ca01778336805de041a01778114805de05c60177817c805de0ab601778258805de0fd2017782aa805de086e017785ed805de09a601778264805de048a01778179805de15e2017780bb807ae14ba01eb818e807ae049e01eb8522807ae120601eb816a807ae0d7a01eb8611807ae187201eb8001807ae0e6e01eb8018807ae00aa01eb80f5809760a32025d81078097604ae025d814980976051e025d837e80976165a025d816e809760e7a025d800a8097607d6025d844d80fa2049f031d0127c155c049f049f0127c1354049f05d70127c1344049f04cb0127c1e6c049f023d0127c0b8c049f05550127c10dc049f0bdb0127c07b4049f02c70127c0b3c049f0c230127c30e4049f00030127c1cdc049f024f012ec0f4404bb089b01e94093e00f2024f82ac8093e0aaa024f85ed8093e098e024f82618093e098a024f840e8093e10d2024f82a78093e0192024f80218093e0cf2024f860f8093e16ae024f85068254a03db055500f6c10dc03db02e500f6c2f6c03db04c500f6c132c03db04c300f6c132403db06ed00f6c1af403db020f00f6c146403db0c1300f6c00c403db005500f6c07ac03db03a700f6c30f403db08cd05a4407ae086e01eb85ed807ae098e01eb8262807ae098601eb856f807ae029201eb84db8175202ef047700bbc0b7c02ef055700bbc127c02ef04d500bbc175c02ef04d100bbc132c02ef047500bbc1e6c02ef023d00bbc131402ef02e500bbc19b402ef020d00bbc08a402ef02f500bbc0b8c02ef02f900bbc155402ef043700bbc156402ef02d700bbc2f6c02ef04c700bbc130c02ef081d00bbc133402ef031500bbc132402ef01fb00bbc093c02ef01ed00bbc07ac02ef05e900bbc1ee402ef07c100bbc308c02ef0c3900bbc1bb402ef06bd00bbc1c3402ef000300bbc1cdc02ef003100bbc015402ef007900bbc05dc04bb020f012ec146404bb0501012ec2abc04bb05df012ec15fc04bb0ad3012ec040c04bb08cf012ec1cbc04bb0813012ec2e2404bb0015012ec18fc04bb00c9012ec27b404bb09b905514083e098a020f82658083e0da6020f836a8083e04aa04d880a4c2f6c02930adf00a4c052407ed020d82ad808360962020d82eb8083609aa020d826980836163a020d82f78083603ca024480f8c156c03e304b100f8c155c03e3049f00f8c1fa403e305d700f8c155403e3043700f8c0b9403e3047700f8c11d403e304d500f8c134c03e304d100f8c131403e304cb00f8c130c03e304c900f8c086403e3022100f8c083403e3023d00f8c19b403e3020f00f8c143403e307c500f8c136403e3050f00f8c091403e301f1012ec079404bb0785012ec29f404bb0a45012ec0c7404bb02c7012ec1bb404bb06bd012ec1b5404bb0519012ec30dc1825020f823a8083e098a020f81728083e0aae020f824f8083e09aa020f82eb8083e09a2020f81068083e047a020f83368083e05c6020f81108083e0432020f817c8083e0aaa020f823b8083e0996020f82618083e0992020f8107809760422025d82f480976059e025d818e809760dda025d8617809760d7a025d828c809760da6025d836a8097604aa04d88108c1554042304370108c1564042302d70108c11dc04230bdb0108c1334042303150108c1324042306070108c1adc04230c250108c308c04230c390108c000c042307370108c00fc042300550108c01ac042309ad0108c303c04230c310108c105c04230c350108c20bc1865020f81108083e0432020f817c8083e0ab6020f82588083e0aae020f824f8083e0fd2020f82eb8083e0aaa020f821b8083e17b6020f826a8083e09a6020f82668083e0996020f82648083e03f6020f82718083e1206020f816a8083e063a020f835e8083e0c0e020f835b8083e1846020f861c8083e0006020f839b8083e007e020f802a8083e02ee020f86078083e1856020f81738083e0a32020f81228083e041e021183618084605220211814781b4a041b02210106c0864041b02f90106c156c041b04b10106c155c041b049f0106c1fa4041b05d70106c1554041b04370106c11dc041b04750106c2f6c041b04d50106c134c041b04cd0106c1314041b04cb0106c1324041b02ef0106c08e4041b02110106c084c041b020d012ec091404bb02e7012ec145404bb07c5012ec09740d8b01fb0362c138c0d8b09030362c30440d8b02d50362c1b141887031d0621c1af4188704d90621c181c188706b70621c308c18870c390621c0a3c188706d50621c303c188705190621c015c18870adf0614409760442025d810c8097605f2025d82eb809760aaa025d817280976098e025d8262809760996025d8261809760992025d8621809760bd2025d816780976063a025d8127809760dda025d8617809760d7a025d8362809760a32025d8323809760da6025d812e81b52188705550621c1334188704c90621c181c188706b70621c309418870c230621c30e418870c0f0621c000c188700570621c1f5418870c3501df41f160bae07c582aa81f16086e07c582ab81f1605ca07c5823b81f1608ea07c5826981f16098a07c5826581f16098607c5826481f160a1a07c5831281f1609fe07c583e28310e09b20c4383018310e063a0c4383768310e0d7a0c43836a8310e0a320c43861b8304a18830c270620c156c188304cf0620c155c188304eb0620c11ec188304810620c121c188302e10620c12c41883049f0620c1fa4188305d70620c303418830c090620c0b7c1881) (ReplayFast.packedGroup 3 0xb382ad802ce0ab200b382ab802ce05ca00b3816b802ce08ee00b3823a802ce17b600b3826a802ce09a200b38267802ce098a00b38265802ce0bae00b3824f802ce09d600b38258802ce05c200b38243802ce090200b3823d802ce184e00b38620802ce05f200b380f8802ce0f3600b3811e802ce05c600b38336802ce041a00b38114802ce02ee00b38173802ce048600b380f2802ce0d7200b3852e802ce061e00b3818e802ce04ba00b380f6802ce049e00b38163802ce059e00b3805980a3e1846028f861c80a3e0006028f839b80a3e007e028f80b080a3e051e0291844d80a4616a603f48147c131c051f04c30147c1314051f081d0147c21a4051f054f0147c0f44051f03f30147c254c051f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41900bbc155402ef043700bbc156c02ef055900bbc155c02ef0bdb00bbc131c02ef04c500bbc130c02ef080d00bbc0e1402ef03a900bbc0f6402ef03db00bbc151c02ef0abb00bbc000c02ef010700bbc152c02ef0bf700bbc2d9402ef08a700bbc203c02ef057d00bbc2af402ef01290464402ce181a00b38604802ce05be00b382aa802ce086e) (ReplayFast.packedGroup 0 0x2ef))))
def a0 : List (Nat × Nat) := [(89,0x7101e60c10520214032011), (164,0x3e01e60f005402000d204901c00c0052019), (187,0xe203cc1e00e006002a010004000f0074032011), (245,0x3f81f00f307801f80d2029), (248,0x3880f306203041620af05402701180880428064028011), (262,0x3880f306082b81580a804f825c12008a), (263,0x3cc1d00d80648310110086), (264,0x1c407f03f01e60f007003101580a804e023010a03000c8058028011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f82678093e094a024f856381bca037b034b00dec0e5c037b064500dec1534037b054900dec1624037b053f00dec14ec037b0a9700dec14dc037b0b7f00dec0ea4037b000300dec1064037b055500dec10dc037b055900dec155c037b02d700dec11dc037b047500dec2f6c037b009f00dec18e4037b083d00dec26b4037b0b8f00dec159c037b073700dec0124037b005503724050e05be014382ab8050e17b6014380de8050e11ca014380a18093e094a024f82f18093e058a024f816682d620287024f00a1c050c06ed01bd82aa806f6086e01bd82ab806f6037a025d812e80a4601b60291806c80a4601be0291814880a4e06ce029381bb80a4e0ffa0293818281aba052305590148c19f405230c010148c155c052305550148c0b94052302d70148c2f6c052304190148c26b40523077f0148c18840523028f0148c000c0523009b0148c1ff4052309c30148c0c1405230b970148c1abc0523053b0148c15940523053f0148c2134052305430148c177c0523054b02a340a3e0c8a028f82a680a3e0a92028f82a280a3e0a82028f82c580a3e068a028f854b80a3e0a6e0b7e812ec156404bb0447012ec19f404bb055b012ec2f6c04bb0645012ec153404bb0549012ec151404bb0541012ec1eb404bb0aab012ec2c1c04bb031d012ec2b4404bb009b012ec1a0c04bb03b1012ec0dfc04bb03a7012ec2a6404bb0abb012ec0a9c09fd01bd82ac806f6088e01bd82ad806f617b601bd8322806f60a9a01bd82a4806f60a8a01bd82a0806f6028601bd80de809760f5a025d858380976063a025d80d98097615a2025d804d809760d0603b280dec1064037b055900dec19f4037b0c0100dec1554037b02d700dec2f6c037b064500dec1534037b054900dec1514037b054100dec036c037b00d900dec26b4037b077f00dec1884037b017700dec162c037b034500dec2a5c037b053705bf405de0ab2017785ed805de01b6017784d6805de01be0177806c805de0cfa01778600805de0aae017782aa805de05ca01778322805de0a9a017782a4805de0a8a017782a0805de062a01778001805de0136017783fe805de138601778089805de014e017785c7805de0cb6017785cb805de111e0177829b805de10d60177832e805de05a2068280a1c19140287054d00a1c15240287054500a1c15040287053d00a1c15640287067d00a1c300402870a9500a1c111c0287055500a1c10dc0287055700a1c0b94028702d700a1c11dc0287047500a1c2f6c028704c700a1c13140287031500a1c130c028704c900a1c0d0402870a9b00a1c0d9c0287057700a1c14ec0287000300a1c026c02870b7f00a1c14fc028700d300a1c150c028700d900a1c037c028700e700a1c151c0287080100a1c24bc0287054b00a1c042c0287011300a1c04f40287014300bbc177c02ef057d00bbc212402ef080f00bbc1ffc02ef056700bbc2e3c02ef004904fc4043e0166010f86068043e1812010f82ac8043e0aae010f81728043e17b6010f80bb8043e03da010f8087806f606da01bd81b3806f606e601bd81bb806f60cfa01bd8223806f6000601bd853a806f6037601bd806c806f6030609e88087c0b94021f05570087c07b4021f05550087c10dc021f05590087c0b5c021f0bdb0087c0c54021f044b0087c06f4021f067d0087c3004021f028f0087c0974021f03b10087c0d54021f00030087c026c021f09c30087c034c021f0a1f0087c008c021f00250087c036c021f010f0148c26b4052309a702d540a3e0ab2028f833e80a3e1802028f822580a3e0aaa028f821b80a3e17b6028f81d680a3e0006028f804d80a3e01a6028f850f80a3e01b2028f806f80a3e01ce0c04812ec19f404bb0419012ec156404bb044b012ec155404bb0437012ec2f6c04bb0315012ec29d404bb01bb012ec045c04bb00db012ec036404bb0acd012ec21c404bb098f012ec26b404bb09a7012ec1dfc0b5501bd8172806f60aae01bd80f6806f60ab601bd81c2806f6075201bd81ec806f607ba01bd855d806f6000601bd85f5806f617ee01bc80f6c129403db0ac703dc406f6101a01bd82a3806f60a9601bd82ef806f6109a01bd820c806f60ab201bd8225806f60aaa01bd821b806f60ab601bd85ed806f6022e01bd839d806f6007e01bd8094806f60e6201bd83b2806f6002a01bd818e806f6036201bd832680f5202ef00b300bbc303402ef0c0900bbc0b5c02ef01ed00bbc06f402ef024f00bbc0f6402ef03db00bbc05dc04bb01b701ee4093e0832024f82ac8093e0896024f816f8093e0aaa024f821b8093e08ee024f823a8093e17b6024f833e8093e11ca024f80698093e1806024f806d8093e01b2024f84d68093e0efe056680dec1564037b0bdb00dec0db4037b036700dec0dd4037b037300dec0ddc037b067d00dec111c037b000300dec06f4049f01170127c051c140901ed816f807b60aaa01ed821b807b60ab601ed82ac807b60aae01ed8172807b617b601ed8322807b60a9a01ed82a4807b60a8a01ed82a0807b60a7a01ed8252807b60f7201ed818e807b603da024f81b68093e0682024f81b28093e159e024f81b38093e06ea024f81b98093e11ca024f83d68093e152a024f82de8093e0006024f80838093e01ae024f806c8093e0aee024f81708093e0e6e024f85bf82c5a03db055700f6c129403db02e500f6c1ee403db031d00f6c0b7c03db055b00f6c156403db055500f6c2f6c03db017700f6c19f403db08e500f6c1eb403db0c0100f6c036403db00df00f6c07b4049f03ad0127c000c049f07fd0127c24bc049f03050127c0c340a1101ed85ed807b60aaa01ed820c807b60ab201ed82ad807b60f5a01ed806c807b60efe01ed806d807b6135a01ed809a807b601be01ed833e807b605be01ed821b807b6098e01ed818a807b6134e01ed83c1807b6101e01ed80f68093e020e024f81a98093e075e024f82d58093e021e07fc80f6c0b9403db04c500f6c130c03db0b9b00f6c26d403db053f00f6c15f403db054300f6c152c0a8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x570148c01ec052308330148c210405230b110148c1f54052302dd0148c0f5c052303c70148c216c0771019381a58064e072e019383228064e0a9a019382a48064e0b120193829f8064e0a760193854b8064e0a6e019385bf8064e101a019382a38064e0a96019382ef8064e0006019382ac8064e0aae019382aa8064e08ee0193823a8064e17b60193818a8064e09920193801f8064e00aa019380c980a46135a029182b380a460092029184de80a460dca029183ea80a46084a0291818680a4607720291812780a4607ba0291809e80a4610920291812e80a4607be0291816881a0a04bb0419012ec156404bb044b012ec155404bb0bdb012ec1f8c04bb0a89012ec062404bb064103fc4093e09a2) (ReplayFast.packedGroup 2 0x327034b00c9c0e5c0327064500c9c15340327054900c9c16240327053f00c9c14ec03270a9700c9c14dc03270b7f00c9c000c0327041900c9c15640327044b00c9c15540327043700c9c155c03270bdb00c9c064c0523077f0148c1cdc052306210148c029c052309ad0148c002c052300350148c00f40523))))
def a1 : List (Nat × Nat) := [(135,0xe203cc1c00a80520214032011), (161,0x7101e60e106002a01380850208078032011), (187,0x38814107983c41c20c005401e408202900e8064022004), (201,0x1c407983c41c20c005f02140800300148074032011), (222,0x7101e60e106002a010a0710200074032011), (246,0x7c83cc1e20e006002dc130011), (295,0x3e41e60f1074030016e011), (302,0x35787102f80f3078830017c07d03c81ac03a019), (327,0x55507982a0050022)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a10052c02cc014b008d0052c1554014b00a70052c01cc014b07050052c0c34014b001d0052c1b04014b06450052c1534014b05490052c1514014b05410052c14f4014b041f0052c2a54014b00a90052c1564014b04470052c2f6c014b04370052c19f4014b00d30052c060c014b00e10052c0364014b0c090052c0d04014b0a9b0052c2b3c014b05770052c0dac014b05bd0052c2dfc014b02170052c0b84014b058d0052c1dfc014b07890052c1884014b05190052c23ec014b08930052c10bc014b03770052c06e40ea90073833e801ce05b2007385e3801ce13860ace800ec1554003b004f000ec0bdc003b0645000ec1534003b0549000ec1514003b0541000ec14f4003b041f000ec2a54003b0557000ec02a4003b00a7000ec0bbc003b0313000ec02cc003b0559000ec0234003b0447000ec2f6c003b0437000ec19f4003b00d3000ec060c003b0169000ec038c003b00d9000ec036c003b010f000ec1284003b0c0d000ec3024003b02df000ec156c003b02d7000ec1354003b04cf000ec0c54003b04c9000ec1b04003b0705000ec1be4003b030d000ec12cc003b0a47000ec2ef4003b02e1000ec1cdc003b0789000ec1464003b0967000ec007400e703410039c2a6c00e703770039c15dc00e7053b0039c040400e70b7f0039c14fc00e708530039c150c00e7090f0039c151c00e708490039c177c0a95001d8189800760ab6001d85ed8007609a6001d826780076014a001d800d8007600e6001d800e806661596019983a380666060e0199818e806660e460bd68052c1564014b0bdb0052c26b4014b05570052c1554014b00a90052c19f4014b04370052c243c014b00a500ccc0c440333015f00ccc0574033300af00ccc0404033303ef00ccc0ffc0333038b00a1c2aec156d010180dc81e1a015f004f0057c0c54015f04c90057c249c015f08490057c114c015f04550057c115c108900a582ad80296096600a582ac80296088e00a5833e80296122600a5817980296016a00a5835c802960fe600a5818780296003e074a8046c155c011b010f0046c1284011b00b30046c3034011b0c090046c1554011b02d70046c2f6c011b06450046c1534011b05490046c1624011b03970046c0d2c011b03850046c0db4011b053f0046c2aec011b053b0046c28a4011b0a970046c2f1c011b05370046c2dfc011b01430046c0f6c011b02090046c0234014b00af0052c02940203010100ccc0f1c0333085300ccc06f41461010182ab80406021e0101825080406016601018322804060a9a010182a4804060b120101829f804061452010185e38040605ae010186048040606da010180a18040607b60101804680406015e01018177804060d82010182aa80406014e010181a580406072e0101829d80406152e0101829b8040616fe010185de804060cde0101820c80406181a010181c280406086e010182ad804060ab2010185ed8040609a60101826780406042e010181dc804060026010180808066610c2019982058066607ae01998310806660a1a019984d68066600ba019981f080666007e01998036806660dae0199844d806660f12019981878066607be0199828c806660c860199839480666112607108046c1284011b02f90046c0234033306c100ccc0814078d00af85ed802be181200af8059802be06da00af81a5802be072e00af8322802be0a9a00af82a4802be0b1200af829f802be0a7600af854b802be0a6e00af85bf802be041200af816b802be021e00af82ab802be094200af8514802be178e00af80a1802be07b600af85de802be0cde00af820c802be181a00af81c2802be157600af82aa802be086e00af82ac802be084e00af8268802be052200af81e3802be15ae00af8102802be05c600af8360802be0e0a00af810b802be061a00af81dc802be002600af8080802be10c200af81eb802be0a1a00af81f0802be113600af8065802be07be00af8149802be0efe00af83c4802be0c4200af828c802be135a00af801a802be00ba00af8449802be015e019980bc806661262019984eb8066607ba0199805680666033208f08149c15640527044b0149c156c05270bdb0149c00fc0527006b0149c1cd4052707310149c02d4052703070149c1b5c0527030f0329404060026010181a580406072e01018322804060a9a010182a4804060b120101829f804060a760101854b804060a6e010185bf804060832010182ac804060aaa0101823b8040608ea010185ed804060202029382b380a4e10f2029383bf80a4e0062073c8080c004c02030bdb0080c26b4020300350080c017402030b130080c01b4020306d70080c1f2c020303030080c04040527030f0149c0c04052706ff01ea40a460696029181cb80a460c8a029182a680a460a92029182c480a460a7e0291829d80a46152e0291829b80a4616fe0291855d80a460ab2029182aa80a4601920291842980a46037a07688104c1064041305590104c1554041304770104c11d40413007b0104c01e4041309ad0104c1dfc0acd01bd8188806f602be01bd80ae806f607ae01bd855b80f820287034b00a1c0e5c0287064500a1c15340287054900a1c16240287053f00a1c14ec02870a9700a1c14dc02870b7f00a1c155c028704a100a1c050c037b019300dec0bbc037b020500dec0f1c037b085300dec06f404130b0301dc406f60ab201bd82aa806f6019201bd8543828ca032706c100c9c08240e09014382ab8050e09420143817c8050e0d82014381028050e078e014385818050e010203b88087c02cc021f0c0d0087c3024021f055b0087c11dc021f04750087c1914021f054d0087c1524021f04d30087c043c0287014300c9c16240327038500c9c0db4032703a900c9c14fc03270abb00c9c28a4032701bd00c9c0f6c032701930148c0be4052300910148c0214052303b90148c0f1c05230ba10148c30fc05230b390148c082c052308590148c18f4052306db0148c1b640523029f0148c079c052301f30148c0abc052302b10148c17fc0e39) (ReplayFast.packedGroup 3 0xa582c7802960a760a96800ec02cc003b0559000ec0234003b0447000ec2f6c003b0555000ec10dc003b067d000ec034c003b0195000ec0384003b00d9000ec036c003b0557000ec043c003b04a1000ec1914003b054d000ec1524003b0545000ec0bbc003b041f000ec029c003b0073000ec1b04003b001d0052c0294041304190104c26b4041309c30104c1dfc041308790104c0664041302170104c163c041303490104c14ec04130b7f0104c2a5c0a6d0199820c806660ab6019982ac8066617b6019985ff8066618360199800980666082e0199805a806660172019985658066616fe0199836b80666138e01998183806660a6e01998187806660ca6065c8052c0bbc014b05570052c043c014b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89f0104c0394041300d90104c036c0413067d0104c1554041304370104c1564041304270104c0b5c041304750104c0c54041300ad0104c25c4041303050104c2fbc0413020f0104c2ebc0413029d0104c1594041301130104c05bc041305ab0104c154c0413086b0104c1f04041302c3032e402960c8a00a582a6802960a9200a582a280296072a) (ReplayFast.packedGroup 1 0x41305df0104c2134041309450104c188404130b7f0104c14dc04130bdb0104c10640413))))
def a2 : List (Nat × Nat) := [(14,0x1c4079829010a071018009c032011), (57,0x3880f306002e011208502080c0032016), (70,0x7101e60a40428100032011), (82,0x2d383cc15c02e), (87,0x7981a80c8037017809c014004), (128,0x5e00f20760388194082038), (135,0x7101e60a80520214032011), (161,0x3880ff07983b819e09f), (201,0x1e20b80548298148088), (204,0xaaa1c40be04b02380f305601c408203000e8064022006), (222,0x79830017c09f03881bc08002f), (260,0x6af0e205041e60f0064831017c0ae0548270110085020809803a01900b0048014006)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54d0039c152400e708850039c0cac00e7032d0039c14dc00e7008f0039c024c00e7095f0039c0cdc00e706970039c1e7400e7065d0039c226c0679002d82ab800b60942002d8334800b6040a002d85dd800b6178e06c0800ec156c003b0559000ec155c003b0bdb000ec043c003b04a1000ec0234003b001d0016c0be4005b00a10016c0254005b001f0016c2b6c005b02050016c1b04005b04790016c2f1c005b0c3f0016c12dc005b023f0016c0efc005b03c30016c1b64005b089b0016c0a9c0789001f804a8007e0112001f846e8007e160603b6800ec1564003b008d000ec111c003b067d000ec155c003b010f000ec1284003b00b3000ec3034003b0c09000ec1554003b0437000ec11dc003b0475000ec2f6c003b0645000ec1534003b0549000ec1514003b0541000ec14f4003b00d3000ec036c003b00d9000ec0384003b00e3000ec0074003f001f0016c00b400e703410039c0d9400e70acf0039c0dd400e7036b0039c2a5400e70bc70039c16f400e701930039c15dc00e702e10039c0bbc00e70b7f0039c1dfc00e7091902b3400b60ab2002d82aa800b608ee002d85ed800b60832002d84d6800b60efe002d8310800b600e6002d8016806660a6e019985bf80666082e019981a98066616060c1a8039c107400e704210039c0e7400e7078b0039c2c0c0725002d82ad800b60ab2002d8322800b60a9a002d82a4800b60a8a002d82a0800b60a7a002d826a800b609a6002d8263800b6098a002d8261800b61526002d854b800b61576002d829d800b61786002d829f800b60a86002d82a3800b60a96002d85cc800b61606002d82f7800b61836002d817380912003f001d000fc02cc003f0559000fc0234003f0447000fc2f6c003f0555000fc10dc003f067d000fc034c003f00db000fc155c003f010f000fc1284003f0c09000fc1344003f04c7000fc1314003f04c3000fc2b6c003f0ad7000fc0814003f02e3000fc01cc003f0193000fc2e64003f0353000fc0e74003f0375000fc152c003f09ad000fc270c003f0547000fc21e4003f0543000fc2dfc003f053f000fc14dc003f053b054b400760166001d82ac80076011a001d82238007617b6001d82aa80076086e001d833e8007601a6001d80728007601c6001d80708007601b2001d82ab80076021e001d825080076181a001d860480076084e001d8322800760a9a001d82a4800760a8a001d82a0800760a7a001d826880076062a001d826480076003a001f800f800b612b2002d81a0800b606ca002d854d800b6159e002d855d800b6152a002d829d800b6178e002d82de800b60aee002d829f800b605c2002d85bf800b60a86002d83bf800b60a8e002d8310800b60a96002d848c800b60bbe002d82c7800b615ae002d8102800b605c6002d8360800b60e0a002d8056800b60f12002d810b800b60a32002d82c6800b6053a002d8006800b600ba002d81bb800b615ea002d82e6800b602e2002d80a682122003f00b3000fc1564003f008d000fc111c003f0bdb000fc1554003f0437000fc19f4003f00d3000fc0654003f00e1000fc0364003f00db000fc155c003f010f000fc1284003f055b000fc1064003f09ad000fc1dfc003f0621000fc0664003f04b3000fc2ef4003f001f0016c085c187d001f82ab8007e021e001f82508007e0ab6001f80468007e0166001f82ac8007e088e001f85ed8007e0aaa001f821b8007e0cfa001f80698007e01b6001f80708007e032a001f806c8007e0832001f83bf8007e135a001f83108007e0332001f82598007e178e001f85de8007e0cde001f800e8007e113e001f81898007e02d2001f80718007e181a001f86048007e08ea001f83228007e0a9a001f82a48007e0a8a001f82a08007e0a7a001f800f800b616fe002d801680a4e0a6e0293836080a4e0e06029385c380a4e144a0293805280a4e04120293811b80a4e061a0293818780a4e05e60293829d80a4e09c2029383ee80a4e0a7e0293818880a4e0a86029382a380a4e0a96029382bc80a4e0bbe029384a280a4e167e0293854980a4e05160664800fc1064003f0313000fc1564003f0447000fc19f4003f0555000fc10dc003f0bdb000fc133c003f0415000fc114c003f0417000fc115c003f0871000fc219c003f0349000fc1e24003f0b0b000fc1fcc003f0733000fc2114003f0305000fc1464003f034d000fc007c0527001b0149c0c1c0527020f0149c1da4052708bb0149c0c340527029d0149c056c05270bd70149c0d5c05270b47026d400b60aae002d8250800b60ab6002d82ac800b6088e002d85ed800b60aaa002d821b800b60cfa002d8069800b601b6002d8070800b6032a002d806c800b60832002d83bf800b6135a002d8310800b60332002d8259800b6178e002d8337800b601c6002d823a800b60c8a002d82a6800b60a92002d82a2800b60a82002d829e800b609aa002d8268800b616fe002d829b800b6014a002d8457800b60412002d829d800b60a7e002d82a1800b60a8e002d82a5800b60bbe002d801680a4e128a0293842680a4e13860293839d80a4e15260293817180a4e060a029385f780a4e15760293811e80a4e175e0293810380a4e10fa0293810780a4e0aca0293808c8146204130a9d0104c2a5c041304210104c171c041307dd0104c0c440413015d0104c0e6c0413014301d1400b6000a002d828c800b601b6002d82ac800b617b6002d84d6800b60aaa002d806c800b60832002d83bf800b60c42002d85bf800b60a6e002d8189800b60306002d809a800b60aae002d8250800b6086e002d816b800b60c8a002d82a6800b60a92002d82a2800b60a82002d829e800b609aa002d8268800b6099e002d818a800b60bbe002d84a2800b6109a002d8549800b61576002d8104800b605c6002d8055800b6005a0293811e80a4e040e0293814880a4e0aca0293837980a4e10fa0293818e80a4e175e0293808380a4e134e029384da8196a052304cd0148c132c052304c90148c06e40523069b0148c04041411) (ReplayFast.packedGroup 3 0x67d0094c1554025304370094c2f6c025303150094c29d4025301170094c06ec025300db0094c036402530acd0094c2304025309a70094c196c12e1010f83068043e05f2010f85ed8043e011e010f81b48043e0166010f84168043e0dba010f85d78043e04ee010f853a8043e0a32010f806c8296a016701cf0059c074c0c59009383068024e06da009381d48024e012600b38416802ce039e00b380e9818c2012708c70049c1834012703dd0049c2b6c0127055b0049c155c01270bdb0049c2fb4012703d90049c2fdc012701cf0049c2fac012701170049c1b74012703030049c09dc012704df0049c146401270129052d402361306008d81d4802360772008d804980f6a00e70bdb0039c191400e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f85de8043e178e010f82de8043e187e010f82468043e00e6010f83068043e118e010f80468043e0126010f833e8043e088e010f853c8043e0a7e010f82a18043e0a8e010f82a58043e0bbe010f84a28043e109a010f82b28043e021e019981b380666074a0199809480666075a0199841680666039e019980e981952025305590094c111c0253) (ReplayFast.packedGroup 0 0x43e003a010f817c8043e005a010f856d8043e0ab6010f82ac8043e05ae))))
def a3 : List (Nat × Nat) := [(14,0x3880f30520214032011), (15,0x7101e60ae0548104062011), (22,0xe203cc1600af054829010a010), (57,0xe203cc15e0ac0540240062010), (70,0x1e60f006002b0150031), (73,0xe203cc1e20b005782a01380910460220080019), (89,0x3cc17c0bb057824411e02c), (135,0x1c407982f01700af0520214062019), (148,0xe203cc18009c03c818408202d0110074032004), (260,0x1740b4e1c409703cc0e203e01800bc04c01e), (328,0x1c0c2f00f303c81d80e206a02c0104070037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2750128c07e40d9501d784638075e0c1a01d781ee8075e0aae01d782aa8075e094201d780e08075e0d8201d7811b8075e0e0601d7818e8075e03ae0251814d8094607b6025183e080946034a03e080ebc0c7403af055900ebc155c03af060d00ebc191403af054d00ebc152403af058900ebc14fc03af0a2900ebc289c03af039700ebc14ec03af0a9700ebc19d403af044b00ebc128403af0bbd00ebc231c03af03dd00ebc155403af01c100ebc1b0403af023700ebc156c03af047700ebc135403af04d300ebc131403af04c300ebc132403af0a8d00ebc1bac03af0b0300ebc1f8c03af05ef00ebc0f7c03af024500ebc1ebc03af051500ebc20b403af083700ebc074403af01d705e44028e061a00a384638028e0ab600a385ed8028e01460251858180946053602518527809460a32025182a1809460a8e025182a5809460bbe02518426809460aca0251808c80946023e025180dd809460366025180d480946175e025182a8809460aa60251825b809460c860251815681892023f055b008fc1564023f0557008fc1554023f07ad008fc0364023f018304fa4028e0ab200a382238028e0cfa00a384638028e0c1a00a382aa8028e086e00a382ad8028e0aae00a3816b8028e17b600a3826a8028e099e00a382638028e098a00a382618028e0f7600a382598028e038e00a383da8028e148e00a3844b8028e144e00a381708028e05e600a3808e8028e011600a383158028e0146011f84038047e06d6011f82ea8047e01b6011f806c8047e01ce011f80c18047e113e011f82a18047e13ea011f82a38047e0226011f82a58047e0afa011f84078047e006e011f83ba813e2023b030f008ec1564023b0447008ec19f4023b055b008ec1554023b0bdb008ec2c14023b0375008ec0fdc023b011d008fc0fe4023f0bd7008fc27c4023f0a89008fc1eb4023f0845008fc06541309011d81ce804760986011d826380476098a011d85cc804760a96011d82a3804760a86011d829f804760a76011d854b804760a6e011d82ad804760ab2011d85ed804760546011d81f280476021e011d81fd804760f82011d818e804760586011d83d68047607e2011d806c8047603060c188087c19f4021f05550087c10dc021f05590087c109c021f055b0087c06a4021f016f0087c1eb4021f00db0087c0394021f09a10087c2e3c015900f982ab803e6010e00f98250803e6016600f9817c803e6003a00f982aa803e608ea00f98322803e60a9a00f982a4803e60a8a00f982a0803e6065e00f985dd803e6144e00f985de803e6178e00f982de803e60d8200f98381803e605c200f9811b803e6061a00f9807c8043e12be010f85458043e0116010f858180cda01f30aa1007cc14ec01f3053f007cc150c01f30547007cc152c01f305df007cc213401f30645007cc153401f30549007cc151401f30541007cc14f401f30963007cc2eec01f3032f007cc155c01f304a1007cc0be401f3055b007cc155401f30bdb007cc1fa401f30825007cc251c01f30251007cc0cd401f300f1007cc0cdc01f30083007cc0cb401f30b87007cc0c3c01f300f90087c0cec021f05e10087c180c021f0c170087c045c021f033d0087c0cc4021f016f0087c047c021f00fd0087c1b8c021f018503b1403e617b600f9818c803e6113600f982a9803e6169200f98163803e60f2a00f9807c8043e1842010f82fb8043e061206268078c1fa401e30bbb0078c155c01e30bdb0078c269401e307c30078c0cf401e3089b019d4021e01660087817c8021e003a008782ab8021e17b6008783228021e0a9a008782a48021e0a8a008780788021e1542008781978021e1776008781958021e1686008780438043e12be010f819b8043e093e010f84d28043e0f86010f819e8043e1136033a8078c02cc01e302f90078c156c01e305590078c155401e304750078c2f6c01e306450078c131c01e304c50078c130c01e3060d0078c231c01e3007f0078c071c01e30b870078c289401e3030f0078c0bcc01e302410078c03c4021f04470087c22c4021f0a690087c2e84021f029f0087c150c021f05470087c152c021f056d0087c177c021f084d0087c1594021f05510087c06cc021f07ad0087c060c021f01950087c23cc021f08a10087c2984021f080f02be403c605f200f182ad803c608ea00f18306803c600fe00f180e3803c6170e00f18187803c6118e00f182ac803c60aae00f182aa803c617b600f181d4803c6101a00f181ee803c6078e00f182a3803c6019200f18043803c60a9600f181ed803c6174200f1814f803c607aa00f181ef803c6113600f18226803c60fc600f181f0803c60b7600f18184803c6023a00f18188803c6054a00f18087803c60c6200f185e6803c607ae00f1816e803c607b200f1807880abe16d602af80998239a023b03dd008ec0f7c023b046f008ec2f6c023b0625008ec13fc023b0bed008ec0f64023b04fd008ec045c023b011d0157c0f5c055f0a710157c065c0b9d010f82dd8043e0612010f83068043e17b6010f81588043e054a010f836e8043e0c62010f85e68043e07ae010f80e18043e07b2010f828c8043e01e209e4803fc238400ff03a9003fc0ee400ff007f01e3402ce05f200b3800e802ce0ab600b382ac802ce17b600b3856d802ce005a00b38087802ce096200b38330802ce177600b3825b802ce096600b3811f802ce016602af81e180abe011a02af833380abe113602af815380f12021f001d0087c0be4021f002d0087c156c021f05570087c1554021f0bdb0087c1914021f054d0087c1524021f010f0157c127c055f02330157c0a4c055f00730157c257c055f0b550157c2394055f029f0157c25dc055f033b0157c226c0679029382ab80a4e093e0293817c80a4e0ab6029380cc80a4e011a021780e3822420333055500ccc155c0333023300ccc08d403330adb00ccc156c0333055900ccc131c033304c500ccc25ec0333065500ccc073c033306db00ccc140c0333024300ccc0a9c0333072100ccc191c15a9) (ReplayFast.packedGroup 3 0x13380f381b2a0107060d0041c0d2c010703970041c19140107054d0041c1524010705890041c14fc0107053b0041c2a5c010705370041c2dfc010706750041c28a4010705590041c1554010703c70041c0324010708c70041c0f74010705570041c0be4010704a10041c1b04010702370041c08e4010702ef0041c156c010702e50041c2f6c010704c90041c0f6c010706350041c2a34010700830099c0ee4026707b50099c225c026702f30099c090c026702510099c0f6402670bf70099c0abc0267065f0099c045c026707c10099c0a2c026707170099c0f5c026702a30099c286c026708e90099c2d3c0267013305b340abe0ab602af85ed80abe07c202af844d80abe07be02af838881eba04a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf90041c1834010701c10041c1b04010707030041c0bbc010702370041c028c010703970041c16240107053f0041c14ec01070a290041c2a5c01070a270041c2ef4010706750041c075c010700830145c2c0c051705ef0145c0ee4051702450145c1454051701330145c0c0c051702790145c09cc051703d90145c2fdc05170a5701ea404ce0dba) (ReplayFast.packedGroup 1 0x41c156c010705570041c1554010702e50041c0b5c010704770041c19140107054d0041c1524010704d50041c134c010702f90041c02cc010700870041c12840107))))
def a4 : List (Nat × Nat) := [(63,0x1e60c005702b0150031), (65,0x3880f30520214062019), (120,0xe203cc1e20c105c02c0120010), (135,0x15f838807f03c81340820260100074032004), (142,0x1c407c03cc1e00ed05f02b815a09c03801a008202a0130064028004), (143,0xe202000f206802c0104040019), (153,0x34016009f04d8244118088), (204,0x7101e60f105c82c015e091), (235,0x7101e60b005702a41480980488214102040), (267,0x1760af0568290122085), (296,0x3841920b004f8244118088), (329,0x1c407982e415e0a8052024410a031)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa93015ac0664056b01cf015ac2f1c0db902b1830680ac60ab202b1822380ac6010602b185ed80ac60aaa02b1821b80ac60cfa02b1806980ac6118e02b1804380ac601b602b1806f80ac601c202b1805980ac60ab602b1835680ac6031602b1821380ac6133e02b1818380ac6030602b1809a80ac601ba02b1806c80ac6014602b182ab80ac608ee02b1826a80ac609a602b1826780ac60fde02b1824680ac6038a02b185d880ac6050a02b1824e80ac6046202b180cc80ac60bde02b1812280ac605ce02b180f180ac6056202b5815a80ade077a02b781e580ade00b6068c815ac06ec056b0117015ac27a4056b0763015ac0b64056b0303036540ac607c602b1840c80ac6070e02b182f38172205170bdb0145c21c40517011701a8409e601be027982aa809e605ae0279823b809e608ea027985ed809e60ace027984de809e6074e0279856480dfa03170bdb00c5c0e7c0317056500c5c0ec40317035500c5c0f040317084d00c5c108c031705df00c5c26f40317054b00c5c151c0317054300c5c14fc0317053b00c5c2a5c0317053700c5c2dfc0317062100c5c23040317005d00c5c0ddc0317068d00c5c0a1407cd00b38306802ce0ab200b38223802ce010600b385ed802ce0aaa00b3821b802ce0cfa00b38069802ce01ce00b38070802ce01be00b3806e802ce01b600b38043802ce118e00b382ad802ce016e00b3844d802ce0166018b81cf8062e0aca018b81d88062e06aa018b81ff8062e0782018b84268062e1572018b82dd8062e0846018b82ef8062e0612018b84de8062e0a96018b82a38062e0a86018b829f8062e0a76018b854b8062e0a6e018b85bf8062e0c42018b84608062e1256018b81bb8062e0172018b83f78062e0f22038a805bc1834016f0559005bc111c016f0bdb005bc1554016f0437005bc19f4016f00d3005bc039c016f00e1005bc037c016f00dd005bc036c016f055b005bc0ecc016f03c3005bc1974016f0357005bc108c016f0537005bc26f4016f0b7f005bc1884016f08c1005bc0174016f092b005bc0de4016f075d005bc02e4016f07ef005bc1034016f09a301c6402ce0c1a00b382ac802ce088e00b38041802ce17b600b382aa802ce086e00b3833e802ce01a600b380ca802ce030600b38071802ce01ba00b3806c802ce014600b38043802ce118e00b38213802ce0ab600b382ab802ce05ca00b3823b802ce09aa00b38269802ce099e00b38262802ce098600b380d9802ce08de00b38479802ce0b0200b3829a802ce0a5e00b38059802de04f200b78598802de0d1e00b78054802de015600b782d1802de133e00b78170802de093a00b78118802de046a00b78119802de033200b782c3802de0bde00b7828f802de0b2200b782cb802de0b3600b782cf802de0a4200b78292802de0a5200b78295802de0a6200b780c5802de0dda00b782ca802de0b2600b78293802de0a5a00b78291802de0a6600b782d0802de0b0600b782ce802de0a3a00b7805b81662031704c500c5c130c0317081100c5c15ec0317046f00c5c2f6c0317089b00c5c1564031704d300c5c133c0317030b00c5c03e40317018b0145c1fe4051705850145c1174051702c90145c13b4051502798059809e6036602798306809e60ab202798223809e617b6027982aa809e6086e0279833e809e601a6027980c1809e611e60279844d809e6032a02798071809e601ba027982ad809e6060a0279808b809e6103e02798089809e601f2027980c5809e60ff20279822f809e608ba027983c8809e6051602798157809e6157202788157c0e24055f07ef01b940a2e0ab6028b861180a2e0fde038e813cc0b2404f308370594403e60ab200f982aa803e6098e00f98262803e6098600f98407803e6100a00f982b7803e60afa00f98426803e60a9600f982a9803e60a8e00f9855c803e60c4a00f982a1803e6062200f98153803e6100e00f98446803e6110e04e08059c11bc016701b30059c2f6c0167089b0059c1834016705590059c111c016705550059c10dc0167067d0059c034c016701950059c060c016700dd0059c0364016700db0059c231c016704270059c155c016706450059c1534016705490059c1514016705410059c131c0167086b0059c277c01670b510059c1a3c016709f30059c0c140167081f0059c20140167056f0059c2134016705530059c2ae4016705bb0059c20dc016703090059c17cc0167003302e44028e118e00a383068028e0aaa00a3821b8028e0ab200a382138028e0ab600a382ab8028e17b600a382638028e098a00a382618028e05f600a385678028e0cc200a385148028e096e00a382598028e083200a381dc8028e078200a381e18028e0a7e00a3833e8028e01a600a380d98028e08de00a385448028e0a8600a3806c8028e030600a380ca8028e0ef600a384ef8028e0a8e00a384078028e0d1e00a382a58028e0226057c8043c231c010f060d0043c020c010f055b0043c155c010f0bdb0043c1284010f06690043c2c0c010f01c10043c08bc010f07030043c0c34010f029b0043c1464010f00870051c2b3c014706610051c12dc014704190051c0ee4014703c10051c0f0c0147046f051b4021e0aae008782508021e045e008780e08021e0e060087814d8021e0a32008782aa8021e0d820087811b8021e08ee008783348021e1606008782f78021e118e008783068021e01060087821b8021e0ab6008782ac8021e17b60087826a8021e09a6008785138021e177a008782de8021e048a008781708021e05ce0087828a8021e0266008781818021e04f2008781398021e056a0087815b8021e05760087827f8021e0bb2008786118021e0c0e008780438028e0cfa00a380698028e01b600a3806c8028e161600a383c48028e07ce00a381f48028e015600a3808c82cc2010f05570043c1554010f04a10043c0704010f06c10043c08dc010f06690043c231c010f060d0043c156c010f02e50043c0f74010f01d70043c0ee4010f03d90043c2fdc010f03d50043c29ac07bd) (ReplayFast.packedGroup 3 0x2b5829b80ad60fde02b5824680ad6176202b5854e80ad6093a02b5814580ad6132a02b580cc80ad616fe02b5808b80ad6159203ca8158c1834056305590158c111c056300830158c2f6c056305550158c10dc0563067d0158c034c056300e70158c038c056300e10158c037c056300dd0158c028c056300870158c156c056306450158c1534056305490158c1514056305410158c14f4056302b1015ac0d94056b0a9b015ac19d4056b0367015ac0da4056b0341015ac2a54056b053b015ac26f4056b0577015ac14fc056b0b7f015ac150c056b0621015ac151c056b005d015ac24ac056b075d015ac1a34056b00b9015ac0b6c056b040d015ac15b4056b0681015ac268c056b0273015ac163c056b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b1804180ac6118e02b1804380ac6088e02b1830680ac617b602b1821b80ac60cfa02b1806980ac601b602b1806f80ac601c202b1805980ac60ab602b1835680ac6031602b1806c80ac6014602b1816b80ac60c8a02b182a680ac60a9202b182a280ac60a8202b1826a80ac6099e02b1815880ad6085a02b5820e80ad616a202b5854b80ad61536) (ReplayFast.packedGroup 0 0x2b182aa80ac60ab2))))
def a5 : List (Nat × Nat) := [(67,0xe203cc1e20a9052024410a019), (81,0x3880f305e8244060019), (89,0x7101f80f307882c01580a40488214082019), (91,0x7101f80f305602a012208503e0104060019), (124,0xdb21c409703cc1e20ac05401f80c005a02b015007c030), (197,0x9604a02380fd07c03cc1ba0ac05402140f003c01d80dc060019), (316,0xaa81c40a083cc15c0a804f021407c03c018009003200a), (325,0x4601e60e003c80e0032013), (343,0x798380176091042818003c01c), (344,0x7101e60f105802b01480910428104038019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ad00f1c062c03c701e30158c0abc056302dd0158c1b34056302d90158c070c056305190158c046405630b190158c225406fd02af833e80abe0ab202af82aa80abe0c8a02af82a680abe0a9202af82a280abe134602af81c080abe153a02af81c180abe11160a328139c156c04e704d50139c134c04e700a30139c11dc04e705ef0139c091404e702e70139c231c04e7060d0139c2f6c04e703190139c226c04e702730157c0ed4055f03d30157c1c3c055f09e101e2409ce0c1a027382ac809ce088e027385ed809ce0aaa0273821b809ce0cfa02738069809ce032a027380c1809ce01c20273806e809ce118e02738213809ce0ab60273818a809ce0b76027382dc809ce06120273818e809ce0b92027381c5809ce0702027381a1809ce06fa027381bf809ce055e02738237809ce147202738479809ce0846027384e9809ce11fe027384c9809ce108e05b0812ec183404bb0559012ec156c04bb07ef012ec073c04bb0447012ec2f6c04bb0555012ec10dc04bb067d012ec034c04bb00e1012ec037404bb04d5012ec134c04bb00a3012ec11dc04bb05ef012ec091404bb02e7012ec123404bb08d3012ec2ec404bb00b7012ec226c04bb0243012ec16ec04bb06b3012ec0c2404bb05c903144090e076a024381f58090e07a6024381e28090e00b607ea80e7c155c039f0bdb00e7c2f9c039f063100e7c2ec4039f06b300e7c0f7c039f089b01f0402ce010e00b38306802ce010600b382ad802ce0aae00b380598073e048601cf81ef8073e039e025d83f78097617620be680e7c156c039f060d00e7c090c039f03df00e7c1ab4039f030700e7c0ea4039f00a300e7c1564039f0bdb00e7c0db4039f044b00e7c1064039f01cf012ec190c04bb0949012ec0c3c04bb029f012ec0f5404bb03b9012ec005c04bb0b5f012ec01b40e6101cf82ad8073e0c1a01cf81218073e07be01cf83568073e118e01cf81ee8073e075201cf80518073e0aaa01cf821b8073e0aae01cf823b8073e08ea01cf85ed8073e098e01cf82618073e17da01cf83d78073e0dc201cf818e8073e04e601cf80e48073e174201cf856f8073e039e025d828c80976172a01328121c18340487080d0121c151c0487054b0121c177c048708c70121c0f74048703a90121c1554048704370121c1564048704270121c155c048704770121c2f6c048704c70121c1314048703150121c130c048704c90121c226c0487044d0121c11bc048703e10121c2ae4048705bb0121c1f8c048703090121c2b7c048705190121c2e54048702770121c090c04bb036d012ec106404bb0a89012ec28ec04bb0911012ec190404bb080f012ec15f404bb0113012ec2d3404bb0b25012ec0e1404bb025d0158c0a24056308490158c2ebc0563017102f54090e0c1a024382ad8090e0aae024383f78090e038a024385f38090e03fe06ca8059c020c016700a30059c021c0167001d0059c156c016705590059c11d4016704c70059c130c016700b30121c0bd404870b910121c071c04870b870121c289404870ba10121c0c3c0487029f0121c0bcc048702430158c0904056302b1015ac1234056b08b5015ac1fc40dbd02b1830680ac60ab202b1822380ac617b602b182aa80ac6086e02b1833e80ac601a602b1807180ac6118e02b1821380ac60ab602b1816b80ac6098e02b1826280ac6098602b1815880ad605d602b5815a80ade059e02b7815b80b260baa02c981e880b26079202c980d9824d2056f0447015bc2f6c056f0437015bc034c056f00db015bc0b24056f0419015bc038c056f02d7015bc11dc056f0475015bc0adc06830a9701a0c14dc06830b7f01a0c0c040683056701a0c2684068302bb01a0c1a040755030184f18195a059f041d0167c0e7c059f03a10167c11bc13bd02c985ed80b26082e02c9858580d3205770035015dc10340e6902b7822380ade17b602b7821b80ade01a602b7807180ade01b602b7832280ade0a9a02b782a480ade0a8a02b782a080ade0a7602b782c580ade111602b7829f80ade0d0202b783ee80ade0a8602b784f180ade0a8e02b782a580ade0ada02b782ef80ade161602b784d080ade128a02b7820b80ade0b520770815ac1554056b0645015ac1534056b0549015ac1514056b0a9b015ac308c056b036b015ac222c056b05b7015ac1f7406e102b1830680ac60ab202b1822380ac617b602b182aa80ac6086e02b1833e80ac601a602b1832280ac60a9a02b182a480ac60a8a02b182a080ac60a7a02b1815880ad606ca02b581a080ad606d602b584ac80ad6152a02b5856480ad60aee0b7e8158c1834056305590158c111c05630bdb0158c1554056304370158c19f4056300d30158c0374056300db0158c1064056302b1015ac0084056b0033015ac1a7c056b0b4b015ac1d0c056b0901015ac0d34056b0399015ac278c0b7d02b1846380ac60c1a02b182ad80ac60ab202b181c680ac6071602b181c380ac60fc609348059c1834016705590059c111c016700830059c2f6c016705550059c10dc0167067d0059c034c016700e10059c037c016700d90059c036c016700a30059c021c016708c70059c109c0167055b0059c0b5c016703150059c02cc056306ad0158c0c1c0563018b0158c0ac4056b02e9015ac1064056b0997015ac2594056b0acb015ac1de4056b02e7015ac105c056b0037015ac0b6c056b02b5015bc267c056f01cf015bc0df4056f037f015bc196c056f09bd015bc1fd4056f010b02d54073e0ab601cf823b8073e09aa01cf82698073e157601cf81228073e0bde01cf80cc8073e039e02b785e380ade0dba02b7841680ade04e605dc815ac1834056b0447015ac2f6c056b0437015ac034c056b00db015ac1064056b0acb015ac0b6c056b0965015ac00dc056b0779015ac0ba4056b00d9015ac0b94056b0645015ac1534056b0549015ac1514056b0541015ac131c056b041d015ac2d44056b0b5b015ac2e5c056b07f5015ac270c056b0789015ac045c056b081f015ac0b64056b0519015ac09441009) (ReplayFast.packedGroup 3 0x25d0139c172404e70ae90139c265404e703090139c146404e703050139c083c04e702bd0139c0ae404e7071b0139c176404e703070139c265c1845025d82238097617b6025d81b1809760686025d81be8097613c6025d815d809760b52077080f1c11dc03c700b300f1c08ac03c7022300f1c17bc03c701d900f1c020c03c700a300f1c021c03c708c700f1c183403c7055500f1c10dc03c7055b00f1c156403c7055700f1c2f6c03c704d500f1c134c03c704cf00f1c0ba403c707ef00f1c123403c701c500f1c127403c7023100f1c091403c702e700f1c073c03c7067d00f1c111c03c700d300f1c036c03c700d900f1c037403c700df00f1c038403c700e300f1c097403c7027300f1c02dc03c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d30139c11dc04e7022b0139c088c04e705ef0139c145404e702450139c08c404e70bc70139c2ef404e706510139c1e5404e70ab90139c183404e705590139c111c04e70bdb0139c10dc04e7067d0139c034c04e700e30139c037404e700d90139c036c04e701d90139c0b9404e702d70139c11d404e702af0139c0b7404e706cd0139c1c2404e7) (ReplayFast.packedGroup 0 0x139c028c04e705550139c155c04e7055b0139c135404e7))))
def a6 : List (Nat × Nat) := [(89,0xe203cc1e20b0052024410a019), (231,0x7101e60f1060027813a040), (241,0xe203cc1e20a404e824410a019), (289,0x2580fe079833015c0ac05401f807803b), (302,0x8e03cc18009e04e013808203e01d80c003c01900a004001e004), (313,0xe203cc1e20c405882a013c09c048821408203000d0064028010), (349,0x8e00f007602000e805001e00b), (359,0x3f01f00f3060010407c032018008c03a019), (384,0x97030008203e01b80c005e02a0100074032007)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa950000c14e400030b7d0000c2eec0003055b0000c155c000304770000c11d4000304d50000c133c000304cd0000c132c000304c90000c0cb4000300010043c0c94010f048d0043c289c010f049d0043c0cac010f0b510043c1294010f09bd0043c0ce4010f05670043c0174010f092b0043c1a34010f075f0043c1d74010f00b90043c0cc4010f04690043c0b6c010f040d0043c268c010f03270043c0784010f086d0043c1c7c010f03350043c0a14010f01bb0043c0cec010f098d0043c248c141100018021800060ab20001801780006003a00018322800060a9a000182a48000612be00018223800060106000185ed800060aaa0001821b800060cfa000180698000601c60001806c800060646000182a2800060a820001829e8000606520001854a800060a72000185be8000615420001829d800060aae0001820c800060fca000183108000613c600018011800060e6e000183c4800060002008782048021e0a32008782c58021e1466008784218163a0087001d0021c00bc008703230021c19140087054d0021c1524008705450021c15040087053d0021c0ca400870a950021c14e400870b7d0021c0c4c008700830021c156c008705570021c11dc008704750021c1354008704d10021c133c008704cb0021c175c0087049f0021c13ac008700f10021c1234008706150021c08b4008702210021c08a4008709630021c1e6c0087032d0021c230c0087023d0021c0834064d002f8041800be0ab6002f82ac800be0aae002f82aa800be08ee002f823a800be17b6002f8322800be0a9a002f82a4800be09aa002f8269800be099e002f8265800be0c1a002f8043800be0146002f8059800be0446002f8115800be03b2002f83cd800be0bde002f80f1800be005e004381cb8010e0696004382c48010e078e004381dc8010e06da0043851a8010e0a7e004384468010e01920043829d8010e152e0043829b8010e16fe004384618010e070a0043855d8010e048a004381738010e03ca0043824e8010e046a004380218069e07c201a782db8069e07ae01a784278069e179e01a7803d8230200870abb0021c10640087060d0021c088c008703c70021c231c008703dd0021c156c008705570021c2f6c0087089b0021c2f2c008703df0021c0f5c008706ad0021c20a4008703070021c0f6400870bf70021c1ccc008701170021c069c0087012b03b2400be03c6002f823b800be0166002f8115800be0446002f82f7800be0996002f8043800be08ea002f83cd800be03b2002f8041800be0146002f8463800be0c1a002f82aa800be086e002f82ad800be0ab2002f82ab800be05ae002f85ed800be09aa002f8269800be0cfa002f8223800be01a6002f806d800be01c2002f8139800be1576002f8122800be05ce002f80f2800be0086002f80e1800be005e01e7816e8079e03ce01e980f9807a603a201e982dd807a603d201ef8158807be06f601ef81e9807be083201ee8158c2aec056305bb0158c1834056305590158c111c05630bdb0158c1554056304370158c19f4056300d30158c036c056300a30158c156c0563089b0158c2efc056300b70158c2a6c056306ad0158c0c1c12c901e98463807a60c1a01e9840a807a6056a01e985e080ed2038700d900e1c0b64038701c300f4c146403d301e90158c0d9c056303b10158c04640f5501e9806f807a601b201e985ed807a6125e01e980a5807a6078201e9853780f3a00870bdb0021c0b6c008701c90021c1fcc0087036f0021c0da4008703670021c0dac008705db03f5400be0aae002f8059800be03b2002f8265800be010e002f823a800be0446002f83cd800be04e6002f855d800be0ab6002f826a800be09a6002f8041800be0146002f823b800be0456002f82f7800be048a002f80f2800be05ce002f8306800be0ab2002f8223800be17b6002f82aa800be086e002f833e800be01a6002f80c1800be01be002f80f1800be118e002f800e800be05ae002f8383800be0d9a002f80fc800be03d2002f82dd800be055e002f815a800be0086002f8158800be085a002f8218800be0832002f83ac800be06ee002f81bd800be005e02b780d48266a056b0367015ac0e44056b03b1015ac0e94056b012901d640ac6088e02b185ed80ac6086e02b1806980ac601c202b1806f80ac601b202b1806d80ac605ae02b180f780ac6056a02b1821180ac60bb602b1853780ac6056202b7834680ade0a3202b7812980e62056b0447015ac2f6c056b0bff015ac0f04056b03bd015ac0da4056b07df015ac0aec115502b1802180ac605d602b1822380ac617b602b1821b80ac601a602b1807380ac601c602b1807080ac601be02b1821380ac6062a02b1821180ac615ca02b182ed80ac612de02b183d380ac6109e02b184de80ac6145e02b1827c80ac60cf202b1823280ac6081a02b183b880ac608da05ae8157c131c055f04c50157c130c055f03950157c0dac055f05d50157c0edc055f012901e5407be088e01ef85ed807be086e01ef8069807be01c601ef806c807be05ca01ef8322807be0a9a01ef82a4807be0a8a01ef82a0807be008601ef8340807be156201ef8519807be00c201ef82c6807be17fe01ef85cb822a203cb04d500f2c134403cb049700f2c120403cb047b00f2c08f403cb01e500f7c07bc0d9902738306809ce0ab202738223809ce0106027385ed809ce0aaa0273821b809ce0cfa02738069809ce01c60273806c809ce01b6027380f1809ce08ee02738059809ce045602738111809ce0bde02738051809ce010e02738463809ce003a027382ad809ce0aae0273816b809ce09aa02738269809ce0a2a02738122809ce0ca202738118809ce0f2a027382de809ce05c202738243809ce04e602af805a80abe055e02b181bf80ac6070602b1812e81a02055f04170157c1554055f04370157c1564055f0bdb0157c0c54055f00210157c00cc055f09950157c00e4055f003b0157c1cdc055f03770157c0d94055f03670157c042c055f0a430157c00040b55) (ReplayFast.packedGroup 4 0x10f00010043c010c010f05590043c00bc010f001d0043c1914010f054d0043c1524010f095f0043c111c010f00830043c2f6c010f05550043c10dc010f067d0043c034c010f01350043c038c010f00df0043c0374010f00d90043c0c8c010f05450043c1504010f053d0043c0ca4010f0a950043c14e4010f0b7d0043c2eec010f05570043c0b5c010f04d50043c133c010f048d0043c289c010f01cb0043c1274010f032b0043c1294010f02310043c08d4010f03390043c02cc010f008700d3c1884034f08ab00d3c008c034f09bd00d3c10b40e6d00b38322802ce0a9a00b382a4802ce0a8a00b382a0802ce0a7a00b38194802ce152a00b3829c802ce064600b3816e802ce016601a783d28069e12ba01a7842d8069e1726032e8059c2eec0167055b0059c2f6c016701e10059c21bc0167071f0059c2b54016703350059c0c1c016703090059c06ec0167011703b24021e1776008782ad8021e0aaa008785ed8021e09aa008782698021e0cf6008781938021e03c20087859c8021e048a008781978021e05e606808000c010c000305590000c00bc0003001d0000c19140003054d0000c15240003095f0000c111c000300830000c2f6c000305550000c10dc0003067d0000c034c000300e70000c0384000300df0000c037400030aa10000c14ec0003053f0000c150c000305470000c152c000305df0000c0c8c000305450000c15040003053d0000c0ca40003))
def a7 : List (Nat × Nat) := [(0,0x7101e60f1056029010a019), (23,0x7101e60f1052024410a019), (33,0x7101e60f1060829010a019), (67,0x7101e60f1052027410a019), (242,0x1e60d005f02dc14c09f04d8254122085), (343,0xe203e01e60e006002b815809c02080b8032004), (346,0xe203e01e60e006002b015009c02080a0032004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb00c8c1314032304cb00c8c130c032304c900c8c0c5c032309c500c8c1af40323033d00c8c2d24032307c100c8c1e540323031d00c8c0b2c032304d900c8c2734032306ed00c8c1b540a3100258000800960106002582aa80096086e002582ad800960ab20025816b8009617b600258322800960a9a002582a4800960a8a002582a080096098e00258262800960986002583f4800960cfa002582238009601a60025801280646118e0191810b8064600a2019183f780646032201e382a18078e0a8e01e382a58078e0bbe01e385cc8078e109a01e382b28078e03c601e7829d8079e0b1601e780438163a03c7019100f1c150c03c7054700f1c152c03c705df00f1c213403c7056500f1c251403c704c300f1c131c03c704c500f1c2e6403c702d700f1c014403c70abb00f1c19f403c707e900f1c155403c70a9b00f1c2a5c03c7053700f1c078c03cf03a700f3c0d2403cf002f00f3c2dfc016501e3820c8078e037201e384a28078e0fd201e382ac8078e088e01e385ed8078e0aaa01e3821b8078e0cfa01e380698078e030601e380718078e01b201e3806d8078e0aae01e3818a8078e099201e380438078e03c601e7815d8079e00c201e784878079e0d0a01e784e58079e015201e783c38212203c7028f00f1c0b9403c702d700f1c11dc03c7047500f1c2f6c03c70b9700f1c159c03c7097100f1c278c03c7004d00f1c045c03c7076900f1c0eb403c7031100f1c057403c7062501da406460fd2019182ac80646088e019185ed806460aaa0191821b806460cfa019180698064601c60191806f8064601b60191829f80646100e01918446806460a760191840a8064603b20191854d80646152e0191820c806460a6e0191844f80646032201e380598078e16fe01e382298078e08ae01e381a98078e06aa01e3804382112032302bb00c8c01840d01005183f4801460ab2005182238014617b6005182aa80146086e0051833e8014601a6005180738014601be0051806e8014600a2019182a5806460a8e019182a1806460a7e019184038064600860191829d806460be60191801080646039a019180ec80646152e0191829b8064616fe019182298064608aa019181a98064606aa019180c88211203b3053f00ecc205403b3041d00ecc0e7403b3039f00ecc051c167901cd822b8073609da01cd801d8073616fe01cd8231807360a6e01cd827c8073608420a9680d3c06441609005180288069e0fd201a782ac8069e088e01a785ed8069e0aaa01a7821b8069e0cfa01a780698069e01be01a7806c8069e0aae01a782638069e098a01a782618069e0bbe01a785cc8069e109a01a782b28069e032201a781d38069e069201a780528069e028e01a7829b8069e125e01a785bf822aa0323094500c8c15640323044700c8c19f403230bdb00c8c021c0323028f00c8c2b2406fd008780dc8021e01c60087833e8021e0fd2008782aa8021e062a008782648021e1472008785798021e11fa08488028c1fa400a305590028c111c00a30bdb0028c155400a304370028c19f400a300d30028c037400a304050028c0144010f05430043c151c010f054b0043c00bc010f028f0043c0e9c010f0ac901bf4014617b60051829f80146100e0051829d80146105605f28017c1fa4005f05590017c111c005f0bdb0017c1554005f04370017c19f4005f00d30017c060c005f04c70017c1314005f04c30017c177c005f0b990017c00bc00a3084d0028c159400a3010b04f34010e17b60043829f8010e100e0043829d8010e159205f28017c1fa4005f05590017c111c005f0bdb0017c1554005f04370017c19f4005f00d30017c060c005f00e70017c131c005f04c50017c0c54005f04c30017c1324005f05df0017c2e64005f084d0017c1594005f01b90017c279c005f0a390017c2bcc005f01130017c2124005f057d0017c1ffc101d002583f4800960ab200258223800960106002585ed800960aaa0025821b800960cfa00258069800960306002580738009601be0025806c800960ab6002582598009600020025800e800960aae00258322800960a9a002582a4800960a8a002582a0800960a7a0025826a80096099e0025826380096098a0025818a80096098600258264800961542002581918009606520025819b8009606560025829d80096152a0025829f800960a72002582a18009616fa002582a3800960a96002582ef80096004a002f8192800be091a002f824e800be094a002f819c800be0372002f80a3800be13ce002f851c800be15e6002f8497800be0216002f8089800be1092002f8455800be0afa002f83ff8203a004b001d0012c2a84004b053b0012c14fc004b05430012c151c004b054b0012c0c8c004b06450012c1534004b05490012c1514004b05410012c14f4004b03290012c2a54004b05390012c2df4004b07e90012c1564004b04470012c020c004b0bdb0012c1554004b04370012c19f4004b00d30012c039c004b00d90012c036c004b04270012c133c004b04190012c02cc004b09a10012c00d4004b07790012c0cc4004b07f30012c0c1c004b01cd0012c1044004b08bb0012c13e4004b033b0012c0644004b06410012c277c004b089f0012c0094005f0051039b4000601060001800e800060aaa0001821b800060ab6000182ac8000617b600018322800060a9a000182a4800060a8a000182a0800060a7a000180178000606460001819480006152a0001829c8000616fa000180218000612be0001833e80006088e000180698000601b6000180008021e010e01a784b18069e083201a780e18069e065601a780598069e057601a680e1c2c04160501a783228069e0a9a01a782a48069e12be01a782238069e17b601a7821b8069e01a601a780718069e01b601a781918069e0a8a01a782a08069e0a7a01a781948069e152a01a7829c8069e16fa01a7823a8069e016601a784d08069e006a01a781988069e0fe601a785d08069e082201a7810d8069e0d02032e8059c1884016708ab0059c008c1385) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2582a6800960a920025826a80096099e002582638009609860025825980096004a00fd80c8803f6154200fd8306803f6118e00fd810b803f60b1200fd81cb803f6069600fd81ed803f6075200fd81ee803f6078e00fd8446803f6152e00fd80a3803f6019200fd84e2803f60a6e00fd81f0803f616fe00fd855c803f60f8200fd818e803f6139a00fd828c803f6172a00fd80f3803f6090e00fd8129803f6093a00fd81ea803f6046a00fd80f4803f617da00fd838b803f607b200fd85fb803f60fde00fd807e807be17ba01ef8370807be061e050680f4c1f0403d3031d00f4c183403d303c700f4c0f6c03d3062500f4c0c4403d305f700f4c24cc03d3082900f4c1a24070901e783e08079e099201e782658079e0d7a01e783068079e098a01e782618079e041e01e783768079e04ae01e7814b8079e0c4a01e7837a8079e16f201e78132817da0323002500c8c156c032304b300c8c00040323008300c8c00740323055700c8c11d40323064500c8c15340323054900c8c15140323054100c8c133c0323053b00c8c162c0323053f00c8c150c0323058900c8c151c0323049f00c8c13ac0323054b00c8c2ef403230bc700c8c121c032305df00c8c2134032301e300c8c064403cf058f00f3c0864187d01e382ab8078e093e01e383068078e17b601e382b28078e0bc601e381638078e0bc201e3844d80cf2032302f700c8c18340323033700c8c175c0323055b00c8c15640323055500c8c0b940323) (ReplayFast.packedGroup 1 0x9600020025804180096003a002582ad800960ab2002582ab800960aaa002581728009605ae0025823b8009608ea002585ed800960c8a))))
def a8 : List (Nat × Nat) := [(0,0x3880f3078829010a019), (18,0x7101e60ad054029010a019), (23,0x1abc3880f807983c015004101800a403200b), (33,0x18d0aa81c40a083cc15c09e01f00f0060004), (40,0x7101f00f307802b815009e02080c0032004), (67,0xe061c40a083cc0f207102080c005e029), (89,0x155018008502080f806e030014807403200a), (211,0x38187102820f307802a013c07902080c005e004), (225,0xe203c415a0a9), (230,0x1740aaa13a08f016c07c03c01d808003e016), (236,0xc6812807c03cc1e00a802080dc05e023), (241,0x3b587101e60f006082a00f0010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b182a580ac60bbe02b185e880ac6016e02b18161818ba03e70ab900f9c07fc03e7062500f9c0c4403e704c900f9c132c03e708c700f9c1af403e700a300f9c1fa403e7055900f9c111c03e70bdb00f9c155403e7043700f9c19f403e700d300f9c038403e700df00f9c036c03e704c700f9c130c03e704c500f9c207403e704cd00f9c0a0c03e701f30158c0a5c0563039f0158c1594056303550158c0f0405630a970158c1004056304230158c14dc056308ad0158c26f4056308f70158c2dfc056305690158c1884056305730158c0174056305cd02b840a5e0146029783f480a5e0ab20297822380a5e17b6029782aa80a5e086e0297833e80a5e01a6029780c180a5e02d20297806f80a5e01b2029782ab80a5e08ea029780a380a5e13ce029780dc80a5e125e029783a480a5e060a0297808c80a5e05b20297818780a5e0a320297832180a5e041e0297805b80a5e04a606088141c2f6c050704c70141c1314050704c30141c2e64050703530141c0e74050703bf0141c152c050704230141c151c050709bd0141c150c0507053f0141c14ec05070a970141c14dc05070b7f0141c1884050708c10141c0174050703750141c1a340507048d0141c234c07c901ff8264807fe099601ff8463807fe0d7a01ff83f4807fe0ab201ff8223807fe17b601ff82aa807fe086e01ff833e807fe01a601ff80c1807fe01c201ff806f807fe01b201ff8172807fe08ea01ff8263807fe098a01ff8261807fe0dda01ff80ff80a0e075e028385cc80a0e077e028381fb80a0e07e20283821180a0e03760283845b80a0e1832028384f480a0e14720283828c80a0e027a0283816c80a0e041e0283832780a0e04a60283802f80a0e0d1a081880ffc155403ff043700ffc1fa403ff055900ffc111c03ff0bdb00ffc19f403ff00d300ffc036403ff08c700ffc086403ff04c300ffc131403ff02e500ffc1bb403ff04c900ffc132c03ff06bd00ffc060c03ff00e100ffc037c03ff047700ffc11d403ff027300ffc0e7c03ff03b100ffc30a403ff03c100ffc07cc03ff01ff0141c1464050704230141c2a5c05070b950141c083c050709bd0141c14dc050702530141c2dfc050708190141c18840507005d0346409ce0aaa0273821b809ce0fd2027382ac809ce088e027385ed809ce0cfa02738069809ce01b20273810c809ce030602738070809ce0aae02738266809ce099602738264809ce037202738114809ce02160273840a809ce074a027381d6809ce0a7e0273860c809ce022e027382a1809ce026e0273809f809ce0d1e027382a3809ce11ee027382a5809ce141205de8085c06e4021707e90085c1564021704470085c2f6c021705550085c10dc0217067d0085c034c021701830085c039c021700df0085c0364021705570085c28e4021701470085c279c02170af30085c24bc02170c190085c042c04e701130139c22ac04e706590139c1ffc0ba5022183f4808860ab2022182238088617b60221833e8088601a6022180708088601be022181328088603e602218110809ce07260a968132c191404cb054d0132c152404cb05450132c150404cb058b0132c0e44152d022985ff808a616fe0229829b808a60442022981c880a3a044307e90110c1564044304470110c2f6c0443067d0110c034c044300e10110c037c044301f30110c051c044304230110c2a5c0443041f03b0408660516035480ffc156c03ff0bdb00ffc177c03ff0bd300ffc2ebc03ff084d00ffc159403ff0147060c407ce0fd201f382ad807ce0ab201f382aa807ce0c8a01f382a6807ce0a9201f382a2807ce0a8201f3818a807ce099201f3829d807ce0b1a01f385a8807ce0a7e01f38456807ce11ee01f382a1807ce0a8e01f382a5807ce0bbe01f385e9807ce109a01f38424807ce1472056480f7c111c03df064500f7c153403df054900f7c151403df054100f7c14f403df031500f7c132403df0aa100f7c0c8c03df032900f7c0cdc03df032b00f7c0cb403df053b00f7c2d4403df0a9500f7c14fc03df08ad00f7c26f403df08f700f7c14e403df054300f7c2df403df054700f7c188403df054b00f7c017403df05df00f7c1734109101b78012806de000201b78041806de003a01b782ad806de0aae01b78172806de08ea01b785ed806de099e01b78262806de099601b78261806de099201b7803e806de0c1a01b7824f806de09d601b78258806de154201b7819b806de065601b785e3806de090e01b7829d806de0a7e01b782a1806de0a8e01b782a5806de0bbe01b78426806de03c601b7818b806de0d7a01b780e2806de067a01b785a4806de0f2a01b78318806de03d201b7819a806de0dda01b780db807be041e01ef84e68146203d301fb052240716062e01c5830680716066e01c582ad80716096201c581728071617b601c5826280716098601c5844d80716034a01c5819d80716139a01c5828c80716041e01c58376807160bf201c582f88190a00fb0555003ec10dc00fb055b003ec156400fb0557003ec0b5c00fb0bdb003ec191400fb054d003ec152400fb095f003ec162400fb0397003ec0d2c00fb03db003ec0ea400fb03b9003ec231c00fb00a3003ec14fc00fb03dd003ec14ec00fb0147003ec2a5c00fb0537003ec2dfc00fb007d00e2c2b6c038b019100e2c0db4038b07ef00e2c1234038b01c500f4c2f9c03d301ff00f4c18c403d3071500f4c079c03d3028300f4c0f8403d3089b01ef4079e0556062480c8c108c032302d700c8c03f40323004900c8c1884032308c100c8c01b4117d00fd820c803f6084600fd821b803f605ca00fd83b0803f600ae00fd802a803f6118200fd85cb822a200fb034b003ec0e5c00fb0645003ec153400fb0549003ec162400fb053f003ec14ec00fb0a97003ec14dc00fb0b7f003ec0ea400fb0147003ec0ee400fb055b003ec156400fb0555003ec0f1c00fb088d003ec221c00fb09fb003ec032400fb096f003ec271400fb0689003ec01f401fb03e1007ec0e1401fb04e1007ec2ae40379) (ReplayFast.packedGroup 3 0x2b185ed80ac60aaa02b1821b80ac60cfa02b1806980ac6030602b1807080ac601b202b180a380ac6037202b1808580ac6183202b1851c80ac615e602b185ff80ac60ba602b18211823da03ff07e900ffc156403ff044700ffc2f6c03ff055500ffc10dc03ff067d00ffc034c03ff019f00ffc060c03ff016900ffc205403ff03b100ffc0e9403ff03af00ffc30e403ff03b500ffc14fc03ff016f00ffc150c03ff054700ffc152c03ff05df00ffc2ea403ff030f00ffc2ed403ff0643015a407ce118e01f383f4807ce0ab201f38223807ce17b601f382aa807ce086e01f3833e807ce01a601f382ad807ce03fe01f380f980ac6102a02b181d880ac6074a02b181d780ac60a7e02b182a180ac60a8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f3015ac07fc056b04c9015ac132c056b06bd015ac1fa4056b0559015ac111c056b0bdb015ac1554056b0437015ac19f4056b00d3015ac037c056b02e5015ac11dc056b0475015ac1314056b04c3015ac1c44056b06ed015ac0ac4056b0c29015ac0ffc056b0519015ac226c056b0b95015ac083c056b05e5005b40ac60fd202b182ac80ac6088e) (ReplayFast.packedGroup 0 0x15ac0b5c056b08c7015ac028c056b))))
def a9 : List (Nat × Nat) := [(62,0x7101e60f006002b015008502000c0032010), (126,0xba055403400ec06e03001680a404c0220100074032004), (133,0x15503880f307002a00f207102080c0052019), (200,0x5d02aa02140d003b01b80c005a029011008003a019), (219,0x7101e60a80520214080019), (226,0x7101e60f007403101820ac04402180fe07901800a4032010), (243,0x1fe0f3070833c17c0af), (244,0x1c407f838418209f), (247,0x25812807983c01580a8048021408203b01b80c0032010), (249,0x7101fe0f307802b01500910428104060019), (255,0x1c407f03e01e60f005e02b015004101800a0032004), (268,0x4601f00f307000e0032013), (272,0x5a70e203fc1f00f307802b01500790388104070030), (276,0xaaa1c407f83e01e60f005602a00f207102080e0060012), (306,0x2d383cc150028), (313,0x1c407f83e01e60f007002b01500790388104060019), (321,0x12c09404701e60f007082f015809104281c007803b01b80c0052019), (331,0x7101e60e807082b015009104281e40e206e02080c0052019), (344,0x7101e60e005602a00f207102080c0052019), (346,0xe203cc1e00e005602a01220850388104060019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380118055e1492015782ef8055e0f120157839b8055e060a015785f78055e0a32015782048055e041e0157819a8055e015a0157814e8055e0672015785e88055e02de0157819d8055e067a01578161818ba016f001d005bc020c016f0001005bc0094016f0051005bc1fa4016f0559005bc111c016f0bdb005bc1554016f0437005bc19f4016f00d3005bc0384016f00db005bc155c016f04a1005bc0bc4016f0427005bc131c016f04c3005bc1314016f081d005bc231c016f00a3005bc19a4016f01c1005bc19bc016f0a27005bc2ef4016f05bd005bc0b84016f00b700abc107402af041f00abc251402af036500abc0e4c02af039f00abc1efc02af099f00abc227c02af084500abc0b3c02af030f00abc269c02af064302bf402de08ee00b782f7802de014600b78463802de0fd200b782ac802de088e00b785ed802de0aaa00b7821b802de0cfa00b78069802de01ca00b7806c802de084e00b782ad802de05ca00b7816b802de08ea00b78322802de0a9a00b782a4802de0a8a00b78267802de099a00b78263802de098a00b78261802de099200b7805b8055e100e015782c78055e0692015780528055e0baa015781db8055e055e015781b58055e0a860157829d8055e0a6e015783f28055e0a8e015785bf8055e0ace015785cb8055e0a960157839b8055e0bbe015782048055e17a2015780568055e07a2015780b78055e0c86015781e98055e0d6a0157812d82a42016f00a3005bc231c016f07e9005bc1564016f0447005bc2f6c016f0555005bc10dc016f067d005bc034c016f00e3005bc0364016f00db005bc156c016f0557005bc0b94016f02d7005bc11dc016f0645005bc1534016f0549005bc1514016f0541005bc1354016f04d3005bc02dc02af058d00abc2ffc02af081700abc0f0402af036900abc2b2402af053f00abc0e0402af054300abc2aec02af054700abc091402af054b00abc0b9c02af07d700abc259402af056d00abc0c1c02af011700abc029c02af0b9700abc0aec02af006105a74045e17b6011782638045e0f120117839c8045e0a32011781828045e022e015781388055e175e0157854782902016f07e9005bc1564016f0447005bc2f6c016f0555005bc10dc016f067d005bc034c016f0169005bc038c016f00e1005bc0364016f02d7005bc11d4016f0315005bc1324016f05c3005bc1f84016f00b700abc1e2402af073900abc146402af030500abc083c02af030d00abc062c02af053b00abc14fc02af054300abc151c02af054b00abc177c02af084d00abc212402af056500abc053402af015700dbc06e40e91018b82238062e17b6018b821b8062e01a6018b80708062e0b86018b802d8062e02d2018b80718062e01b2018b816b8062e08ee018b823a8062e062a018b854b8062e1536018b829b8062e0fca018b81808062e0ace018b849d8062e16fe018b82d68062e06aa018b80a68062e02ae018b80dc81d22016f04cb005bc19f4016f07e9005bc1564016f0447005bc2f6c016f0555005bc10dc016f00d3005bc038c016f07e1005bc1324016f04c7005bc130c016f04c5005bc2074016f00e1005bc170c016f0571005bc15cc016f005b005bc036c016f0557005bc1334016f0021005bc029c016f08af005bc1384016f0a33005bc1f74016f0a09005bc15a4016f0311005bc0574016f025d005bc177c016f0401005bc204c016f014302a9401460fd2005182ac80146088e005185ed801460aaa0051821b801460cfa005180698014601c60051806c8014605e2005182ab8014605ca0051816b80146098e005182628014609860051819b801461732005181a980146073a005181df80146014600518334801460a960051851380146079a005182a38014606ea0051802d801460a86005183f28014606020051829f801460b4e0051829d80146172e093a8012c0004004b00830012c0074004b05550012c10dc004b05590012c0b94004b02d70012c11d4004b0bdb0012c131c004b04c30012c1314004b081d0012c21a4004b04cb0012c1324004b00250028c06dc00a307e90028c19f400a304470028c034c00a300db0028c036400a300df0028c038400a301830028c07bc00a308c70028c028c00a306bd0028c07cc00a301ff0028c0144016f0b05005bc0fdc016f0283005bc0fec016f057f005bc1c44016f06ed005bc226c016f0b6f005bc06a4016f09e9005bc254c016f0519005bc0b64016f05e501074014605ae005180418014600020051801280146036e005182aa801460ab20051800e801460fd2005182238014617b60051821b801460cfa005180698014601be005180708014603de00518463801460146005180f98014603fe005182648014609960051835e80146032a005180c18014601b2005182ab8014608ea005182638014609860051826280146103a0051826a80146099e0051818a80146056a005180c580146052e005180a38014613ce005180dc80146125e005181828014602320051851c8014615e60051816c801460a32005182b88014604ea005181078014611aa0051836880146090e005181298014609b20051824e801460be20051811880146046a005183218014610520051805b8014600a201c9844d8072608de01c98304807260eda01c980c48072605ee01c981d18172a031702d700c5c020c0317000100c5c0094031701b700c5c15540317055900c5c0074031707e900c5c111c03170bdb00c5c10dc0317067d00c5c034c031700df00c5c0384031701ef00c5c231c031700a300c5c07cc031701ff00c5c1324031704cb00c5c1af4031700d900c5c036c0317055b00c5c155c0317047700c5c11d4031704c700c5c130c031704c500c5c2074031704cd00c5c159403170c2900c5c0f04031703ff00c5c10040317051900c5c108c0317089b00c5c2e54031708ad00c5c23dc031700b700c5c15a40317018b00e4c15cc0393096900e4c15c4039301c9015bc094c056f0ba3015bc1c1c056f020f015bc029c056f02e1015bc0c140e71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd30028c038c00a300db0028c156c00a304770028c11d400a304d30028c2c2c00a309a10028c0b9c00a300b50028c159c00a30b390028c0c04065d002383f48008e0ab2002382238008e0106002385ed8008e0aaa0023821b8008e0cfa002380698008e01ca0023806c8008e01b6002382ab8008e004a002382508008e00020023800e8008e084e002382ad8008e08ee0023823a8008e0c8a002382a68008e0a92002382a28008e0a820023829e8008e00a20023805b8008e1542002381918008e0652002385dd8008e065a0023829d8008e152a002383378008e144e002385e38008e0b7a0023829f8008e0a72002384b18008e05c2002382a18008e16fa002383f28008e0a8e002382b38008e0a96) (ReplayFast.packedGroup 2 0xabc0c4402af015d00abc057c02af033d00abc050c066500b78188802de02ba00b7831280cf200a303230028c191400a3054d0028c152400a305450028c150400a3053d0028c0ca400a30a950028c14e400a30b7d0028c1fa400a305590028c111c00a30bdb0028c155400a304370028c19f400a3))))
def a10 : List (Nat × Nat) := [(17,0x7101e60ac0520214082019), (18,0x3880f3054029010a019), (40,0x7101e60ad048021409a0410180074032010), (91,0x79838417c09003881bc05e010), (139,0x1abc2300f306e033418809f048823011407901c006402c014), (171,0xe203cc13e09003881bc05e010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2581b78009616d2002583a680096101200258177808ea004702fd0011c0bdc004700050011c135c004705430011c2f6c004704d50011c1344004704cf0011c03040047043d0011c02f4004700750011c2a9400470a130011c202c004705130011c1284004704eb0011c0dbc004708ed0011c1574004704190011c0b8c004700f704524004605e200118000800460fda00118352800460a320011826b80046069a00118411800460bbe001184a2800460c8a00118529800460a860011829f800460a760011854b800460a6e001185bf8004605ae001185508004610a60011800280046109a0011819080046090e0011818f8004617b6001180088008e11d6002380448008e0aca0023808c8008e00460025825380096003a06108011c28840ab9001d82b28007609aa001d826780076094e001d824e80076097a001d825d800760cc6001d82a88007614be036e8008c0bc4002307ed0008c1a94002305190008c135c0023034d0008c208c002305df0008c2514002306450008c294c002305430008c14fc0023053b0008c2a5c002305370008c2dfc002302d70008c214c002302f70008c0c84002304870008c28ac00230bdb0008c1354002304cf0008c18cc0023055f0008c129c00230a830008c03dc00230be10008c1274002306110008c12c4002300810008c241c002300770540400060aaa000182ac80006003a0001801280006004600018028800060022000180648000200230aa10008c14ec002306450008c1534002305490008c15140023058f0008c2c540059000182ab80006004a0001825080006003a00018028800061776000182de8000605c200018011800060c8a000182a6800060a92000184af800060bae000185e380006177a00018513800060cde0001800080046066e00118178800460106001182ad8004605ca00118008800fe044a003f8526800fe0d52003f857b800fe0e06003f857c800fe144a003f818e800fe061e003f8177800fe061a003f80ab800fe05e6003f83a4800fe02ce04e08008c0bdc00230aa10008c14ec0023053f0008c150c002305470008c152c002305590008c19140023054d0008c1524002305450008c15040023053d0008c258c0023044b0008c0c8c002303290008c2a54002305390008c2df40023095f0008c175c002303370008c2eec002305550008c10dc0023055b0008c155c002304770008c11d400230bdb0008c1354002304d30008c17bc0023032d0008c09140023005b0008c0b9c002305150008c055c00230011001fc1384007f007b001fc01e4007f08c1001fc1f5c007f0733001fc159c007f0331001fc0c1c007f0a49001fc3074007f0bef001fc17e411310011802d80046086e0011816b8004617b60011818a80046014e0011802780046009a0011831080046118200118008800fe007e011380368044e0dae0113849d8044e0b86011380a6816b200a300230028c155c00a300250028c128400a300010028c020c00a3055b0028c156400a305550028c0b5c00a304770028c191400a3054d0028c152400a304d50028c134c00a3060d0028c231c00a300a30028c19a400a301c10028c162400a303970028c0d2c00a303db0028c0f7400a3066f0028c289c00a30bbd0028c16f400a303c70028c14fc00a3036d0028c0b8400a300c90028c14ec00a30a970028c14dc00a30b7f0028c0144022703b90089c17bc022708870089c230c022703850089c2aec022701bd0089c0914022702e70089c044c022f04e1008bc28c4022f02ef008bc286c022f06c1008bc0794022f0bc501eb4044e0c1a011381cb8044e0c8a011382a68044e0a92011382c48044e0a7e0113829d8044e152e0113829b8044e0896011384068044e0a8e011382a58044e086e0113816b8044e08ee011385ed8044e00f60113803c8044e1182011383eb8044e0e66011385c78044e07aa011381838045a00a305590028c155400a3060d0028c008c00a300250028c155c00a306690028c0f1c00a300c90028c020c00a300a30028c289c00a3036d0028c128400a30bbd0028c231c00a303dd0028c000400a303db0028c070400a3055b0028c0b9400a304750028c2f6c00a302270028c2e1400a307b50028c1edc00a308970028c075c00a3030d0028c0c3c00a302ef0028c08dc00a302f30028c0144022701610089c059c022701870089c3064022707410089c0f64022702dd0416401460192005183068014617b60051826d801460e920051818180146037a0051836e80146070a0051816e8014600420051801982272004705570011c0094004704a10011c0004004700830011c0074004705550011c10dc0047055b0011c1564004702d70011c11d400470bdb0011c1354004704cf0011c131c004704c50011c130c004704c90011c1fa40047067d0011c111c004700d30011c0364004700dd0011c05a4004701830011c008c00a304b30028c291c00a30a270028c2ef400a30bc70028c0b8400a300510089c231c022702270089c085c02270b850089c1ed4022708970089c1edc02270a8d0089c0c340227030f0089c0bcc022702410089c0bbc0227011d0089c227c0227015f0089c201c022705d50089c150c022701b90089c047c02270c190089c151c022707490089c044c031703cb00c5c152c0317031100c5c15f40317025100c5c18940317080f00c5c0e0c0317082701e94057e17b6015f80698057e02d2015f80718057e0fba015f83428057e05ba015f836e8057e0606015f81348057e09b6015f80dc80fba00a304cf0028c135400a3055b0028c12cc00a305570028c291c00a302e10028c289c00a307e90028c156400a304470028c2f6c00a305550028c10dc00a3067d0028c034c00a300e30028c036c00a302d70028c191400a3054d0028c152400a305450028c150400a3053d0028c0c8c00a303290028c0cdc00a309630028c2a5400a305390028c2df400a3005100afc0cc402bf095500afc0cbc02bf0ac900afc0c9c02bf015700afc28c402bf09e300afc0aec0c41) (ReplayFast.packedGroup 3 0x8530011c0bdc004700050011c0c7c00470bdb0011c18cc0047055f0011c18140047090d0011c202400470a110011c00c4004700530011c2cbc0047084b0011c10b40f1900118000800460fda00118352800460a320011826b80046069a00118411800460bbe001184a2800460c8a00118529800460a860011829f800460a760011854b800460a6e001185bf8004605ae001185508004610a60011817b80046000a0011819080046090e001185158004617b60011826a8004609a2001182678004605e2001180088008e05fa00238011800960c66002582af80096094e002585418009601ee002585f080096093a0025830880096120e00258258800960976002580408009600ee0025840580096147e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23817e8008e00460025847580096142600258062800960aca00258302800960aa60025856f800960ac20025818e82e0a004706a50011c1464004704d70011c1fb4004703ab0011c0214004704410011c0d34004708230011c177c004709450011c191400470a530011c150c0047053f0011c14ec00470a970011c14dc00470b7f0011c0b5c0047) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x23828c8008e09ae002383f68008e0756002380428008e08820023817b8008e1046002382ef8008e109a002383228008e14a6002382a18008e17b6002382618008e0992) (ReplayFast.packedGroup 0 0x8e0d4a))))))
def a11 : List (Nat × Nat) := [(0,0x1c4079829010a019), (8,0x3cc1520a4048021405e019), (14,0x3b583e01e60cc06082a4148094026012408a04101f00c005a019), (17,0xe283cc15008501f80bc032011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d83848007611da001d835981c2a00330bdb000cc132c00330493000cc1284003306bb000cc1e640033029f000cc1c0400330551000cc0c3400330451000cc06cc00330a51000cc060c09e10011817c80046000200118411800460bbe00118426800460c8a0011852980046000a0011830680046101a00118475800460aca001182ae800460ac20011816f80046063e00118190800460d4a0011828c8004601d2001182a1800460a7e0011823f800460fda001185ed80046098e0011826280046098600118264800460cd20011846b8004603a60011840480046175e0011850a800460376001181368004604be001181308004617320011828580046151a0011804b800460e020011824980046102e0011839580046042e0011810a8004610160011833280046088e0011805d80046161208de8002c0004000b07ed0002c1a94000b05190002c135c000b034d0002c208c000b05df0002c2514000b06450002c294c000b05430002c14fc000b053b0002c2a5c000b05370002c2dfc000b084d0002c0c84000b04850002c11fc000b04870002c28ac000b02d70002c2f6c000b04cd0002c131c000b04c50002c132c000b04c30002c1324000b0aa10002c001400230011000cc201c00330025000cc0074003302f9000cc00640063080d0018c23ac0063043d0018c0284006300950018c159400630b990018c205c006301190018c30fc0063080b0018c111c006300310026c124c009b04a10026c2474009b08090026c0c3c009b029f0026c02ec009b05510026c06cc009b00d10026c2814009b01950026c04ec009b07d90504400c6088e0031808c800c6087a003185ed800c609aa00318267800c6093a00318360800c6097e00318260800c6040a003181b7800c60aa200318404800c61446003180d9800c601760031806c80342003302f9000cc0bc400330005000cc177c0033084d000cc14fc00330bdb000cc1354003304cf000cc131c003304c5000cc130c003304a7000cc127400330611000cc1b04003304bd000cc025400330099000cc0064006302050018c15440063055f0018c2e64006308090018c2184006300f70018c1e840063079d0018c10dc006307530018c1594006305530018c05d40063011904ce40076004a001d8178800760c8a001d80008007614a6001d82a1800760022001d8403800760a7e001d829d800761542001d83f6800760d4a001d828c8007609ae001d81a6800761046001d82ef80076128a001d854b800760a6e001d85bf80076109a001d81908007608fe001d82438007605ae001d823b8007608ea001d85ed8007609aa001d826780076009a001d800e800c610a20031801e800c6006200518028801d60aca00758475801d6095e00758319801d6093a00758308801d6043a00758027801d6096200758360801d606de00758405801d6040a0075820c801d6118200758404801d60efe05668028c150c00a3053f0028c14ec00a30aa10028c03dc00a300050028c2f6c00a304450028c046400a30b6d0028c106400a30a9b0028c013c00a305610028c203400a300050028c2f6c00a300f70028c2db400a304290028c288400a30b370028c2d8c00a302fd0028c154c00a3031d03584013e09aa004f82678013e094e004f825d81272003b02f1000ec135c003b0543000ec14fc003b031f000ec1914003b04d5000ec133c003b055d000ec157c003b0803000ec13ec003b04a7000ec23ac003b072d000ec1274003b0611000ec154c003b04b1000ec0074009f00bf04054013605e2004d82a1801360a7e004d829d8013609ae004d818f801360c8a004d826a80136099e004d83518013610c2004d854e801360aba004d82af801361006004d828680136094e004d8475801360aa6004d824e801360c22004d825880136003a004d805f8202a004b06450012c0004004b0a530012c150c004b00110012c201c004b053f0012c14ec004b0aa10012c1fb4004b06a50012c1464004b04d70012c0d34004b08230012c177c004b09450012c2a5c004b05370012c2dfc004b084d0012c0b5c004b0bdb0012c0eac004b04410012c0134004b08eb0012c026c004b05650012c0094009f0adf0027c2dbc009f08610027c0c74009f05530027c1574009f072d0401401360002004d8352801360a32004d826b801360fda004d81d5801360c8a004d8529801360a86004d800880136100e004d829f801360a76004d855080136069a004d8411801360bbe004d84a280136152e004d829b8013616fe004d842680136063e004d81908013601d2004d824280136090e004d85158013605ae004d826380136098a004d8261801360c66004d82af8013610c2004d80268013e05f2004f80488013e013e004f840b8013e1732004f84108013e0972004f835d8013e0f3a004f82de8013e061e004f814f8013e0aa6004f824f8013e0956004f82a88013e0c1e004f82fa8013e1012004f82b28013e0346004f8237827ba009b00f70026c0eac009b04410026c2f6c009b04d50026c133c009b003f0026c1594009b04ab0026c1274009b04b90026c12ec009b08170026c23bc06dd003f8220800fe0232003f80a582dc2004704d50011c1344004708090011c29540047049f011d40046000200118352800460a32001183228004614a6001182a1800460a7e0011829d80046154200118002800460fda0011826b80046069a00118411800460bbe001184a280046152e0011829b8004616fe001185158004605ae001185ed80046099a0011826580046099200118429800460022002381d58008e010a00238011800fe004a003f82af800fe121a003f807b800fe17c2003f803b800fe11b2003f839f800fe16c2003f8022800fe1412003f803281882004b04d70012c0eac004b04410012c177c004b084d0012c2f6c004b06450012c131c004b04c50012c130c004b08eb0012c1594004b01190012c052c004b0adf0012c2dbc004b0b710012c276c004b01b90012c154c004b00f70012c2ebc004b0b990012c1acc1005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2580a2800960372002582748009602d204f0800ec201c003b060d000ec2f6c003b04c9000ec1b04003b0a8d000ec0bbc003b026d000ec1b74003b01d1000ec2a94003b00d3000ec038c0ed100118000800460d4a0011828c800461046001182ef80046109a001183228004614a600118002800460c1a001184068004611d6001182b28004602320011821e800460ac2001182a1800460642001182428004608fe001182438004605ca0011823a8004609aa0011826880046099e0011826380046098a001182618004605f2001183e3800460022001d840380076149e001d8045800761732001d8136800760dba001d80e8800760cda001d800c80076093a001d850780076097e001d8259800760d16) (ReplayFast.packedGroup 2 0x12c1834004b05df0012c2134004b0bdb0012c131c004b04c50012c130c004b022f0012c089c004b0b990012c2e94004b0145046840076100e001d82ef80076109a001d82b2800760c1a001d828c8007617b6001d826a80076099e001d826380076098a001d826180076093a001d817d80076003a00258117800961732))))
def a12 : List (Nat × Nat) := [(2,0xf3052024010a019), (8,0x1e60a90520214062019), (12,0xed60f307883001720b005702b41520a4046022010c07902c010407002f), (14,0x35798d01f00f306783201700ae054829012809104602200dc04f02080e006000e), (17,0xc680f3060829806c02e), (18,0xd5e0f306282f01620a904881e409e04902080f806002f), (31,0x1500790280124060029010006402200e), (39,0x1e60c1054829013a094)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7982ab801e600f2007b82b2801ee118e007b8441801ee049e007b81868280a00f30a9f003cc2f0c00f30645003cc153400f30549003cc151400f30541003cc14f400f305df003cc251400f30a95003cc213400f30bdb003cc156400f30447003cc2d0400f300e1003cc156c00f30051003cc154400f30077003cc0c7400f301bb003cc1e8c00f305d9003cc2ebc00f3035f003cc0c3c00f30bad003cc2d7c0ce100778426801de00a2007782a8801de17b6007782ac801de088e007785a0801de033e007780c1801de01c20077806f801de0cfa007782ad801de0aaa00778266801de099600778264801de14720077803a801de14120077802f801de0d1a007783af801de06be00778233801de0c9a00778160801de0aa6007780b78246a00eb004b003ac05c414b1005185ed801460ab20051822380146168200518070801460aaa0051818a8014609920051847c801460366005184c680146124608488026c0074009b053f0026c150c009b05470026c152c009b05df0026c2134009b0bdb0026c0044009b00050026c1564009b04470026c2d04009b01950026c060c009b01350026c039c009b067d0026c156c009b05570026c1554009b02d70026c1334009b04cb0026c1324009b048b0026c128c009b05bd0026c2b3c009b0ac10026c1984009b0bc30026c12cc009b04b70026c0d1c009b0bff0026c0e94009b05510026c226c009b05530026c00c4009b05bb0026c0c24009b004d0028c159400a301b30028c28e400a308ff0028c282400a307d90028c062400a3046b0028c13e400a307f90028c00cc00a301210028c2a7400a3028905d7401360d5e004d81828013604fa004d859982eba006305df0018c213400630bdb0018c226c006305530018c1564006304470018c2d04006301950018c037c006300db0018c1554006304330018c156c006304c70018c1314006303150018c130c00630bd30018c2e64006300250018c1594006308c70018c178c00630aa10018c0b1400630baf0018c20fc006301210018c27cc0063000b0018c2c9c0063083b0018c1a4413d5002585ed800960ab200258223800961682002580ca800960aaa00258266800960996002582648009608de0025851c8009615e6002583e982822003b0557000ec0004003b04d5000ec133c003b053b000ec28a4003b0a9f000ec122c003b04a3024e40046000200118322800460a9a001182a4800460c66001182c48004606ba001182ab800460a7e0011824580046094600118514816f2000b06450002c131c000b04c50002c130c000b00050008c23940023008d0008c22c4002302170008c156c00230a530008c208c002305430008c2e640023053f0008c027410290005817c8001600020005823b800160c8a000582a6800160a92000582a2800160a820005801280016000a0011828c800460d4a00118133800460aaa001182ab800460ab2001182ad800460022001d85688007611c2001d803980076003a003180e9800c60d2a003184bd800c6037e00318245800c6142a0031811f800c60c7a07068012c0004004b06450012c1534004b05490012c1514004b05410012c14f4004b05610012c155c004b055b0012c0094006304b30018c00c4009b0a9f0026c0d64009b0b430026c026c009b021704ad400c6094608548012c155c004b06510012c1914004b054d0012c1524004b05450012c1504004b0ad10012c2384004b00730012c1954004b001d0012c06fc004b01f505164007606b2001d804780d6a000b02f90002c11dc000b06450002c1534000b05490002c1514000b05410002c0014003b0555000ec155c003b0559000ec156c003b0011000ec2b44003b08e1000ec01cc003b026d000ec074c003b0293000ec1a54003b097b000ec08fc003b063d000ec2f1c0db90011817c80046000200118322800460a9a001182a4800460a8a0011826a80046099e00118259800460022001d846580076177a001d854f80076187e0b428008c128c002302330008c08c400230a9f0008c2d0c002302a9047a400160c8a000581908001614a6000583f68001609ae0005823f80016090a000582a18001607560005829f8001614d20005804d8001614f2000581988001604da0a728000c1914000304c70000c1314000304c30000c0004000b03210002c294c000b07ed0002c1a94000b08230002c11fc000b04850002c150c000b05190002c177c000b053f0002c135c000b084d0002c00140023060d0008c2034002305610008c23ac002305650008c0044003b03ab000ec0064003b0a69000ec0274003b0a79000ec2e64003b026d053940066087a001982ef80066109a001985ed80066098e00198262800660986001985b78006615be001982a9800660372001980dd8006617320019835982eba002300010008c208c002305df0008c2134002306450008c294c002300050008c18340023080d0008c23ac002305650008c1574002305610008c0b7c002306a50008c1464002305430008c1fb4002303210008c2f6c002304c70008c1314002304c30008c004400330019000ec19a4003b021f000ec235c003b01d3000ec2024003b0baf000ec2854003b026d000ec097c003b0261000ec2e64003b001d0012c0bf4004b00c30012c19940aa5001d80a28007601e6001d80dd8007609e6001d85ba80076026a001d807781e3a00330011000cc0004003306a5000cc146400330823000cc177c0033084d000cc191400330a53000cc00140033060d000cc2034003308eb000cc159400330119000cc10f40033055d000cc1584003307ed000cc135c0033034d000cc251400330543000cc14fc0033053b000cc2a5c00330537000cc2dfc00330321000cc12140033047f000cc121c00330a2b000cc0b5c00330475000cc2f6c00330315000cc132c003304c9000cc201c00330a1b000cc2f840033001d000cc124c003304a1000cc202400330799000cc284c00330025000cc1c04003306bf000cc0064006308170018c113c006309430018c038c01a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8381708020e091a008384d7819c200f7033f003dc191400f7054d003dc152400f70545003dc150400f7053d003dc177c00f70945003dc2a5400f70575003dc2dfc00f70359003dc2a7c00f70bdb003dc156400f70447003dc2d0400f700e1003dc037c00f70555003dc10cc00f704cd003dc131c00f704c5003dc132c00f704c3003dc132400f7035b003dc2d4400f70079003dc2e6400f708f7003dc22b400f70a09003dc2e8c00f705cd003dc054400f7082f003dc017400f70889050b401e6067e00798322801e60a9a007982a4801e60a8a007982a0801e60a7a007982ef801e6128a0079854a801e60aea007985bf801e6109a007985ed801e60ab200798223801e61682007982aa801e60866) (ReplayFast.packedGroup 2 0x42c1294010b02bf02f14020e00020083819f8020e0aea008385bf8020e06b20083854f8020e0866008385ed8020e0c8a008382a68020e0a92008382a28020e1746008384458020e0092008380548020e042e008383108020e0202008384418020e0aca008382528020e0b7a))))
def a13 : List (Nat × Nat) := [(0,0x79829010a019), (2,0x3cc1800a80520214082031), (8,0xf3060029010a040), (12,0xd5e0f306782a00f204902080c0052019), (14,0x5f80e203cc148085), (18,0x1c0c3880f306002000fa0790388104060029), (24,0x6af2e815503880f307803001700ac05401f40820300148074024004), (38,0x7101e60c00540290132085), (40,0xe061c407981f40f204101800b4052024), (58,0xbc04a010007903380dc060029), (59,0xe061c407983c418009804001e408203001680a4048018), (60,0x35787101e60f1060026008203001680a4048018), (61,0xd5e1c407983001580a804c0104060018), (65,0x1dacb5017809404701e60bc05d82dc15a0a8052026010a0710328104076037), (66,0x3fc1fa0f907983c016e0a8)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x608033c0c5400cf04c90033c055400cf0159042440186022a006183b380186125a0061809a80186085600ce8026c0044009b00050026c0004009b02d70026c2f6c009b06450026c1534009b05490026c1514009b05410026c14f4009b04c70026c1314009b04c30026c1564009b055b0026c19f4009b04470026c2d04009b00db0026c04d4009b01690026c0654009b001d0026c14fc009b05430026c151c009b054b0026c177c009b09450026c2134009b0a950026c013400c30a9f0030c0cfc00c303590030c15d400c30bc30030c2dfc00c3007b0030c018400cf042d0033c109400cf00670041c2e6401070083004dc163c01370217004dc2b6c01370883004dc026c013b0311004ec184c013b0553004ec1994013b04ff004ec1894013b0309004ec0c74013b0baf004ec041c013b04e5004ec0c1c013b009d0061c1594018707170061c273c0187030f028340276003a009d829f802760a86009d82a3802760a96009d831280276175e009d827f80276063a009d800080276153e009d85e1802760c8a009d82a6802760a92009d82a2802760a82009d829e802760bbe009d84a280276152a009d8426802760ab6009d82ab8027617b6009d826880276094a009d83ed802760b7a009d82a880276091a009d84f9819c201370645004dc153401370549004dc151401370541004dc14f40137001d004dc14fc01370543004dc151c0137054b004dc177c01370945004dc2a5401370001004dc013401370575004dc156c01370011004dc00140137007b004dc0b5c01370359004dc0cfc01370b7f004dc018401370425004dc130c013704c7004dc13140137067d004dc156401370447004dc2f6c01370b41004dc10b401370067004dc2e6401370083004dc163c01370217004dc220c0137020b004dc2b6c0137042f004dc2a7c01370bc3004dc213401370195004dc060c01370169004dc037c013700db004dc155c01370555004dc1334013704cb004dc13240137009b004ec2824013b009d0061c1594018704a50061c178c01870bbd0061c0c74018706b90061c1744018707d30061c0d7c018702a302a8402760a96009d82ef80276109a009d832280276028e009d80dc8027613b2009d847880276020e009d807d802760aa6009d85d78027603ce0578804dc000401370bdb004dc19140137054d004dc152401370545004dc15040137053d004dc1354013704cf004dc012c01370139004dc1b940137087f004dc26bc01370957004dc1234013701cb004dc1274013706b9004dc12940137030f004dc1594013701b903a44020e109a008385ed8020e0ab2008382238020e1682008380718020e0cfa0083818a8020e0992008380438020e11fa008382b28020e1092008384638020e02b6008384418020e10a609388033c000400cf033f0033c191400cf054d0033c152400cf05450033c150400cf053d0033c007400cf053f0033c150c00cf05470033c152c00cf05df0033c251400cf0a950033c15d400cf0b7f0033c2a7c00cf0bc30033c0d6400cf06730033c213400cf00e30033c036c00cf055b0033c156400cf05550033c0b5c00cf04770033c2f6c00cf04d50033c134c00cf00670041c163c0107088b0041c2b2401070a930041c2aec010700630041c0bcc010700b50041c0914010701e10041c19c4010707d70041c1cd40107035f0041c0b6c010702a1035c4018e0a96006382ef8018e109a006383228018e0cf2006383ee8018e0bda006382bc8018e0b6e05528030c000400c300110030c001400c3001d0030c14fc00c305430030c151c00c3054b0030c013400c3007b0030c0cfc00c306450030c153400c305490030c151400c305410030c14f400c305df0030c251400c30a950030c15d400c30b7f0030c2a7c00c30bc30030c0d6400c306730030c213400c30bdb0030c156400c304470030c2d0400c300e30030c037c00c305550030c10cc00c3067d0030c156c00c302d70030c11dc00c304cd0030c132c00c304c90030c020c00c300630030c019c00c3058f0030c222c00c30ac90030c26cc00c30a930030c146400c30abb0030c018401370679004dc27b401370a19004dc221401370a09004dc231c0137097302b2401860eb20061816c8018609aa006182698018605e6006180308026e13d6009b84428026e04ee009b80e38026e0456009b80998091200cf055b0033c2f6c00cf021b0033c216400cf0c3f0033c0a7c00cf063d0033c154400cf09770033c226c0aa50063800e8018e01be006382ad8018e0ab2006382aa8018e05ae006383228018e0a9a006382a48018e0a8a0063804d8018e00c600678033802760b1e009d804780276042e0884804dc14fc01370543004dc151c0137054b004dc177c0137084d004dc2514013700e7004dc038c01370559004dc155401370bdb004dc19140137054d004dc152401370545004dc15040137053d004dc134c0137009b004ec163c013b088b004ec2b24013b0a85004ec1f74013b0a93004ec154c013b0579004ec2aec0b6d009b82ad8026e0ab2009b842c8026e1672009b814f8026e05ce009b82a88026e031204f88041c0004010700110041c00140107001d0041c14fc010705430041c151c0107054b0041c01340107007b0041c0cfc010706450041c1534010705490041c1514010705410041c14f4010705df0041c251401070a950041c15d401070b7f0041c2a7c01070bc30041c0d640107084d0041c2f6c010705590041c111c01070b410041c060c010701690041c039c010700e30041c037c010700db0041c1554010704330041c19f40107055b0041c155c010704d30041c131c010704c50041c0c54010704c30041c132401070b990041c22b401070083004dc2124013708fd004dc163c01370217004dc2ce401370883004dc0b9c0137008f004dc019c013704f9004dc11a40111008f823b8023e08ea008f82b38023e009209ea8044c11b4011301890044c063c011305510044c154c011300850044c1594011301470044c06e40e91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x84d004dc134c013704d1004dc0aa40137009b004ec0c74013b01bb004ec06a4013b06a7004ec2ebc013b028702a94026e0552009b80418026e0bbe009b84268026e17b6009b82668026e098e009b82628026e0996009b82618026e0992009b804d80276175e009d83598027604d6009d82a98027616ba009d82fa802760be6009d80638027609e6009d859580276033e009d80b58027602da009d855a802761412009d82be80276031a080e804dc2f6c013704c3004dc0c2c013700f3004dc018401370b09004dc206c0137050d054e4020e0bbe008384268020e17b6008382638020e098a008382618020e0c1e008380778020e01da008382a98020e00ce008385cc8020e0d66008385d78020e0376) (ReplayFast.packedGroup 2 0x26e0876009b80a58026e0106009b82a18026e0a7e009b829d8026e17b6009b82638026e098a009b82618026e0136009d85cc8027601ea009d80dc8027616e6009d80b480276019e009d827980276088e009d82278027605fa009d84058027612fe0816804dc177c0137))))
def a14 : List (Nat × Nat) := [(38,0x3880f306002a0148085), (48,0x6002000f206803081780a004902080e0060020), (49,0xd0e12e07983c417c09f03200f806e03001780a8052026), (51,0xe060f303881bc0c804f), (65,0x6af079833c18007903781a00c804f0248104070030), (68,0xed617007983c016e0a803d81c40d806b02080ec060029), (71,0xaa812804280e006e030014809002200a), (77,0x35799701e60cf06503181800af03c81900a804f0248104060029)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b90061c12f40187024d0061c052c01870ad10061c001c018703bb0061c1544018706c90061c108c0187046f0061c0c14018709050061c05f40ead00c1804180306062e00c18005803060bbe00c1842680306000a00c1830680306000200c1823b8030608ea00c185ed803060c8a00c182a6803060a9200c182a2803060a8200c1829e80306099e00c1826380306098a00c1826580306098600c18264803060aaa00c182ab803060ab600c185a480306087200c18275803060aa600c1824380306091600c182468030608f600c1844d8030602de00c181ac8030612b600c181b0803060aa200c1804e80306175e00c182f48030617be00c1816980306173200c1804f803060dda00c1835e80306041e0518804fc027c0183014b0060c001c018301030060c0454018306e30060c061c0183017d0060c1d1c0183082f0309402760ab6009d8258802760aae009d824f802760fd2009d82eb8027609aa009d826980276128e009d82fc8027605aa009d83218027609c6009d828b802760a2a02448041c002c010705df0041c2134010700050041c2f6c010704d30041c133c010705650041c011c01070b450041c12ac010705530041c01a4010705570041c156c0107089b0041c185c010704eb0041c12c4010705e10041c15440107048b0041c1ee401070a5d0041c0a540ddd006984758157a001705df0005c2134001709450005c00140017060d0005c000400170bdb0005c1914001704d50005c002c00d305650034c12ac00d300470034c146400d300830034c294c00d307ed0034c135c00d3004d0034c150c00d3035f0034c0d3400d303ab0034c0cc400d304b10034c12e400d304bd0034c12ec00d3053f0034c17ec00d300f70034c001c00d3080b0034c0eec00d305510034c0dbc00d3053b0034c2ebc00d300910034c108c00d300130034c2a5c00d301210034c1cbc00d305370034c00f400d30069004ec049c013b0b7f004ec26c4013b07a7004ec1f24013b0be3004ec2a74013b0553004ec2024013b0a55004ec076c1439008380028020e099e008382ab8020e0ab6008382eb8020e0fd2008383ca8020e0c2e008382758020e0962008383188020e09160083848181412008f05650023c2f6c008f06a50023c1804008f064b0023c154c008f089b02f04002e0c8a000b82a68002e0a92000b82a28002e0a82000b829e8002e0bbe000b84a28002e152a000b80028002e0002000b823a8002e099e000b82628002e0996000b82618002e0992000b818b8002e008e000b80418002e0aae000b82ad8002e003a000b83ca8002e093e000b82758002e0962000b826c8002e178e000b81708002e090e000b82458002e091a000b81ac8002e0ce2000b8005802760a32009d804d802760d7a009d812c802760dee009d8376802760fd2009d84a5818c2013704c5004dc130c0137020f004dc1bd40137025703764002e0c1a000b83228002e0a9a000b82a48002e0a8a000b82a08002e0a7a000b84ad8002e05ae000b819f8002e0bbe000b84a28002e152a000b82ba8002e16fe000b84308002e0ab2000b82258002e0ab6000b82588002e0aae000b824f8002e177a000b82aa8002e084e000b823b8002e08ea000b82638002e098a000b82618002e0296000b807b8002e000e000b804d8002e06be000b804e8002e0026000b80058030606b600c182b380306173a00c1802480306173200c184c480306013e00c1851d8019a013b0007004ec1564013b044b004ec1554013b0477004ec11d4013b0bdb004ec1914013b054d004ec1524013b0545004ec134c013b0753004ec00f4013b0053004ec26bc013b0735004ec26dc013b0567004ec0b9c013b058f004ec2cec013b0b3901ad4026e0bbe009b84268026e17b6009b82698026e099e009b800a8026e0ea6009b801e8026e1356009b842e8026e0e62009b82a88026e175e009b81838026e05aa06ee8041c00140107060d0041c0b5c01070bdb0041c191401070a530041c1fb4010706a50041c150c010705190041c14fc010704d70041c01340107053b0041c20540107034d0041c0cc4010704b90041c12ec01070a970041c2a6c010704430041c052c010700070041c0eec010705370041c0244010704230041c004c01070b7f0041c218416350047818b8011e0bbe004784268011e000a004780228011e00ca004783528011e0a32004782fe8011e008e004c8032c177c00cb084d0032c011400cb031d0032c133c00cb05570032c156c00cb07950032c297400cb04eb0032c18c400cb048d0032c07ec00cb0baf0032c17a400cb01b102a8401360002004d826a80136099e004d8190801360fda004d826b80136090e004d81af801360952049c8023c177c008f084d0023c131c008f04c50023c130c008f04b10023c12e4008f04bd0023c156c008f05510023c1fb4008f05630023c06c4008f01af0023c068c008f06490023c2ebc008f0b990023c25b40aa5004580008011609aa00458267801160fd2004580d9801160642004583f6801160d4a004582a880116090e0045828c80116097a0045830f80116093a0045825480d7a000b00010002c0b5c000b04770002c11d4000b06450002c1344000b04cd0002c131c000b04c50002c132c000b04c30002c0044000b00050022c0134008b031f0022c0c84008b0a530022c1fb4008b06a50022c208c008b0a2b0022c1584008b055d0022c23ac008b05430022c16cc008b05190022c1404008b05df0022c14fc008b061f0022c03a4008b09450022c2134008b053b0022c2054008b035f0022c0d34008b03e70022c2a5c008b043b0022c052c008b05370022c2dfc008b00830022c026c008b08070022c1e6c008b0a1b0022c0274008b00450023c06e4008f01bb0023c06a4008f0b990023c2ebc008f06b302a94011617b600458266801160996004582648011609e60045849b8011601c60045802380116008a006585b58019614120065803281882013b0807004ec0bf4013b00c1004ec2a94013b0a13004ec076c15b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5df0026c2134009b0bdb0026c131c009b04c50026c130c009b02fb0026c12c4009b04b70026c2b3c009b00110026c1544009b067d0026c06cc009b046f0026c0344009b00db0026c060c009b01950026c1f3c009b09c90026c05cc009b080f0026c1904009b057d0026c1dac009b00b905004002e0a96000b84118002e0a8e000b800e8002e0a86053e8002c00140017060d0005c0004001706450005c1534001705490005c1514001705410005c177c0017084d0005c002c009b00830026c0304009b03210026c294c009b07ed0026c1a94009b055f0026c121c009b047f0026c150c009b05190026c10fc009b00450026c14fc009b04d70026c0134018708150061c0d7c018703310061c124c0187) (ReplayFast.packedGroup 2 0x20e0ab2008385ed8020e0ab6008383d68020e032a008380c18020e0aaa0083821c8020e098e008382628020e0986008382378020e1222008383e78020e101e008380b98020e0afa008385008020e0172096a8026c1554009b04390026c156c009b05590026c002c009b))))
def a15 : List (Nat × Nat) := [(2,0x6af07982a0148085), (5,0x35703cc148085), (34,0x3b583cc1820a404282040f2041), (35,0xed60f3064830410a078), (38,0x7101e60bd05202140f2049), (50,0x6af0e203cc1820a404282040f204f), (52,0xe283e41e604e), (65,0x1abc3880f306002000fa079024810403a014), (77,0xf807983a01920c60620260110086), (78,0x7101fa0f3070830413808a), (79,0x38183cc10007f03c81d80e206102480e0052011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b7000bc19bc002f0a27000bc1274002f0981000bc0b84002f0575000bc19c4002f004d000bc005c010705890041c18340107009d0041c220c01070baf0041c17a4010706ed0041c180c010702d30041c083c010705530041c2e640107030d0041c041c0107002d0041c048c16c9002d85d7800b617b6002d8263800b6098a002d8261800b6005a008380c28020e00b60083826e8020e0ec60083808d8215a00b70baf002dc043415fd002d80b7800b6175e002d821c800b6158a002d857f81b8a002f004d000bc1914002f054d000bc1524002f0545000bc1504002f053d000bc002c002f05df000bc2514002f0a95000bc155c002f0005000bc156c002f04b7000bc289c002f0001000bc1354002f04cf000bc2604002f0671000bc1284002f049d000bc0b84002f066f000bc11dc002f002b000bc2e04002f0555000bc10e4002f001d000bc14fc002f0543000bc151c002f0559000bc2134002f0475000bc2f6c002f04c7000bc1314002f04c3000bc19f4002f07ad000bc036c002f0169000bc060c002f019f000bc020c002f0643000bc0c3c002f005b000bc154c002f016f000bc005c005b0b990016c2ea4005b02f90016c0284005b008b0016c00b40b1d001782ac8005e0896001782ad8005e17b6001783228005e0d5a001780e18005e1292001781838005e06b6001782b68005e002e0730802dc156c00b70ab9002dc016c00c9008380c18020e01b6008382ac8020e0896008382aa8020e08720083818b8020e17b6008382638020e098a008382618020e175e008383768020e159a008384848020e041e0083857f8020e101e008381868020e0afa008380b981b8a00cb0ab90032c156c00cb04b70032c134c00cb04d10032c133c00cb04cd0032c132400cb0a910032c190c00cb02c30032c0a0400cb06b50032c1ac400cb06c70032c0a240f49005b81608016e0d5a005b82dd8016e0536005b83d78016e051a020e8026c155c009b000b0026c0014009b055b0026c12dc009b0a270026c1284009b066f0026c00ac009b05df0026c2134009b04770026c11d4009b04d30026c1344009b04cf0026c131c009b04c50026c132c009b04c30026c0c74009b06ef0026c1ebc009b009d0026c0044009b01a90026c06e4009b05530026c2e64009b0ab90026c1ac4009b06c70026c0a6c009b04d9027a400ae0016002b8002800ae0aae002b8250800ae0ab6002b82ef800ae109a002b823b800ae098e002b8262800ae0986002b828c800ae009a002b8513800ae178e002b80158016e063a005b801b8016e0aa2005b82ec8016e0f5e005b804e8016e0022005b80d48016e0372005b82a98016e1732005b855c8016e09fe005b81568016e05660702801bc0074006f053f001bc002c006f05df001bc2134006f0bdb001bc1914006f054d001bc1524006f089b001bc06cc006f0553001bc1624006f006505a4400ae0c8a002b82a6800ae0a92002b82a2800ae0a82002b829e800ae0016002b82ef800ae128a002b854a800ae0aae002b8002800ae0a32002b8026800ae144e002b8000800ae09aa002b8267800ae1302002b8338800ae0942002b824e800ae05c2002b85e3800ae177a002b82aa800ae0872002b800e800ae109a002b823b800ae17b6002b8263800ae098a002b8261800ae0056003783f4800de006e005b82a88016e1136005b82a98016e1692005b83ca8016e0c62005b80f48016e175e005b85708016e1732005b811682692006f0645001bc1534006f0549001bc1514006f0541001bc14f4006f05df001bc2514006f0a95001bc15d4006f060d001bc220c006f0559001bc19c4006f044b001bc1464006f0317001bc155c006f04a1001bc1554006f084d001bc131c006f04c5001bc130c006f04c9001bc0274006f0baf001bc17a4006f0603001bc0454006f090b001bc0b4c006f0553001bc0d7c006f0b99001bc142c006f0a8d001bc05bc006f00cb001bc305c006f0145001bc2b9c006f0705001bc0be4006f035b001bc1b8c006f058f001bc0bbc006f0181001bc016c006f015d0270400ae0002002b826a800ae0016002b8002800ae099e002b828c800ae009a002b84c0800ae067e002b8322800ae0a9a002b82a4800ae0a8a002b82a0800ae0a7a002b82ef800ae128a002b854a800ae0aea002b85bf800ae0aae002b8513800ae0ce2002b8250800ae093a002b8170800ae178e002b85de800ae0aaa002b821c800ae062e002b82ac800ae084e002b800e800ae0ab6002b8426800ae08ee002b823a800ae17b6002b8263800ae098a002b8261800ae0022002b833e800ae0f5a002b806d800ae01c2002b8072800ae0306002b8041800ae0aa2002b8060800ae085e002b8239800ae0186002b801a800ae006e002b82b3800ae101e002b82be800ae02e6002b801580316021200c58056803160dc600c5817780316061a07048061c15640187044b0061c155c018704a10061c1354018704cf0061c1274018702e10061c156c01870bdb0061c19140187054d0061c1524018705450061c131c018704c50061c130c018707330061c1f5c018703070061c0d7c018705070061c22ec018706ad0061c0c3c0187035b0061c2e640187050b0061c1ddc018707050061c08140b1d00c180c18030601b600c182ac80306089600c182ab80306094200c1826a80306099e00c1824e8030605c200c182aa80306087200c182ad803060bbe00c184268030617b600c1826380306098a00c18261803060f9e00c180b7803060aa600c180608030e0e6600c381838030e0d5a00c385488030e173200c384cc82eba018305df0060c2134018305550060c060c018304390060c1f3c0183016f0060c154c01830ab90060c05cc018305590060c112c018305570060c12840183055b0060c2f6c018304d50060c134c018304c70060c1314018304c30060c0b9c018300370060c09140183080f0060c15f4018301110060c2b34018307570060c2ebc0183030d0060c0514018306430060c1c0c01830b990060c19ac15e1) (ReplayFast.packedGroup 3 0xbaf0041c177c0107084d0041c1544010701210041c2f6c0107089b0041c154c01070ab90041c11bc010705550041c10e4010703170041c1564010706450041c134c010704d10041c24440107005b0041c0134010709150041c29c4010703090041c2d2401070aad02bc401360ab2004d8226801360aaa004d8213801360256004d80cb8013613e605a4800bc11dc002f000b000bc0014002f002b000bc2e04002f0317000bc0074002f053f000bc155c002f04a1000bc156c002f0559000bc1554002f0645000bc1534002f0549000bc1514002f0541000bc14f4002f05df000bc2514002f0a95000bc2134002f0001000bc11d4002f0bdb000bc1354002f04cf000bc131c002f04c5000bc130c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b82ef8022e109a008b800b8022e0aa2008b801b8022e062e008b800e8022e0a7e008b82a18022e0a8e008b82ad8022e0ab2008b82ab8022e0aaa008b85ed8022e099e008b82638022e098a008b82618022e0106008b81708022e0836008b82758022e0022008b83d68022e01b6008b80c18022e032a008b84c88022e1392008b8407815f20107) (ReplayFast.packedGroup 0 0x8b80058022e175e))))
def a16 : List (Nat × Nat) := [(11,0x3880fd079829010a079), (21,0x3880f3064029010a079), (22,0x35783cc1c008003f81e40e206802d014006e01d), (27,0x7101e60a404282040fa079), (38,0x38816104001f40e806101c008003a014), (45,0xd5e0f307001e40b4059), (50,0x3880ff07e83cc1e00e1), (65,0xd5e6870e203f01e60e004001e403a014), (69,0x7101e60e005202140f201d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x611000ec0bec003b0bdb000ec0114003b024b000ec0924003b0095000ec10fc003b0703000ec0c34003b0a51000ec060c003b00d5000ec02f4003b00bb000ec201c003b097d0404400460016001180028004600020011800a800460fda00118352800460a320011826b8004606be001183cf8004605f60011825680046069a0011818f80046064200118074800460c8a00118529800460a860011829f8004608fe00118515800460bbe001184268004617b600118008800760ac2001d82ae8007611d6001d82b280076087e001d800e8025e0aa20097825b8025e0982009784058025e102e009783318025e012e00a182788028601a200a185bd80286100e00a1817e8028603ce0552804bc23ac012f0663004bc1304012f05df004bc2134012f0565004bc0c7c012f0321004bc1464012f00e9004bc134c012f04d1004bc131c012f04c5004bc130c012f04c9004bc05a4012f019f004bc022c012f0553004bc1acc012f0287004bc0b0c012f0b99004bc142c012f0a8d004bc1bc4012f00970050c2b8c014307050050c084c174d008b82ef8022e017e008b82fa8022e0c1e0bb8800ec177c003b084d000ec1594003b043f000ec0bec003b0543000ec14fc003b053b000ec1464003b0bdb000ec06cc003b001d0045c064c011706b30045c154c011700170045c17d40117060f0045c202c011700370045c12d40117002b054d400de09e2003782da800de100e00378102820220057046f0015c177c005709450015c0c54005701830015c06540057019f0015c1f3c00570a650015c066c0057016d0015c19040ff1001d82ef80076109a001d82b2800760366001d821f800760a32001d85ed80076098e001d8262800760986001d8264800761732001d854680076028a001d807a8007600ce001d817c800761352001d80b48033a002f05df000bc2134002f0bdb000bc154c002f0b7b000bc02fc002f019f05d9400560016001582ef80056109a00158002800560002001582ab800560ab2001582ad8005600560015800b800560aca0015846380056002a001d8258800760966001d825b800760cc2001d85dd800760022001d82a8800761532001d81ad8007611c6001d828c80076003a003785d7800de058a0622800ec2f6c003b04c7000ec1314003b04c3000ec06d4003b0121000ec040c003b07ad000ec036c003b0135000ec0654003b0839000ec1e04003b09c9000ec203c0af900158005800560bbe001584268005600560015800b800560aca00158002800560aae001582508005617b60015826a80056099e001584c080056002a001d83dc80076003a00378163800de0bc20037844d8154a003b000b000ec0014003b0557000ec1284003b05df000ec2134003b002b000ec005c003b0565000ec1354003b04cf000ec2604003b0015000ec1ee4003b031d000ec2ebc003b0001000ec0cfc003b0645000ec1534003b0549000ec1514003b0541000ec14f4003b0945000ec2a54003b0575000ec2dfc003b08c7000ec256c003b049d000ec0b84003b0bbd000ec1564003b044b000ec0074006f055b001bc1554006f0477001bc11d4006f0bdb001bc131c006f04c5001bc130c006f0011001bc07b4006f07ad001bc2e64006f00db001bc035c006f00e3001bc0284006f09af001bc159c006f0b23001bc2c3c006f0013001bc0d7c006f035b001bc2554006f058f001bc1df4006f02f3001bc02d4006f0b35001bc2d4c0aa1001580008005609aa0015800580056000a001582678005613020015819f800560c8a001582a6800560a92001582a2800560a820015829e800560bbe001584a280056152a001582ba8005616fe001584268005600560015800b800560aca001584638005612b60015833980056153e001582ab8005609420015824e8005605c2001582ac8005608960015800e800560a7e001582a1800560a8e001582ad800560aaa001581788005608ee0015823a8005617b60015826380056098a001582618005610fa0015814c80056053a001585cc800560a320015808280056006e00158008800560cfa00158219800560c56001580508005601b60015806b8005601ba001584d78005610f6001582b38005610c6001582bc80056164200158451800560e5e00158549800560b1e0015800980056002a008b855d8022e10ee008b80f38022e06b6008b81af8022e05460a98801bc155c006f04a1001bc21f4006f04d5001bc1344006f04c5001bc175c006f07e9001bc251c006f0903001bc081c006f066d011e400ae0aae002b8005800ae000a002b8567800ae144e00c0800bc002c002f05df000bc2134002f0bdb000bc005c005705510015c226c005705530015c022c0057002b001bc1fa4006f01e9001bc2d24006f07950318400ae0ab2002b8005800ae0bbe002b8426800ae002e002b82a8800ae08de002b801b800ae17b6002b8002800ae0aae002b8250800ae09aa002b8267800ae0002002b8045800ae0186002b854f800ae1786002b824e800ae05c2002b8488800ae0cde002b819f800ae0616002b844d800ae0aa6002b855c800ae08ee002b80158031e170200c7817f8031e0aaa00c7821c8031e062e00c7800e8031e0ab600c7823a8031e098e00c782628031e099600c782618031e002200c7833e8031e0f5a00c780c18031e032a00c780628031e09b200c7804d8031e061a00c7814d8031e0d0e00c7849f8031e173200c780b88031e168e09848062c1894018b03110062c079c018b06b305ea4030e001600c382ef8030e109a00c385ed8030e002e00c382a88030e113600c382a98030e157200c3823b8030e000a00c380158030e170200c382ab8030e094200c382ad8030e0aaa00c383cf8030e091600c383928030e0f7a00c382588030e096600c383308030e047200c380ed8030e040200c383608030e032600c383168030e03ce06f88060c002c018300050060c0004018306450060c1534018305490060c1514018305410060c14f4018304d50060c133c01830acf0060c260412ad) (ReplayFast.packedGroup 3 0x203000ec2a0c003b05fb000ec0cc4003b0a9b000ec202c003b0551000ec1aac003b0565000ec0074008b055f0022c158c008b08610022c03dc008b0045004ac201c012b0081004ac2f84012b0a07004ac2f64012b02fd004ac0334012b0809004ac1ec4153900458262801160992004584bc80116043a004583cb80116048e0aea800ec0004003b0015000ec1fb4003b06a5000ec1464003b04d7000ec0d7c003b0321000ec121c003b047f000ec002c003b0005000ec12b4003b0011000ec080c003b06c9000ec0c14003b05df000ec2134003b05fb000ec1594003b079f000ec12f4003b0551000ec1914003b0a53000ec12c4003b080b000ec1834003b0331000ec0bc4003b0543000ec14fc003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa530008c150c0023053f0008c14ec00230a970008c14dc00230b7f0008c0014002300010008c0d7c0023079f0008c12b4002303210008c11fc002304870008c28ac002302f10008c2134002302d70008c11dc002304750008c2f6c002304d50008c133c002304cd0008c1c9400230011000ec1834003b004f000ec12c4003b0611000ec12f4003b) (ReplayFast.packedGroup 1 0x2300150008c1fb4002306a50008c1464002304d70008c0d340023000b0008c177c002309450008c19140023))))
def a17 : List (Nat × Nat) := [(8,0x798384148085), (10,0xe203cc148085), (11,0x35783f81e60c004001f40c80540278104076038), (21,0x35785041e608003f81f40f206e03201780a804901e00e003a012), (27,0x18d02800c0054829c10007f02080f0070020), (69,0x1abc2fc0f304001fc0f206402a013c08203b), (98,0xbf20ff07e03e01e60e1067830017c08002080f8076037)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15856d800560aae0015817680056092a001585ed8005609aa00158268800560fd20015833e8005614f2001580698005601b20015806f8005601c20015800a8011615420045847d80116011e0045801e8011605de0045820f80116014e0045811e80116152e0045829b8011616fe00458209801161566004581a18011603b60045854f8011600060736801ec0004007b0489001ec0c84007b0555001ec123c007b0815001ec10d4007b0491001ec29e4007b0559001ec205c007b0449001ec2f6c007b07e9001ec19f4007b00d3001ec037c007b02ed001ec0384007b08fb001ec023c007b00db001ec132c007b04c5001ec11d4007b04d9001ec14ec007b0adb001ec156c007b0557001ec11f4007b09d5001ec1d84007b0a9f001ec0c34007b020f001ec1bd4007b027f001ec09ec007b0565001ec25cc007b0147001ec04f4007b001d001ec1954007b026f001ec2584007b0a9b001ec1774007b078b001ec1ab4007b005f001ec02d4007b0551001ec29b40ba5001d81ce8007606a6001d854b800760a6e0b7e800ac0004002b0491000ac123c002b0a79000ac1224002b0321000ac1564002b0817000ac1124002b0bdb000ac1554002b0815000ac10d4002b07e9000ac19f4002b00d3000ac0384002b00df000ac132c002b04c5000ac11d4002b0795000ac1364002b047d000ac0bb4002b04c7000ac130c002b081d000ac1334002b04c9000ac231c002b0565000ac0054003b0761000ec25cc003b030d000ec051c003b013d000ec15c4003b06f5000ec15cc003b0277000ec09c4003b056b000ec2e64003b0819000ec017c0d19001580008005609120015819080056118e0015824880056091e0015853c800560ab20015840b800560892001585ed800560aaa0015840a80056086a001583f4800560cfa001580698005601ce00158071800560996001582628005608ea001583ca8005609b20015829d80056084e001582ad800560aae0015823e8005605da0015824a8005605ae0015823b8005609aa0015826880056099a001582618005609920015817780056083e001580248005600960015805380056047a0015854b800560a6e00158008800560ace001585bf8005608260015822980056082e0015822a8005608ae00158559800560686001582d1800561022001582bd80056108a001580ed800560fde0015823880056153e0015804d800561536001585048005602520015835e80056138200f88008c0004002304910008c123c00230a790008c1224002303210008c1564002308170008c112400230bdb0008c1554002308150008c10d4002307e90008c19f4002300d30008c0384002300dd0008c14ec0023055b0008c0bb4002307e50008c017400230a9b0008c1d74002307ef0008c24040be5000b80008002e0912000b81908002e0ab2000b82488002e0a86000b829f8002e102e000b82248002e0aaa000b82478002e102a000b821a8002e0a76000b82ab8002e05da000b824a8002e17b6000b826a8002e09a2000b8005800460fd20011833e8004614f2001180698004601ae0011806e8004601be001183e88004605de0011820f8004600920011805380046047a0011854b800460a6e0011800880056154200158463800560aca001580a58005614160015854f8005603b6001582f9800561566001582778005616fe0015801c818820023053b0008c00040023048f0008c2054002304890008c0c84002305550008c10d4002302ed0008c1f440023041f0008c2a5c002305370008c1244002308170008c155c00230bdb0008c001c002300f70008c2744002309bf0008c1d6c002309050008c2dfc0023030d0008c15940023024f01a94002e0002000b82448002e0642000b83ca8002e0922000b82a18002e0a7e000b840b8002e091e000b840a8002e0a76000b82ad8002e0aae000b85ed8002e099e000b84068002e0c62000b83068002e05d6000b85508002e000e000b80488002e01ee000b80028002e00a6000b83978002e0026000b854d8002e17160bb68002c0bfc000b00010002c1224000b03210002c1554000b04350002c155c000b02ed0002c1254000b04d50002c1344000b07d10002c1d6c000b09050002c0bbc000b030d0002c1594000b023d0002c182c000b087d0002c076c0a090001823a8000617b60001832280006098a0001826180006000200058005800160bbe0005800280046109a0011800a80046064200118529800460fda0011835280046090e0011823f800460a860011828c800460a7e0011826b800460a76001181af80046095a001183cf8004605f60011800880076175e001d800e800f611d6003d82b2800f60dd2003d80dd800f6022a003d821f800f60f66003d8367800f6049a003d80ee800f60aba003d82f9800f60f2e003d833b800f60d16003d809a800f609e2003d8068800f6100e003d817e825f2003b000b000ec0044003b0baf000ec0054003b07ed000ec1a94003b0519000ec135c003b034d000ec177c003b0945000ec1914003b0a53000ec150c003b053f000ec14ec003b0a97000ec14dc003b0b7f000ec0014003b0001000ec0d7c003b079f000ec0bec003b04ad000ec0c84003b047f000ec121c003b02f1000ec2134003b02d7000ec11dc003b0bdb000ec1354003b04cf000ec1334003b04c7000ec1314003b04c3000ec18cc003b055f000ec158c003b060d000ec013c003b04b1000ec1844003b04bd000ec2a0c003b00f3000ec0cc4003b0a9b000ec202c003b0551000ec1aac003b0013000ec2184003b0121000ec0074007b0979001ec0874007b0809001ec1c0c007b030d001ec00f4008b087b0022c1d4c008b00990022c218c008b0b990022c00d4008b07a10022c1e74008b0a4b0022c1594008b05530022c05e4008b046f0022c06c411e1003d8090800f617b6003d801e80116024e004584d8801160f920045854e801160a1a0552800ec004c003b0543000ec201c003b0a3f000ec0204003b085f000ec27dc003b003d000ec10b40ee5) (ReplayFast.packedGroup 3 0xa9a8005c150c0017053f0005c0004001704890005c0c8400170adb0005c155c0017047d0005c123c0017049b0005c11d4001704c50005c132c001704c30005c1324001707950005c13640017000b000ac1464002b00150040c2034010306310040c011c010303170040c013c0103009b0040c1af4010302590040c253c010306ed037b4013e03b607a88022c0004008b04910022c205c008b048f0022c2054008b00910022c1224008b03210022c1554008b04350022c14ec008b047d0022c0bb4008b04750022c2a7c008b009b0022c000c008b030d03ad40056000200158244800560642001583ca800560ab20015824880056102e00158224800560aaa0015824780056102a0015821a800560a76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15854f8005600020015824880056102e0015824780056102a00158244800560642001582ac800560aaa0015823e8005605da0015823a8005617b60015826280056099600158261800560992001582b280056013600158186800560d7a0015812c800560dee00158376800561296001584068005614f200158028800560322001582a8800561762) (ReplayFast.packedGroup 0 0x560a860015829f800560a76))))
def a18 : List (Nat × Nat) := [(0,0x3cc148085), (2,0x1dac2500f306082f813e08502480c0052008), (5,0xed665c07982bc10a04f), (8,0x17e01e6091042810402c00b), (10,0x3b59c0ccb855407c03cc1920c604f826010a022), (14,0x5d02aa83cc1e0070), (30,0xed65f807983381920af042810404c011), (34,0x5f809403e01e60c9063026010a011), (39,0x1820b704f8264128088)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8550800f60122003d8576800f60ab2003d8241800f605da003d816b800f617b6003d84cd800f60dc6003d8238800f6028e003d809e800f6003a003d8327800f607e2003d85f1800f60d46003d802f800f6031e003d853b800f613ba003d81f2800f61536003d814282a9a006705650019c0004006704890019c0c84006705430019c14fc0067053b0019c0054006705f30019c2bb40067000b0019c1564006704910019c205c006704490019c123c006708150019c2b6c00670bdb0019c29e400670b410019c060c0067003d0019c154c006700950019c0c140067027b0019c279c006705b90019c00cc012f065501f6400ce099600338000800ce092200338247800ce14f200338244800ce0642003382aa800ce17b6003382ac800ce102e00338224800ce16820033806f800ce03060033840a800ce063a0033803a800ce099200338263800ce098600338262800ce103a003383f4800ce1472003382b8800ce0ae600338576800ce060a003384f3800ce032a0033809a800ce01ce00338072800ce01c20033806e800ce086a0033829d800ce15b6003382ab800ce09060033823e800ce05da0033824d800ce092a0033824c800ce08ee0033823a800ce09aa00338268800ce099a00338155800ce0cca00338184800ce012e0033811e800ce0dce00338177800ce0eb2003380198026609ce009982e280266080e00998055802661662009983b7802660aa2009982398026605820099800e80266160a009982b5802660ace009983ff82112006700010019c123c006708150019c0bb4006704890019c0c84006705550019c10d4006707610019c0c34006705590019c1244006708170019c11240067053b0019c156c006704830019c126c006704990019c2f6c006702e70019c02d4006700b90019c00cc0133068d004cc2a6c013301fd004cc1c7c01330aa1004cc0c1c01330bf3004cc1fe401330765004cc007401330551004cc2ddc07c5009781718025e03be0097841a8025e09ce0097854d8025e05ce0712804ac0004012b0489004ac0c84012b0adb004ac155c012b0555004ac11f4012b048f004ac126c012b0495004ac11d4012b04cb004ac1324012b06cf004ac083c012b0239004ac1af4012b0259004ac1954012b05bb004ac0a94012b06f7004ac1ac4012b0263004ac0af409ed003d85ed800f60002003d8244800f60642003d82ac800f60922003d840b800f60892003d8247800f614f2003d85a0800f6033e003d80c1800f6026a003d8073800f601ca003d8070800f601be003d806e800f60fd2003d82b2800f60a76003d82f9800f615da003d82aa800f6102a003d821a800f615b6003d8213800f60aae003d823e800f605da003d824d800f6092a003d816b800f608ea003d8266800f6062a003d8265800f60992003d818d800f61136003d80d4800f602de003d843a800f60c3a003d82a8800f61472003d803a800f60ff6003d801e802560d9e009581078025605c60095811c80256061a0095835e80256015a009583aa802560d320095820f80256009200958239802561542009584228025611f600958504802560b560095820b82702007b031b001ec156c007b0555001ec2f6c007b0305001ec09ec007b0abf001ec186c007b0659001ec0c1c007b012503b240056000200158244800560642001582ac800560922001582a1800560a7e0015840b800560892001582aa80056091e0015840a80056086a0015829d8005615b6001582ad800560aae0015823e8005605da0015824d80056092a001585ed8005609aa0015826880056002a003d80ed800f612c2003d8516800f6009e003d811e800f610e6003d854d800f603ea003d8406800f605de003d8182800f604fe003d8550800f60cfa003d853c800f60aca003d801e802561682009582868025601c2009580c1802560aa6009583c58025603520095805a8025613360095821882492002b0543000ac14fc002b053b000ac0004002b0489000ac0c84002b0adb000ac1564002b0555000ac11f4002b048f000ac1254002b0475000ac2f6c002b04c5000ac132c002b04c3000ac1324002b0a9f000ac0054012b050d004ac154c012b089b004ac032c012b0551004ac0204012b0565004ac0254012f080d004bc1a5c012f06bd004bc083c012f06ed004bc07ec15dd009580ea802560a1a0095829d80256000200958244802560642009582ad802560ab2009582aa8025609060095823e80256091e00958248802560fd20095853c8025603520095857e8025601b20095806f80256012a009785508025e04d2009783f78025e0dba009783668025e0446009780fc8025e0e2207ae804ac0004012b0491004ac123c012b0a79004ac1224012b0321004ac1fa4012b053b004ac2a7c012b0817004ac2054012b047d004ac2f6c012b0003004ac0114012b07fd004ac2bec012b0255004ac0c14012b030d036940206000200818244802060642008182ac802060922008182a1802060a7e0081840b8020608920081824780206102a0081829d802060ab6008182ab802060aaa0081823e8020605da0081824a8020608ea008185ed802060c8a008182a6802060a92008182a2802060a820081826880206099e0081818b80206118e0081839380206008e0081855080206063a008184068020615a2008180018020613aa008183d68020615f6008180538020601b200818186802060e32008181828083a002b000b000ac0004002b0491000ac150c002b053f000ac205c002b048f000ac2054002b053b000ac1224002b0321000ac156c002b0559000ac1554002b02ed000ac1254002b0477000ac11d4002b0bdb000ac1914002b054d000ac1524002b0545000ac1504002b04d1000ac133c002b04c5000ac132c002b04d9000ac204c002b039b000ac0d3c002b05df000ac2a5c002b0537000ac2dfc002b00150040c0c5c010308c70040c1c9c010300470040c2a840103031d0040c203401030ad10040c00f4010307ad0040c0124010300e10040c23ec0acd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb000dc156400370491000dc205c00370449000dc15540037048f000dc205400370435000dc2b6c0037055b000dc155c0037047d000dc0bb40037049b000dc125400370bdb000dc1344003704cf000dc00cc00370317000dc231c00370727000dc21940037027f000dc011c00370aa1000dc0c740037008d000dc1bec003706cf000dc14240037080d000dc1eb400370239000dc0c34003700dd000dc037c003700e1000dc1d6c00370761000dc280c0037041f000dc2a5c00370537000dc2dfc0037034f000dc299c00370637000dc006c007b02f303ae400ce05ca003382a1800ce0a7e0033829d800ce002a003382f9800ce001600338000800ce091200338190800ce0ab60033823e800ce091e0033823a800ce17b600338265800ce0992003382b2800ce0066003d8406800f60c1a003d85a4800f61542003d82a9800f61136003d82a8800f6129a003d834b800f60d7a003d8107800f6060a003d802f800f6007a0097818e8025e106207ae802fc000400bf0491002fc205c00bf048f002fc205400bf0091002fc122400bf0321002fc2bb400bf0555002fc10d400bf053b002fc156400bf02ed002fc2f6c00bf017b002fc068400bf017d002fc05fc00bf08fb002fc023c00bf001d002fc051c00bf0761002fc107c00bf08b9002fc2a5c00bf0125002fc14dc00bf035105bf400f60002003d8244800f60642003d82aa800f602de003d8248800f6102e003d8247800f6102a003d829d800f60c1a) (ReplayFast.packedGroup 1 0xdc000400370489000dc0c8400370543000dc14fc0037053b000dc0054003705f3000dc2bb40037))))
def a19 : List (Nat × Nat) := [(10,0x1daccb80f306482bc13e085), (13,0x1daccb80f306482bc132085), (64,0x3b599701f20f3064821407c019), (74,0xff07c03cc1b00c90578278132085)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8000800ee0912003b8190800ee0ab2003b82aa800ee084e003b82ab800ee0906003b8176800ee0936003b824c800ee05ae003b85ed800ee098e003b8262800ee0986003b8224800ee11f6003b8310800ee0092003b802f800ee101e003b801d8014e0be6005385768014e0d46005385908014e0d26005380138014e0ea20053854d8014e05ce005380568014e08b6005383f88014e0e26005382be8014e175e005385f68014e171a005385cf8014e08b208c4801dc000400770489001dc0c8400770559001dc0bb400770071001dc23ec0077087f001dc112400770053001dc015400770057001dc25140077055b001dc155c0077047d001dc126c00770495001dc2f6c007702eb001dc00540077003b0040c076c010307250040c146c010303d90040c2a6c010300130040c2aa40103075d0040c2c14010300b50040c2fac1495005f80008017e0912005f81908017e0ab2005f81768017e00e2005f847d8017e0c42005f802c8017e00aa005f802b8017e0aae005f823e8017e0936005f824a8017e17b6005f80058017e153a005f800a8017e0076005f80ed8017e0e4a005f828d8017e07b2005f854d8017e00260b1e801dc015400770015001dc2a7400770001001dc122400770321001dc155400770621001dc01240077087f001dc04bc0077055b001dc155c00770483001dc126c00770495001dc1264007702d7001dc2f6c007704d3001dc2a7c00770b97001dc22a400770419001dc2a6c007701e1001dc19fc007707f1001dc1c7c007703d9001dc2fdc00770bf1001dc0c1c00770a7f001dc2fa400770565001dc2fec00770bf505fc40056153a0015800080056091200158190800560aaa00158310800560092001582ad800560aae0015823e8005609360015816b8005617b60015826780056009e0015854f80056172e001584548005608320015854d8005617160bb68005c1564001705550005c2bb40017003b034940026098e00098262800260986000982298002608aa0009822b80026101e057c8003c0004000f04890003c0c84000f0adb0003c1564000f05550003c109c000f047d0003c123c000f04910003c0bb4000f049b0003c0b5c000f04770003c11d4000f0bdb0003c131c000f04c30003c1314000f081d0003c1344000f05430003c14fc000f053b0003c2054000f08170003c10d4000f04490003c002c000f00150003c1464000f005f0003c1444000f00090003c2a84000f00070040c02440103004b0040c2d040103080d0040c2d24010305530040c226c010300cb0040c154401030b0d0040c15940103014b0040c24140103016f0040c0594010300710040c02c40103017d0040c23ec01030081004bc159c012f001d004bc0414012f01a5004bc2734012f0a7b004bc1b8c012f0787004bc2a7c012f0613004bc0454012f094d02bf40206086a00818201802060092008180568020605c6008185cb80206004e008183d482a72009700910025c0004009704890025c0c84009705550025c10d4009705590025c0bb4009700df0025c0384009709bf0025c23ec0097001d004740026000200098244800260642000982ac800260922000982a1800260a7e0009840b800260892000982aa80026091e0009840a80026086a0009829d800260aae0009817680026092a0009823b8002608ea000985ed8002609aa0009826880026099a000982658002609920009830680026118e0009840680026011a000982b2800260cfa000985a08002602960009806e8002601be000980708002601ce000980c1800260eb6000983e88002614c6000980048012e05de004b820f8012e00960081805480206014e0081854f80206047a0081854b802060022008180ed802060a6e008182b3802060be6008180e680206003a008185bf8020603720081847b802060f0e008182298020608aa008185048211200bf0015002fc146400bf000b002fc000400bf0489002fc0c8400bf0559002fc124400bf0543002fc14fc00bf0817002fc112400bf0555002fc123c00bf0815002fc10d400bf053b002fc2b6c00bf0557002fc120c00bf047d002fc0bb400bf0495002fc2f6c00bf04d5002fc134400bf001b002fc203400bf0033002fc29e400bf0b41002fc2a8400bf00df002fc231c00bf003d002fc1f4400bf0565002fc195400bf02ef002fc029c00bf014b002fc08f400bf0a0b002fc076c153d003d8136800f2006700010019c1224006703210019c1564006704490019c1554006704350019c155c006702ed0019c2f6c006700070019c024400670b410019c037c006709050019c1d6c006705650019c0c34049d001b85ed8006e1692001b834b8006e0aa6001b844d81542002b000b000ac0004002b0489000ac0c84002b0559000ac1244002b0543000ac14fc002b0817000ac1124002b0555000ac123c002b0815000ac10d4002b053b000ac2b6c002b0427000ac155c002b0483000ac11f4002b02ed000ac1254002b0475000ac2f6c002b04d5000ac1344002b04c5000ac0054003705f3000dc2bb40037001b0019c2a7c0067066d0019c0084006700810019c08f4006705650019c0bbc00670033002fc195400bf0267002fc00f400bf0aa1002fc024400bf0003002fc2b7400bf0759002fc02b400bf00df002fc05bc00bf0b41002fc154c00bf0b490406400f603a6003d811181b72006700010019c1254006704d50019c1224006703210019c2b6c006705570019c1344006704750019c1314006700150019c006c0067066d0019c08f4006702ef0019c150c0067053f0019c14ec006705f30019c2bb400670a9f0019c0204006705650019c1554006700210019c1564006704910019c205c006704490019c123c006708150019c10d4006704270019c11f4006704990019c2f6c006704cb0019c130c006704c90019c1af40067020f0019c026c006706ed0019c1364006701e70019c154c0067089b0019c05bc006705510019c02b4006706430019c0394006705f10019c17e40067080d0019c0234160d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b90024c012400bf0053002fc0bac00bf004f002fc2a7c00bf09ad002fc2a6c00bf0b8b04ba4014e0002005382448014e0642005382ad8014e0ab20053823e8014e09220053824d8014e092a0053816b8014e17b6005383168014e0be6005383ca8014e15da005383518014e180e0053801c8014e16920053854f8014e0e86005383a78014e0aa6005381718014e024a0053839280ef2009300010024c1244009303b90024c1224009303210024c1554009304830024c2f6c009306210024c0054009302eb0024c2bb400930b210024c1a4c00930a9b0024c0b9c00930bfd0024c1704153d003b8058800ee00e2003b802c800ee00aa003b82ef800ee128a003b854b800ee0a6e003b8004800ee16fe) (ReplayFast.packedGroup 2 0x1dc001c00770547001dc152c007705df001dc251400770a97001dc14dc00770009001dc2dfc00770001001dc122400770321001dc2b6c0077055b001dc156400770557001dc120c0077047d001dc12440077049b001dc2f6c00770057001dc015400770059001dc00ec0093))))
def a20 : List (Nat × Nat) := [(3,0x76b32e03cc15e085), (4,0x1abc1e6013), (5,0x71023c05b010007c022007), (10,0x2e815502300f30608214070030014808803c00a), (13,0x1dac3880f3078830415e04e), (25,0xed60f3078830010a04902080b4052011), (29,0x1dacba012907982bc10a04001c00c0052011), (30,0x1e20cf0578244118088), (37,0x5d00a083cc1e008502480b4052011), (41,0x3b59740aa811e079830417c09e04280b002200b)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10010c1224004303210010c2b6c004305590010c1554004304270010c1244004302ed0010c2f6c004304c70010c1314004304c30010c226c004305530010c22cc004305bb0010c0a9c004304ff0010c1594004303090010c18940043031d0010c11bc004303bd0010c211c004309930010c26440043080f02be4006e17b6001b80008006e0922001b83228006e0a9a001b82a48006e0a8a001b82a08006e091e001b80028006e15a2001b82448006e0642001b82ac8006e088e001b85a08006e032a001b80c18006e01c2001b806f8006e0aaa001b82198006e000e001b82a38006e0a96001b82ef8006e128a001b854b8006e0a6e001b80048006e16fe001b856d8006e084e001b81768006e098e001b82628006e0986001b847d8006e011e001b800d80086076a00218459800860b76002181538008609fe002182b28008606120021831280086063a0021816080086075a00218423800860aa200218237800861322002184c980086101e057c800dc000400370491000dc19140037054d000dc152400370545000dc15040037048f000dc2b4400370489000dc0c8400370559000dc0bb400370bdb000dc111c00370b41000dc0384003708fb000dc188400370555000dc10cc003700df000dc023c003700dd000dc036c0037067d000dc156c0037031b000dc30e4003706ad000dc0c1c0037001b0010c0dfc004300210013c0d9c004f00130013c1e2c004f00b5052540086000200218244800860642002182ad8008605da002183228008609a6002180f080086050a0021833f800860ada0021817981a3200370001000dc122400370321000dc123c0037031b000dc30e400370555000dc0b5c00370bdb000dc1a8c00370027000dc2c8400370751000dc0d9c00370125000dc2ec40759000580008001609120005819080016091e0005824880016092a0005824c8001617b6000580028006e05f2001b86168006e001a001b81d48006e012203b88006c155c001b07c30006c2694001b05510006c226c0aa50005800080016091200058190800160aaa0005800680016086a00048006c001c001b05470006c152c001b05df0006c2514001b0a970006c14dc001b00090006c2dfc001b069d0006c0004001b04890006c0c84001b0adb0006c1554001b04830006c123c001b02d70006c2f6c001b06450006c1534001b05490006c1514001b05410006c28f4001b03a90006c003400370621000dc00840037037f000dc18c400370aed000dc1a8c00370027000dc1e5400370b49000dc006c005305530014c30e4005309510014c00a400770a9f001dc2534007703ad001dc049400770107001dc18ec00770751001dc01040077012d001dc245c007704e5001dc004c007703070553400a6000200298244800a60642002982aa800a60c4200298013800a605ae00298351800a615da002982ac800a60c8a002982a6800a60a92002982a2800a60a820029851e800a6089200298247800a60932002985ed800a610f200298605800a606ce002985d5800a6075a00298092800a6123e0029802081d42004306450010c1534004305490010c1514004305410010c000400430a3d0010c1224004303210010c155c004305550010c11f4004302ed0010c126c00430bdb0010c013c00430a9f0010c0084005304190014c004c0053088103bf4008605d60021800080086091200218190800860ab60021824180086091e002181b380086171609748006c0004001b048f0006c0ea4001b06450006c1534001b05490006c1514001b05410006c28f4001b04890006c0c84001b055b0006c1564001b05570006c120c001b047d0006c0bb4001b049b0006c2f6c001b08fb0006c00340043006d002440016000e000582a3800160a96000582ef80016128a0005854b800160a6e000580048001616fe00058000800160912000581908001615b6000582ac800160aae000582aa8001609220005817680016099a000582658001609920005801d80016011e00058002800860be6002183188008615da002183ca80086001a002181dc8008600a6002185a4800860036002180b18008602f6002180ce800860aa6002181df80086137e002183f3800860a32002180238008602de002180d2800861752002184948008612420a088006c0004001b04890006c0c84001b05590006c17cc001b00390006c177c001b09450006c2a5c001b05370006c0024001b0b7f0006c0b5c001b06a30006c2bb4001b05570006c1554001b047d0006c0bb4001b049b0006c1254001b0bdb0006c131c001b04c50006c130c001b08fb0006c0174001b000d0010c2f940043006d0010c01bc004307cd0010c0b8c004300290010c008400ab074f002ac118400ab0a9f002ac203c00ab0725002ac1b9c00ab057d002ac2ebc00ab0bed002ac262c17190005800080016091200058190800160aaa00058176800160bbe000584a280016152e0005829b800160012000585bf80016011e000582ad800160ab2000582ab8001609060005823e8001609360005824a8001617b60005826a8001609a20005826380016098a0005826180016000a0055847d8015617c6005580068015600da00558035801560262005580248015600060055854f8015603b60055839280156047a00558367801560a36005585d78015617ee0055817780156060a0055854d801560fa20055801a8015614960055828c8015617d60055813f801561732005582b280156020e04dc8001c0004000704890001c0c840007047d0001c0bb4000704750001c2f6c00070003002ac200400ab075b002ac1cbc00ab0305002ac0c3400ab00eb002ac083c0a310049817580126009e0049854f8012611820049854d80126171609748002c0004000b04890002c0c84000b05570002c11f4000b04910002c0bb4000b049b0002c11d4000b04c50002c130c000b03b90002c013c000b0a9f0002c000c000b075b0002c00140093030d0024c1464009300470024c083c009303170024c051c009306ed0024c252c077d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5410007c123c001f00050007c2b44001f04890007c0c84001f05590007c111c001f0b410007c037c001f00d90007c035c001f00db0007c1554001f04330007c001c001f05470007c152c001f05df0007c2514001f0a970007c14dc001f00090007c2dfc001f0adb0007c156c001f05570007c11f4001f02ed0007c126c001f04950007c006c001f03a50007c023c001f00210007c1544001f06ad0007c0c1c001f00270007c154c001f00290007c1934001f056d0007c003c00770003001dc2a7c0077003b0020c0ef4008307250020c2ec4008301db0020c2a6c008309b102f9400ee17b6003b8000800ee0922003b8322800ee0a9a003b82a4800ee0a8a003b82a0800ee091e003b8568800ee0912003b8190800ee0ab2003b8223800ee1682003b82aa800ee0866003b833e800ee0fd2003b8213800ee05da003b8263800ee098a003b8261800ee035a003b807f800ee0f26003b85618215a005300010014c1224005303210014c156c005306ad0014c0c1c00530bdb0014c1244005306450014c1534005305490014c1514005305410014c123c00530ad10014c1564005304470014c2d040053019f0014c060c005301350014c1554005304330014c19f4005307e90014c131c005304c50014c130c0053031d0014c2b1c005302d10014c1594005303bd0014c05bc00530ac50014c1a84005308570014c016c0ec9002781538009e058204fe8010c0654004301830010c001c004305470010c152c0043) (ReplayFast.packedGroup 0 0x7c2f6c001f00010007c1244001f06450007c1534001f05490007c1514001f))))
def a21 : List (Nat × Nat) := [(1,0x4a02301100798214070030014806402200c), (2,0x1dacba00f30578214080011), (6,0x76b0e203c41820bc05c02c0080020), (7,0x1dacba00f307882bc10a011), (19,0x1fe0fd07983c417c0af)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2182a4800860a8a002182a080086091e00218568800860ab200218223800861682002180b48008601c20021806f8008601ae002182aa800860866002182ef80086128a0021854b800860a6e002180048008616fe0021817b800860aae002181768008609320021847d8008611ee00218047800860c4200218010800a6075a00298083800a60052003b82a8800ee010a003b82b2800ee0076004185da8010606ce0041800982c8a00770107001dc251400770315001dc305400770745001dc04fc00770137001dc019c0b95002985ed800a60ab200298223800a61682002980b4800a6099a00298265800a60992002984c3800a602a6002984c6800a60e8a0029823282822004304c30010c131c0043054b0010c131400430b990010c1554004304330010c1564004304470010c19f4004307e90010c2b6c004306450010c079c004306250010c0194004305790010c0c44004305510010c03ec00430153049e4006e0986001b82638006e098a001b85cc8006e17b6001b80008006e0922001b83228006e0a9a001b82a48006e0a8a001b82a08006e091e001b85688006e0912001b81908006e0ab2001b82238006e1682001b80708006e01be001b82aa8006e0866001b82ef8006e128a001b854b8006e0a6e001b80048006e16fe001b82ad8006e05da001b824c8006e05ae001b82a98006e1136001b82a88006e00360021847d80086011e00218010800a60c8600298187800a60be2002984dd800a6050200298326800a606ce00298166800a60c32002980ff82a7a00430bdb0010c0004004304910010c19140043054d0010c1524004305450010c15040043048f0010c2b44004304890010c0c84004305590010c111c00430b410010c0384004302ed0010c23dc004301ab0010c05a4004301350010c1554004304330010c19f4004307e90010c177c004304270010c155c004304990010c134c004304cf0010c131c004304c50010c0c54004304c30010c1324004303ad0010c041c00430ac30010c215c004309ff0010c1394004307670010c2124004303070010c0c14004301510010c1fdc00430c150010c0c340a11001b85ed8006e0002001b82448006e0642001b82a98006e1136001b82a88006e0986001b82638006e098a001b85cc8006e0356001b82488006e0c8a001b82a68006e0a92001b82a28006e0a82001b82478006e15a2001b82ac8006e088e001b85a08006e033e001b80c18006e02d2001b809a8006e01be001b82aa8006e0866001b833e8006e0fd2001b82ef8006e084e001b81768006e0932001b818a8006e0992001b81d28006e0fce001b800d80086077a002180838008615860021842b8008609ca002184a080086060e00218424800860a0e002180a080086061e0c14800dc2f6c00370001000dc122400370321000dc226c00370551000dc156c00370559000dc155400370491000dc12640037030b000dc190c0037030f000dc17c40037064d000dc22f400370565000dc05bc1751) (ReplayFast.packedGroup 4 0x54d001dc152400770545001dc15040077048f001dc2b44007702ed001dc122400770321001dc155400770bdb001dc156400770447001dc2d04007700df001dc1f9c00770169001dc039c00770433001dc19f400770557001dc1334007704cb001dc132400770411001dc27f4007704f9001dc0224141100398000800e605da00398247800e60922003981d2800e6137e0039828c800e6091200398190800e615b6003982ad800e60aae0039816b800e600060039854f800e612c2003982f9800e60c5a00398351800e6122e003980f380ef2006b0001001ac1224006b0321001ac1564006b0557001ac00d400730039001dc103c00770a9b001dc2a7400770003001dc2584153d00298261800a6098e00298262800a6173200298000800a605da00298244800a60642002982aa800a617b6002982ac800a6088e002985a0800a601be002983f3800a60ab600298248800a617a6002980c1800a601ce0029833e800a60bbe002982ab800a6091e00298266800a6099600298264800a60052003b8504800ee11b6003b83ff800ee010a003b82b2800ee00ca003b802d8279a005300010014c1224005303210014c1fa4005305570014c123c0053014f0014c28e4005305510014c02140ac900218003800860a8e002182a580086000200218244800860642002182ad8008609220021800780086000a0021800d8008617a60021818d8008609860021826380086098a002185cc8008617b600218322800860a9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58003800160a8e000582a5800160012000582ef80016128a0005800080016091200058190800160ab6000582ac800160aae000582aa80016091e000582488001605da0005824a8001605ae000585ed800160c8a000582a6800160a92000582a2800160a820005826380016098a0005826180016152e0005829b8001616fe000580028003e0fd2000f82238003e0866000f85688003e1682000f806b8003e01b2000f806f8003e02d2000f80078006e1732001b800d8008617a600218010800a6074a00298047800a6137e0029828c800a600520031801a800c600760031801c800c6153600318018801060aa2004180428010600ca004182b280106139e03bc801dc000400770491001dc19140077) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5410007c14f4001f05df0007c2514001f0a950007c156c001f05570007c11f4001f048f0007c1244001f04990007c11dc001f04d50007c134c001f05770007c004c001f078b0007c26ec001f00030007c0bcc001f00b50007c0c3c001f007b0007c0914001f0a4b0007c1454001f03070007c28b4001f05070007c07dc001f05510007c29b4175d) (ReplayFast.packedGroup 1 0x1f008f0007c2dfc001f00d90007c035c001f00db0007c1fa4001f06450007c1534001f05490007c1514001f))))))
def a22 : List (Nat × Nat) := [(2,0xed65d007982bc10a011), (7,0x1dacd5e1c40a084b02500f305f029413808502080ec07003701800b4052024010004802200a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1570 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1570 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1570 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1570 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1570 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1570 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1570 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1570 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1570 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1570 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1570 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1570 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1570 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1570 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1570 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1570 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1570 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1570 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1570 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1570 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1570 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1570 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1570 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1570 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1570 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1570 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1570 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1570 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1570 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1570 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1570 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1570 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1570 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1570 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1570 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1570 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1570 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1570 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1570 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1570 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1570 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1570 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1570 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1570 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1570 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1570 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1570 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1570 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1570 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1570 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1570 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1570 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1570 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1570 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1570 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1570 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1570 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1570 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1570 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1570 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1570 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1570 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1570 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1570 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1570 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1570 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1570 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1570 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1570 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1570 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1570 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1570 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1570 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1570 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1570 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1570 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1570 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1570 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1570 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1570 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1570 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1570 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1570 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1570 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1570 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1570 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1570 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1570 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1570 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1570 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1570 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1570 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1570 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1570 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1570 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1570 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1570 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1570 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1570 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1570 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1570 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1570 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1570 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1570 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1570 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1570 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1570 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1570 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1570 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1570 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1570 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1570 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1570 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1570 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1570 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1570 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1570 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1570 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1570 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1570 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1570 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1570 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1570 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1570 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1570 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1570 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1570 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1570 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1570 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1570 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1570 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1570 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1570 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1570 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1570 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1570 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1570 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1570 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1570 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1570 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1570 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1570 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1570 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 36, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1570 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9188) : outRef i%2≠0 → outRef i/2<1570 ∧ newAt (outRef i/2)=i := by
  by_cases he0_72 : i<4608
  · by_cases he0_36 : i<2304
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · by_cases he16_17 : i<1088
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
        · by_cases he27_31 : i<1984
          · by_cases he27_29 : i<1856
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · by_cases he34_35 : i<2240
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · by_cases he43_44 : i<2816
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
        · by_cases he45_49 : i<3136
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
          · by_cases he49_51 : i<3264
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
          · by_cases he54_56 : i<3584
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_67 : i<4288
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · by_cases he70_71 : i<4544
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
  · by_cases he72_108 : i<6912
    · by_cases he72_90 : i<5760
      · by_cases he72_81 : i<5184
        · by_cases he72_76 : i<4864
          · by_cases he72_74 : i<4736
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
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
              · by_cases he79_80 : i<5120
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
        · by_cases he81_85 : i<5440
          · by_cases he81_83 : i<5312
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
      · by_cases he90_99 : i<6336
        · by_cases he90_94 : i<6016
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
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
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
        · by_cases he99_103 : i<6592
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
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
          · by_cases he103_105 : i<6720
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
    · by_cases he108_126 : i<8064
      · by_cases he108_117 : i<7488
        · by_cases he108_112 : i<7168
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
            · by_cases he114_115 : i<7360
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
        · by_cases he117_121 : i<7744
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
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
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
      · by_cases he126_135 : i<8640
        · by_cases he126_130 : i<8320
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
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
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
        · by_cases he135_139 : i<8896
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
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9188 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9188 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9188 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9188 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9188 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9188 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9188 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9188 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9188 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9188 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9188 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9188 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9188 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9188 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9188 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9188 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9188 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9188 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9188 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9188 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9188 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9188 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9188 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9188 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 34, newAt (1536+i.val)<9188 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1570) : newAt i<9188 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
