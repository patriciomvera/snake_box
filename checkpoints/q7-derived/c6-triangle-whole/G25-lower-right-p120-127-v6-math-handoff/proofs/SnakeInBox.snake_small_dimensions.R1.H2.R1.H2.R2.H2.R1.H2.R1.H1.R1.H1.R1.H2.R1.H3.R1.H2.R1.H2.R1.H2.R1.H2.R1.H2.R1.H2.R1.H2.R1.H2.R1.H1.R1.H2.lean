import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x19690651964f5818d8f57197d1101978f641900f6341446544142302445910f8c663018bd22df419cfbf0b58fc40b50fc08c022de3a1818c3a1c18a3a122f229082c60b142c328f0a3b0b0883c20f417e20b882d05ee297112445a0aa04440dbc0e30d9435f0a582920a44245091823f else (if page < 2 then 0x5cf560827a09f5279d5ac5bec9f127c068b569160459c15a157fc2de098411354e95388d223418cde32c8c763058be22e3330cc48313cc45314cc4649e4c4c4468c584a6d38649e23042850a203f40a483f3e32a8c6e3038b207f920487fb2124e95210929e3a511c319b864a3ddc649 else 0x8b4a3948d5e3234e853ad5d0d7424ec639d8e4e3568d323328c8a30b5cbd2ab4aa92b25c6d2b55c797da8e4a3558cc630a5f7a2b28a8d07b422107f3e38f9756d8f925eecf948d523438c823098bee2e68b3972a3194c72318968531d0c635a1cc7531cd7402da0b742d9d60d5bf8b72)) else (if page < 4 then 0x7561c017765c1d74bde28740dd0273fdb486d09b416d11db56b0dac176b9a5d695dcfc73e19cb73e5ba76e85b366cf9b376a81a9d69a9a4d6951a4e66ad9a8669d4e753b979953a179a53c579d60ad4e95e6d4f25e7982c5e8182e61663a28e8639f8e5637f8d6234e8d1e30d8bfe2ea else (if page < 5 then 0x6e7d6b95aca1656d5db56853dadb8631a6e69b614c69ae14467a14cb7a3de3d7f41e347901fd378d5e3b7f35da34d7134d4ed93b84eedcec49352474af12bf7211fca7bbdeee6d4db517dc1ec36d31f736b55ad36b49f6b6999eec7bc99e467899e17b99d687041c2674f9d3d6fe9c34 else 0x2dd4a5327e084f1f6069411e83810b8c267065811b84ca24a892e139893e286893213a894228784ee2518a22295841e10a87bdfeb7fa9ff2878e27b7eb5fb98721f547d721937a75e9f7a81e9c7a79e557975e54875de01782dd907669ca77281c9f8611ca37295ca48739c9e860a1ab))) else (if page < 9 then (if page < 7 then 0x3704d9a3080c1c3054be52f60b9d2c1cb022b40ac32aa0a9a2a28a6924ec90323148b522347581d547341c70581160057d15d856d1570530147450e13fc4d9131214054b187561cd86e617583960bd8105ff57e75da17535cd56d458615b851293fc47a115a422cfd73e64e9f3930c79 else (if page < 8 then 0xa3c15105300dc1bec2cf0ad815703763e38f85853613d82360757895e0977c57e148d522948651d945b4d093414cf93394c8123f48f1238484920643e50f743950cb42d90ab425d09c4255045410503c40b50124014ffb3facf2e3cb0f2a3c30ef63bacedf3b44eb837e4df637c8dd2 else 0x66a996364e992e66c193164917035f058405fb97ec5f557ba37b97d637b17bd5ee4a52294084e5c595461f507461d14b6041c4b564fbcb5e41c136f2d7106b4db49de271d2f83df12722754f7a49c07d61f307d14bcd1fb1f3d1f847dd1f6366cd8d1f240f803dc7c11b706cb1b28294)) else (if page < 11 then (if page < 10 then 0x4d5207a4d4de3985e6054835d37e49313506e3999e71c43e82861c59872dfec324c7e5860119c1f9cd0a3984d05667e02d8a2e28a8a2627889a625d88c2216880591a77e9fa377b20a077c5f9e7609f4975cdf427305cd47b29cd77b2608965899617afdad86b15aa46a89a9f67359ad else 0x1e9c7a04f191ed46b575749850fc4128f3228dd4cc4d887be61157975b7d6672c4493f5f297d25ed95fc60a97eb5fa804e04b5858843d65b827536680f126761c986b8f8a3db8f4e3d28f463cf8f3a3cd8f323cb8f2a3c98f223c78f1a3c48ef63ba8ede3aa61900344bfd5ad5661a84) else (if page < 12 then 0x5c18c6619bdc994fd43166c49c297c45433847967f630cc274fd9f896a3514a4d15f837c2df09613628d5abd8e877420dc840d0f400f93da3e700062539ae836d8b4d280935d6bf407e52f40080009cc301f0d168045e2183f58eb31e12fc7869e4632f1dd26a51a931ab000e00306b2 else 0x5b0e194b1452301ea0ca73553bf0ff1ac661e9fba723561276894416489b3d2505a536635f386aa5b9783e17054230d18821c030785610461a4c6d7e2a1c96afa28e836cb705239ed546f17017a950dc48454aa521d048330a0ff04b1c2f787928115cdcc615c591f56b97b101ed695)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x687db286a55b136f65a3668ddb276cba08088ee0d88369d2685d1d22682972377321a56dc19f06e2db8c8035a3e682d9fe67bdae667b99f6803a0128041a0e6f45b756db9b7f6681a1e85ddf127c321a76c75b187ab989f7e121dc83ce05582f1a196a3a23208141fa4df03174ac52ad else (if page < 15 then 0x17d875f4f251977e5d9a10c414a3507400304893e54f715e90104d083438d06380ce1b0ce4338084020d0d012e44b941a2506941c0f383d50fa44095af83cd800c1e11d881dd0c1430d6da9a0668ca0c581c9a0c7ea5b716bd9e137845fbb7859af484461138449fc27851bce7455a29 else 0x641fc76bdd9423ce5f695480e130b2c7f4616dae2397c9744ea83181dfc9d86a00e004b7028a0a0c7b7315608671a19e06ae58657ef0da94751d1f6821c7e71b19d76e4d9dc67fddc933441eb0d1a05c78420b077ada1366599976a419056a15cf766398ea5ae8cce0c3c9a92d6477a)) else (if page < 17 then 0x55f8ea83f7020c04c54088f701dc764618d4a15f3b44a40750c2830942a47606e6d6e5018591e8f7d40a7d757a43b84c7c7e4c7cb5b643790fd5ea739807f381dc3ea088d9f10aad7c987ccc5f42795fe4130f345be173b5339364498d0fe4c441f430e076f281dead832198f0c552d7 else (if page < 18 then 0x19c53834e112980fbc31a337478e0f4c1c10a4c00138849da4ad1b015489fc447049b1472dd7426886756391f0118796798a31fe550f40744fde0730801ca870d82bb0b3529623610137f5d1d038602332025c5d09b87750f30d1214f48300864e983a5cfd11610312820deac08bd57d else 0x1fac64f2cec3112ca062633d818566c93e318cce0d0cac2bc531859d1db139e677d2a80f8cb1c7079c1f473935f496dc56716dacb16b99331f70f480869a23829d2a2618d47f15184aa223df1f75bcf257f7dd8c43b9dfc8704dff0251f801a7c8100f78ccd0b40f6b6ae0d1962b9382))) else (if page < 22 then (if page < 20 then 0x47495750e54373165438332d2e67f191d539a9a30252ccc14b443285c2417887018416bc49803ad8f6f4db1926013dacd8395abf478411f6c446a50201371385c3487cf4cf03cea17a5e9cf9a0808cc50bc036325249a10244cd50c6cf8125ac99407343220c84fee0bfd367065ccf5 else (if page < 21 then 0x1a410aa49b47e0792210e32899162a9c6f927b0cfc25320e869660571fb486f161894230a4b141a78d8a362cb7a620d8b44452081801c1e5512480f07303ca473c78033599f8275cb6927b5b6347483334f2833247ac1884b8d4e318d567479b217225b170b1ffd7c759dc3ee7154689 else 0x1e343dc87e12cc42f4ce241b497759717273d5929c4744ca602ec0517699b7d18e92d93724c25788c3340cb9bd5173cf65323a13573b529760a56e2803cf47046420b05d9e6b7b3d5013d54c5b1dac97331fa1db189c3e070a0a1e2665fdb020dcef19c830e6bccd174be80aa1a6469c)) else (if page < 24 then (if page < 23 then 0x448128f81fc1ea666d90764118826ced8a26fd18dc00d58a1638d6a47c984f0638535e609804c69058e001e18a6637dc766305b6770d487622418b15a95f8d63198846615a4066118c78115a42637998663158b81b2447c63258c461f19b132fd913335cb311dec4123e3c3a12511282 else 0x41251b951b142a5d854a95b30b61179d46631dc66d18959d844e00a051a47f53591d414ffd3f854014fc41a198a78c81ce62cd27b70c9b5e5a314180e11283160d37d39ad6a05a0108902fd1136fed6a270898d95010548783179477d438772d51bb4590a287021bf14a90e5e4a35275) else (if page < 25 then 0x1d6596b18f59f918ed9516834692609c2ba658138c33106a24b207935ca6249192d85565e826c23588a13db4e0c27449d23cc46db12b9e4f12b44af7f5857e1fbdf3009bd4a4060c27002945824799c82278d1e7148867349ad0fb4b54698359997c69f058f1621b163cc1a7269d05cd else 0x23e41a4dfd8337c2fa09d416f)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8fdd3337ca1fc5580d1b48fddf6f49d5c1f773df9e4fdc3f94d098a8524dc6949d12c446e9f4c6d740ac522185b4fe06674e2c3ef8fdc51e46e150853092005a363f7530df2f8fde3f771923f787b23f7000105247f5fb378d40be0b6400161e14d70408f194ae11a547491d40591979 else (if page < 2 then 0x8fde3f78fde3f7717e3f70c39bdb8fdd90d73d83358fde3f75428c498fddae27c8a3f78fdc6988fddc6514763f78fde3f78fddf0d8fde3f78fddf0c8fde3f746e55097d2e3f7499a3f78fddf6d4b7d09449754ea7d5e3f78fdcc2c8fde3f753a22a24ff14bb509137c46723f770fd19d else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f753c23f78fde3f78fde3f78fde3f78fde3f78fde3f77d0a3f78fde3f78fde3f78fde3f78fddc348fde3f7329a3f78fdda0a46be3f746c0c2566c63f74a55c6670d9871)) else (if page < 4 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else (if page < 5 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7))) else (if page < 9 then (if page < 7 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else (if page < 8 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7)) else (if page < 11 then (if page < 10 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7) else (if page < 12 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else (if page < 15 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7)) else (if page < 17 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else (if page < 18 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7))) else (if page < 22 then (if page < 20 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else (if page < 21 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7)) else (if page < 24 then (if page < 23 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7) else (if page < 25 then 0x8fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f78fde3f7 else 0x8fde3f78fde3f78fde3f78fde3f7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x7101880b4023c4082031016c101880b4023c406202d014e202d0148046080c405a029e203101780478810406202f820310178047880c405e029c405e029008c101880bc053c406202f016e202f0168046080c405e02d97847f881bc06202f8203f01880be5a12996847e5a11d968467881b406202dc405e02d015f602f015802f580ec05a02bec05a02b005f602f01680ae5211f948467480c4052027dc05e027003e701b80a404fb80a404e007dc05e029013c7c23b6c07601f00ddb00f806c017d807c03600bec03a01b005db00f8074037d807c03a01bf807403600bfc06e01f00bd701b807c02fb807c02e007ae01f00c805f700f806402ff00c805c00f0f084e202f008803e780bc03e00f9e02f007802e7807c02200f9a02d00e80366807401a0059a02d0088036d00e804401b3403a00d005cd00880340176804401a00bc4052011004c9014804401348064022009,0xa8f0a610a330a0509d709aa097c094e092008f208c408970869083b080e07e007ca079c076e07580742072c071606e806bb068e06600633060605f005da05ac057f0551052404f704e104b304850458042b03fd03d003a403770349031c02ee02c10295027f0252022401f601c8019a016c013e011100e300b50088005b002d0000) else (if page < 2 then (0xfa06102e816f081740b604df20590248067c81840b2019c20590248067c81840b2049f206102c8157c81640ae019c205902b8067881840a2011e20610288127881840a204de2061028813f8814409e049c205102781367813409600bd2049022802714092045002e28194092045c502a812408b4109dd0426f41097d0425b41094d0423f4108ed0423340060020008203e01e00e0041fc07e02f00fff01f80dc03ff80dc05e01ffe03f01d807ff01d80bc03ffc07e03b01bfe03b01b807ff01d80dc05ffc08203f00fff02080fc06ffc08203f01dc101f80ec06f3b08fce817403e01e00ec06402a00d4e817407a01f00f007603200d5d81ec07602bbb01d80ac0377603f01d80ae6e12d9b84a66e11f9b84466c07601f00e006e032013005a6c0b603b00f8070037019005a6c0b603b00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f6e07701f80dedc07e037013c081c4082031e20410188047880c4052011e204101880a6080c4052011,0xb940b660b380b0a0adc0aae0a800a520a2409f609c8099a096c093e091008e208b408860857082807f907e307cd07b707a1078b0775075f074906e506b70689065c062e060105d305a60579054b051d04ef04c104ab044703e303b4038503560340032a031402fe029a023601d201a301740145011600e700b8008a005c002e0000) else (0xbf8446fa161be8506fa129fe07b02d80eff81ec0d603bfe07b035816fe81ec0d605bfe07d03d80eef2171bc8586f2141bc84eef212dbc84a6f211ff20750348167f81dc0ae037f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067b88586e2141b884b6e211fe206f03681a6de10db68427881b409a02dfa07103680b7881b40ca02df206902480a7c81c40d2029f20710348127c81a40ca029f20710348197c81a40ce029b08506c2137b084a6c211fb08476c2119b084470817c0ba059fe05f027807ff817c0ae01fbe057027807ff817c0ae04ffe05f02d807ef816c09e01ffe05f02d813ff81840be01fc205f02d807ff81840be05bfa05d0268077e81840ba01dc205d0268077e81840ba04dfa06102e8157081740b601d,0x940092a091408fe08e808ba088c085e0830080207ec07d607c007aa0794077e0768073a070c06de06b006820654062605f805e205cc05b605a00572055c0546051804ea04bc048e04600432040403d603a80392037c03660350033a0324030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x1c20a104f82668413e099048f0828413e09da104f82741234209f04e82677c17e0a104fef828413e097bf050827c12f4209f04d825f7414209d046d0827412a08d9d04d825411b4209d04d8236fc17609f04ddd827c13608bbb04e826c1177609f04e826ee4142099044d0826412a089d9050826412f4209f04c825edc13e097043db827c132097cf057824411f5e09f048823e8413a091046e682b412208dad04e824411b5a09d046822eb412208d045f48324152089a104c8244113920a90488226a4132091044d48264112087c9048822410f52091044821e040f2061020c081e40e20418103c81c40c30207d0308106040fa071030c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84defe11fbf8476fe119,0xaad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd01ae017f0150012100f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 5 then (0x3b81bc0d0067832818c08eef06f833c09fbe0cf063813f7c19e0cb063f6833418a08ddd066831411bda0cd06583173c19a0cb045fc83a41b20c9e90648314113b20c90628227a41b20c9062e4831c18a089e9064831c18b9e0c9063821e000c105f02f01700b00204041820b1050ff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fff82fc1760afbf05d82bc13f7e0bb05b827efc1760b7057fd02f81780bb05902a8135f40be05e02ec1640aa01d7d02f01760b20550268075760ab04d80eefc17609b01ddf82ec15603bf605f02e016e0b2053025bd817c0b805b82c812c036f605c02dc1640a604b00dafc16e09701bdf82dc14e037f105882bc123e20c105882bfbc15e0ab053df82bc1560a7ed05e82b411bda0ad0558237b417a0ad055f682b41560a5ad055829411b7e0bb05782aeec15e0ab045dd82b415608baf05682ac117760af05682afa41520a7044f482e41520a7bf05b82bc14f6e0af053821edc1520a7043d782a414e087b705782a414fc20c1050826784142099048f0828413a091e10508274133820a104e82668413a099048f0828413e091,0xcfa0ca40c750c460c170be80bb90b8a0b5b0b2c0afd0ace0a9f0a700a410a1209bb098b095c092d08fe08cf08a008710842081307bd0767071106e206b30684062e05d805820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083e41c20c18083e41e20e18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1e20e18083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1fa0f98083fc1be0bf8083fc1de0bff107783b41a3fe0ef06782bfc41de0cf057ff83c41de0afff07883bc19f0107e83c41dbe20ed06682b7f41e20ed056fe83c41da0cdf10748324153f20f107482a7e41e20e9064c041c20d9050c041c20dd050c041c20df050f0837c1b20a1e106f8374143fe0df067827ffc1c20df04ff0837c19e09fff070837c19ffa0dd0668277f41c20dd04efc8364192099f90708364133e20e10688247c41a20c9048f08344192091f10708344193e20d10668247c41a20cf048f0834419e091f1070834419fa20cf0648247c41a20cf064f8834419e0cd,0xa9c0a870a720a5d0a480a330a1e0a0909f409df09ca09b509a009700940091008e008b008800850082007f007c0079007600730070006d006a006710642061305e405b505850556052704f804c9049a046b043b040b03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xf305b00d8047e60a8014008ff81e609e03f007be01e609e03c007bcc1e009e038007bcc18009e020007bcc17409e01d007bcc15009e014007be01e609c03c0073cc1e009c0380073cc18009c0200073cc17409c01d0073cc15c09c0170073cc15809c0160073cc15009c0140073cc13c09c00f0073f81e609803f0063cc1800980200063cc1580980160063cc1500980140063cc13c09800f0063f81e607e009fc03cc0f0013f30600100027e60ae017004ff81e609003f0043f01e609003e0043e01e609003c0043cc1e00900380043cc1c00900300043cc1980900260043cc17409001d0043cc15c0900170043cc1580900160043cc1500900140043cc13c09000f0043cc13809000e00438a0c4e2811202081ff03ffe81f7e40f3e6073f1038f781bfb40dbd2069df02fee8177640b3a2051cd026e48126fc07f7a03db1018d780beb405b5602ba9014d3809e9404b3e01f,0xa980a690a3a09fe09c20986094a090e08d20896085a081e07e207a6076a072e06f206b6067a063e060205c6059705680539050a04ce04920456041a03de03a20366032a02ee02b20276023a0224020e01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0xf006802ee009003f802400f140120058c0271802e600bb003d8017b51d5fa01cb7f81f00f303f01e3f01f00f303e01e3f81e60f003f01c3e01e60f003c01c3f81e60e003f0183e01e60e003c0183cc1e00e00380183f01e60cc03e0133f81e60c003f0103f01e60c003e0103e01e60c003c0103cc1c00c00300103cc1980c00260103f81e60ba03f00ebf01e60ba03e00ebe01e60ba03c00ebcc1e00ba03800ebcc1980ba02600ebf81e60b603f00dbe01e60b603c00dbcc1e00b603800dbcc1800b602000dbcc1740b601d00dbf81e60ae03f00bbf01e60ae03e00bbcc1c00ae03000bbcc1980ae02600bbcc1800ae02000bbcc1740ae01d00bbe016c0ae03c00d805de60b605700d805dc00b6057018006c02efe07982b00fc02cf807982b00f002cf307802b00e002cf306702b009c02cf306002b008002cf305d02b007402cf305b02b006c02cf305702b005c02cfe07982a00fc028fc07982a00f8028f807982a00f0028f306602a0098028f306002a0080028f305d02a0074028f305b02a006c028f305702a005c028f305602a0058028fe07981f8047f00f303c008fcc1e0070011f98300080023,0xd580d3a0d1b0cfd0cdc0cc90cb60ca40c930c820c6a0c520c160bda0b9e0b620b260aea0aae0a720a3609fa09be09820946090a08ce08920856081a07de07a20766072a06ee06b20676063a05fe05c20586053d050104b8047c0440040403c8038c0350031402d8029c0260022401e801ac0170013400f800bc008d005e002f0000) else (0x4b822410f8a0a5042d2823410b4a089042c5821e2c10b0e085f207502af903a8197e81e40ebec0da06bde06d035f7034819f681a40cbac047ac0cf94047ac0cb9c0cbec0b601bba05b00df702b805fb81640af740aa045b205500ad7009d5009fd01e8077e80f405be80b403bf408203d8203d00ec101e80b7e80f4077e80ec03be80ec05b0407a03bf203900cf202900cf902080e6080e4053e4072037e406e019e406e0298203901bf500aca015f402be80e7a80cf300afa033e4067d80dc0675808e7011d500e8057a015002e402a005e806402bb009dc0275009ec01a00b,0x6ff06dd06bb069906770662064d0638061705f605d505b4059305720551053d05290515050104ed04cc04ab048a046904480427041303ff03de03bd039d037c035b033a031902f902d902b80297027702560235021401f401d401b3019f018c017901660152013f012c011900f900e600d300b200930074005500430031001f0000))) else (if page < 11 then (if page < 10 then (0x7982f817609f04e80ebe41e60e806c02e3cc17c0bc05d827813803aff079833c15e09ff807983c01d20c8f907983a01b00b7fd07983b01b80bcbf02000fe07d037017807c03bf305c02dc15e09601b7982f01760af04d00ebb81760b0057829811dcc0d6064031c10de20cf05f02bc1540918003081780b005001f008003e01a0074e80f403e01e00ec05401aee06782f815e0a90530247f81e00ef075039819d0007883b01d00d0057d0018008002080f007002f01047809e03e010007c034016e283341937003c81c40dc06803081400611e02f00f804001f00d005ac008003081780b80500104b80dc03e01800bc054026b001840bc05c02c0140041cc0d6067031c10de60b3fb079fb83cfd41e7e60ebf3073f98397cc1b7e60d7f306af203501980c80628213f417a09dfd05e82b6f415a09dfd05e82eef417609dbd05d82b7e4172099f905c82a6e4152099b905b82a7d01780b805902901294a095bd052dc8256e414b7a0b9ad0528216a414a085ad05482972c15608bab04d822f2c11a08bab046822e6c11a08ba704b821e9c112087,0xc9b0c520c160bc00b840b480b0c0ad00a6c0a2309da09910955090c088f083807e20799074f06eb06940671060d05b6055f050804b104750460044b04360421040c03f703e203cd03b803a3035a0338031602f402d202b0028e026c024a0228020601bd01a80193017e016901540132011000ee00cc00aa00880066004400220000) else (0x14103a00f007003201200523a07401e00e006402400a79c3a305f02f007c03ce886ee0b805900e0065bb0d3416003093445b07403780d005ec6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028c905f609a00d65e31a8300081978c6a0ba01d5f409400a4c307b01db811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063a01c541d40e6035019b961c5c1cc066e2c6ed0720193581a1c19804ceac74107801c3ab1cb41d406ae8071707501aaaa022810800a0025540450218014006ed60f803c71419c0c0e2830009dc405d710075c405b71006ddac1fc07eed60fc03e7683a0f14376eb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da82c0da62bfcc224dc5a219c321fbfec3cfd3064bda41fc0fc03f01f2aa02181080060027c03cc16c04101cfc03cc13006102c8127cc190048f304f027013608a,0xabd0a660a0f09c40979094808fc08ca089808660834080307d1079f077b0756072406d806a60674064205f605c405920560052e04fc04ca048b044c0427040403e103cb03b5039f03890364033f0327030f02f702df02c702af0297027f0267024f0237021f020701ef01d701bf01a7018f01780161012200e300a7005e003c0000)) else (if page < 12 then (0x1c507f03cc0fc055e046c3079817c09e01fbf00fe079833413a07e02080c4023e60c1048fe03cc13804101ede01d80dc03e01d00c8032f01600ad0550290119720b005682a813a091f807983a41900a8fe07982b813c04101ffe83cc1c20cd060eaf07981fc0be054027f9827c12208f0425d0079827803de60ba056010407be60f00768330159e60ae05602ac115c0c1e607f037819005fe60bc05d823411603a8003f41e60f006282f01590007c83cc1e00c10544001f20f307802e0151dac2020c103e01e3811abc1e7e60cf05f02f01760ae056013fcc1a20cf0628244109e60e006e83301390007e83cc1d80bce2030417ff00da06b035015c07801742009003700f805c0200090025f010007d03a01b00b803c9601c40ca03c01800b40553805c022009004001e00a00300138811e02f010403e01a00cde027413409904882325c06e01f00c005e023a081e40aa03c01c00c804801de204d823c05701c009804001f00d7982f81780bb05500eb0413a09a04c8232aa021009e02f0078013c41820be05e02e0140040f207203501a4052022009002800c0048401200300100048018009e60bc05c029012955010804f00f803c009c00d006002c013c09c0488238118020f907883b81d80d00587f03cc1c00df04f7f83cc1e20de05f79827013009504270236183cc0c205f00ffc03cc13004101cc001fe0f307002f813dfe0f3078833c17c09fa0030010007f02080f006e020fc07003741b40d404e75036819c0cb0457503681980cb0457203501980c805a02b0150044012e406a03301900440120050018009c80b405602a008802400a00300121207202d01580a8012,0x130512c8127c120911e711ab1156110d10c41088103f10030fb70f7b0f490f0d0ed10e950e490e000da90d5f0d150cd60cb10c4e0c050bc90b8c0b690b130aaf0a580a010992093b08f208a8084407d3078a074e070206ac063005d9059d055104d4048b044f041303d7038b034f030502bc0258020f01d30197012800b9004a0000) else (0x23c03e01b808003e01a008801e5804d01e00c005a02a01271416e037b604800d802155005e01f0078012000fd07d03d019a0c505e7141f40be05d82a812bc505d80ef0008203e01e00e006002f015009804000eee05f02c015e09b045e402a01300890430212000fd07983c415b0007883b81d00e105782478a065026f101f40aa052827c135c402080ffc41c80d4068833c18a084ea06d032c15a091046da604c0063901a80cc06282a4122089d604f026012e086f107682dc15e0a9bb05b82c015e0a6047022fb817c0b005782a811dfe0f3077037817dc507c03cc0f0055e203cc17a02de006f030017c09f04e02681300960104001f20f307402e2aa002800c004f3078833817c0af04f7101e60ce05ff6b08003cc19a0bb03e6af07981fc0be05400ffe03cc1da0cc0567f03801be0da06b033bcc17c0bb0568268117ac41e7fa0f30760384179abc1e607d02e815803be60f006002dc15008103f81033c17c0b005782a814de60f005d8278080031e283cc1e007002af983a01700b605802b81520a4e283cc15c05501779830017c0af054810006de60ce04f0102020ff07e83cc0f0040f306702f817609e01650018007102080f80780380107f83cc1dc0e105f554042802800de60e805f02dc15e0a904f0247f81e60ce04f7f03e81e409e04d01d80dfcc1b80bb04801f00e0010f305e02dc15a0a904a79838417009904801e00e0010e203cc1900c504276b07983c417006102c81278183cc0fe0710378192e903cc120084027807c01e004e060f303f81bc0c804f,0x11ce116a111310f010c11082102b0fe10fbe0f340eeb0ea20e650e0e0deb0da10d7e0d280cdf0cba0c640c280bec0b960b4d0b110ad40aa40a2709ea09b8096f093f08f308a7086b082207d907c10785073906d6068d0644060705a40567051104e20498044f03eb03af037d031a02eb0296024001f70194015700fe00b2004c0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x1d00b00548298148088ec06803341940c40466502a813408e046022fb01600ad0550290119e00c005882b0150090d8068032418c0c40447403401920c60620223701a00cd0650310119d80dc068033419408c8003e41ec0f406c02e2000ff07d03d81dc0defd07d03d01d80dc05e4001fa0fa07a0370179f00e006c83581a8098f807003641ac0d40647003641ac0d40640262e014009904b02501117804001e40ec06802c7003741b40d40660273f01c00dd06d0350199bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023bb81600af055029811de20ee07603a01a00b0e806c03401920c60446c02e013209604a0223401600a00488238111a00a00488238118088d0058028012208e04658028012208e0460223401600a004882301110007883b01d00d00584001e20ee07603401610007883b81d00d00586c02e014009904a0223801800a104f0270121bc0be050027c12c08ede050027c1340960476f02f814009f04d023b1814c096047022010f700b00548298148088f807803a41cc0e40647c03c01d20e607202a3c01d20e60720320151f80f007683a81c80ccec05e02c015a0aa0467602f01600ad0520233b01780b005682a8149980ac04e0234114084f007683a81c80cc0567f83cc1e20e1067c001fe0f306782fbe41e60f106c02dff41e60f106e02ef6018209d04c8223a81740ac055822a000fd07d03b01b91803a81600400190044600c205701b8080032008bf02000fe076030816c07c03b8e00ec03e01d00c8032f008003c81d00e206701bde0100079038819c0b0037,0x123511ec11a3115a111110c8107f10360fed0fa40f5a0f100ec70e7d0e340deb0da20d590d0f0cc60c7d0c340beb0ba20b590b100ac70a7e0a3509ec09a3095a091108c7087d083307ea07a10758070f06c6067d063405eb05a20559051004c7047e043503ec03a30367032a02ee02b20276023a01fd01b3015c00f800ae00570000) else (if page < 15 then (0x12c02080b405402400e80463004901c008003201600a5f010007d03d015408a03cb802000e206c034013c061fe0fd07883b81a00b0056e7832414c096047022010f1c03e818404001d00a0032000e106082f81760990205f80fe07a03b01c40bc03e84012005001000480180090e02700b802000f005001af808003e81e80e806c01e5f010007d03d01d00b803cb601f00e006d03501900990c026007002000d0050012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc01e40ec07403401600717804001e40e806802c00e220050010004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d7004001c40dc06c03401423c03e010007c0340160074001fa0f1077033c19a0b08c016007002000c80500111802c00e004001900b005230038010006402c01400447007802000e806802800c8e017007802000e8050019da0cd06282c01400910475b82bc1520a40488223c41920b805682a41110007e83e81e80ec05dc001f20f607a0324171c20b804c82581280888003f41e80dc06682b78417c09f04d025811db80bc04e826812808cfe06002fc16c0ae04f6002fc1740b6057027bf81800bf05d02d815dfc0c005f82e816c09ebc05002741340940464041fc0f807803801810107f03f01f00e00604041fc0fc0780380181fc0f007783a81cc0aefe06002fc1740ae04f70030014209e04c0243801800a104f0270131d00b805802a4148088,0x149d144613ef1398134112eb1295123e11e71190113910e2108b10340fdd0f860f2f0ed80e810e2a0dd30d7c0d250cce0c770c200bc90b720b1b0ac40a6d0a1609bf0968091108ba0863080c07b5075e070706b00659060305ba0571052704dd0494044a040103b8036f032602dd0294024b020101b7016d012400db009200490000) else (0x9b02d80ec03e01c00dc0640078003c41d80d006782c015fc20bc04e826812808cbb04f827412208596013407802f01680a8053960ae05602af880c1020ca00e206701b80c0052024a080ec06002d01000740171e03f816c07602000f805bcc1e20c005f02040fa079e106782c013209104702325c04f01f00c005e02a0137d03c818409204500e8066f808003e81e40d806b01dc700b803c00f807403200c8e013407802000e80680297803f81e40e204901b8067cc17c0bc05b82a413208a94012407003001480980497804001e40ec07402480e2c204a015006801c00c005c7c09402a00d003801800ba081d00b805802a81100297e03f81f40e204f01d807ff41f20f607883a01710007883b81920a9048f402e01600a9052021eec1600ad0520244117dac1e60cd05682740f90007f83cc1e00be0574b00d803c01800b4047e60f005702b00820318003e41e60e005c0262e015a0a905302441110007883b819a0ad048f883341780ad0550246dc1600a9052026410fdc0be05782a815208ef305f02dc15209f043f8833415a0910470222000fd079838017609ca002ec10004101d80823005802080740320089600ec05e02d0148033fc1fa0f907402df880f306702b413d0007e83cc19a0bbf106682b415209dc104e826412c088e605702a014e086e605b02a014e086ea05d02b815608ae405602a014a084da05d027013608ad605b0278130097d605b026012e086d404e026012a084e2033c09f0007903b01d00c205e02c01400700208003e81840bc050010007402800cb002000c205e02781240400199d02e80fe05b01f00ec06401d8c01a409204501c0080032014,0x130c12a81251120811cc11751146112310cc1075101e0fc80f720f1b0ec60e6f0e180dc10d6a0d140cbd0c660c0f0bb80b610b0a0ac10a770a2e09e50999094f090508bc0872082907df0796074d070406bb0672062805de0594054a050e04d104940458041c03e003a40368032c02f002b40278023c0219019c012c00c800640000))) else (if page < 17 then (0xd5c1c502601231a03b017602e01600a32e03b015203a01700b25003801800a4046008aa804d008803400d7e04001fc0fa06e02d813c07dcf8ddb1801c00800320130047c83cc1e20c904cfc83cc1e20e1064df810007f03701ac0bc03b01bfc83c41c20cf05782a6fc08003f81f40dc05e01d80beaa013c02200f0024700c204d01e008003a0140064001840bc05002680f004001d00a00332e03c41dc0be056823807402e8003081780b005001c008003201600a7101e20cf05782b411dabc1b40d606a01fc0c205f02a5540a701b80bc057028013c09201f00d805c01c004e203901a80c80628213b51c0f8185f81fc0e404001fc0fa066032017809e03e8003e41e60f1054f0307201c80d406603263407c83c41dc0d005780d80514104001840bc05501e00e00640240107883a019e0cd05782b6c008003081780aa02000af0207981680ac054be02000fa074026811407800d8f016c09e03e01d808003e00ef106482dc15e0a90525b825c07e03801a80cc03e01800bc0540268f01840b603e01d808003e016f907b03d01e20e106c02e23c07f03080f804001f00d003a5007103280e00600290047082c012208e04602223803c0100074034014008802f5707140cbbb01b40d606a6af07003500be054027807f1b02d815c0360176ae0660132fc02b00597e0150028d840d402a6db06d016b2e030008197017403ac680b601b63405700bb2f030017404001d71025011802c00c005202000c80238817e08f02000fe057010007f0010005802080f006e01f00c80523c06102b80f806e02000f806bf01e00ea07202f01600ad0550293f81fa0fa07c03d01c00dc06002f36414209b04b821a3803c01000740340190065e010007903b015408a038,0x13f013be1372132612dc129d1239122111d7119b115f10fb10b2104e100f0fab0f2e0ec80e4b0e010d9b0cf40caa0c920bf80bbb0b6f0b090a8b0a4209eb09ac094808e4089b081007ac075606f2069b065205ee05c90597053e04ff04da04b50490046b0446042103fc03d703b203730302029e022e01ca015a00ea00ae00570000) else (if page < 18 then (0x5f807602f015a08c02080c40237e04001fc0ec06e03580f80777e04001fc0fa07603700f80777e03f81e40e206e02f00f806f1e02f00f807602000f807401d0007d03081780a001d00c8033f81d80e206102c013c07c0208e01840b603b01000740291e02f00ec04001f00b003a20050016808002200e00447807c02000f805801a00b9600ec06002d01200440172c03881ac0760300168092f008003e81e40ae03700cde010007f03c81d00d0037dc060827413208ce283e41e6041e284001fa0f307883341600aff3078038015006002080c75785801e608003e81840bc0500100067cc1e00a80480104063f20f306482a413380080030817809e04902080f807802000cf983c015c0410188046000f3078834019e0cd064031415e0a804882138a0f305f02e016e0ae05458010006102f0160092020008f0207981840be054027f160e283cffc1f20f3070833c15ffc0f305b02b808203ff3057013c02200f0027e03cc15804101eff83f41f20f606482e23006102a80e00400190047101f2091e203cc1780af056827c1231c01d80b404001d00c802e5803b01800b404801d005df810007f038819c0bc03e01bf983c015009802080c4031fc0f307802b01020410167f83e41e60f105f02bfcc1e00ae054010406328038819c0820370148092aa00a403200a004f1026c12e03380e006002f015005bb01760ad05502a412355023009801c00c0052026010006402c0140054001840bc05702800dc04001900a7c03001780a804c02000f806802c00ee201fc0fa020f30700180080010ba01c4057827412202200c805efd17442500ac05400dc06002600463405702a006e027c6c5d105702a006e027c680ae05600ec0575f81e60900087401e00e006403001680a80480140067c83cc1d00e105c6682f01600ad0550292aa006402200a004eb032e8714098048,0x154b14e51481141d13b9135512f21290123911e2118b113410dd1086102f0fd80f9c0f6c0f080eb20e320de90dad0d230cda0c420beb0b870b3b0b160acd0a840a3b09ff09b6095f093c08e5088e083707d3077d072706de0695063e05ff058e054504ab043b03c00390035402ee027b023c01f001b1017f010300c7007e003f0000) else (0x8f01fc0c203b010007c03a016b802000f20710360184052011be047010007d02d80ec04001dfa06102f014008201d00a00338814102a810404801f00eca00e204901c00a4048011b001fc0fa06102781340412801b80c005202400c801f3c1920af054825811c087be01fc0fa07403881ac079c40a080f805e02d01480465004901b80c005e0290124700b803b010007c03a00c8e013407602000e8064017f20f106082f81780af0204780c204f01f007c02c0118c016006e02000f80640297c04001f40e806102d80efcc17c0b705802a4148087bc03e00fa079030815c06f1e02f010406e01f00c803a3806102a80ec04001f00ef1017c0ad04f8274123c405f02bc13e09d048f983c01580a802080c7cc17c0bb05782b4075e60be05b82bc152036f106682ec15a0a4048f8833c1760af0530246ec1600ad05202741171c03e813403a019008dd828013e09d04602163005802080740320169401a006e02f01680a65003701780b4052008f906482a414c0a40447e83e41e60cd06082eef007f03e81e4092037e7e0fe07e01f80f9d041e00c003801032f03001200400085d204c0240030010ba409e04c00780319a0bb05782b4153e20c905682a4133d041e00a803800a3880f1070830415fc407e8384182099e820f005701c005dc4080038418209dfd07983c41c20cde06023a082e80fe07202f015007803b01b808804001f00d0048009fc0fc07c03b81da0ea07403901c00c005802b2f008003c81d00d006002d015009003800c004ad810007f03b01b80bc03e01c00dc064016b602f016007c037013008003e0190074001e40e806803081780b005001c00827412c03d00f807603001680900177809402dc10007903280dc060029f306802f81780bb058028012208be006c030017a09e04e026412c020f306803241600ad050024411c084bf02000fe07603681ac07c03b,0x1584152014bc145813f6139f134812f1129a124411ed1196113f10e81091103b0fe40f8d0f360ee00e890e320ddb0d910d470cfe0cb50c6c0c230bda0b910b470afe0ab40a6a0a2009d7098e0944090508c608870848080907cd07910752071506d80699065c06200608054904b2041a039003130296022501b4014400d400640000)))) else (if page < 22 then (if page < 20 then (0x6b032e871400bac0cba1c502f00f807603700f8074033fe0df06a02d815c04101fef02e816c0ae02080ff1b02d815c04101f807f2f02e816c0ae02080fe000fa07903b01840bc05c02480e00417804001f40f206802c00e3c41d80e8068033c1600afc680ae05601040633605b01fc0f203e01d80e006e026e805c02c015a0a90444f026010006102f012408a03e01b807c034019c004001fc0ec06e02f010407c03c01c0082fc17804001fc0f2074033817807c0388e017004001d00d003358197438a0558c016007002000c805000f0007e83e81d80e1066f6b08003e81d80bb03c81d7f419a0bc05682a412208c8c01e40aa037010007c0337e814a08501600a3880c004001e40ca04101800a70015809c02000f40776e0a004f8264110085aa80bb04e82681320910050013880f3056827c1177e03880f305ef101f40bc0578268117c407f03f41f20f306001c4063ab838a005bb05802b41540a40465f81fc08003f81f40dc06402f015006e02200f804aaa013c05e00f0024001fc0fa074037017809a03e01dca00de06701c00c00520249601b007803001680a40190007c83d81920c505c02c01536004001840bc05502280825807d03880f006002d01500a6000ff07e03841b40d806a033c1980c9e060ea07303900d40660327c02000f2076038819407803801800b40558008003c81a00b004101f00f00400190046001f40c205e028013408203e01c0082f017007c03c010007c03a01a0070032e012804001c40d806501c00a402200d8e81d806e03201880bc04001f00d0066f011805b82000f206802c00dc040019aa812e01f00dc05e02a01480440090007d03a01840bc05b02800ec0410006102d814007801f00e8068019c40bc02a00f207102c010407c029c003a010407c032018009003a019a804001e40920300148090040019bc05801f008003e01900b00380111f05600c005a02a010007403400c9c03a80c005a02a010007403400c8003cc15c0a803e010406202ce204901b80b40520200088032f808003f81f40ca04501e00eeaa04600b00370100064014008b001fc0fa061028013c09a020,0x185b182917a91753170a16be167215f5159e154815091498144f13b8132e12b01266123411dd1193113a10e4108d104e0fea0fa10f580ef20eb50e830e390dd50db00d670cc20c830c130bbc0b650b010aaa0a4609c8096f08e5085b07de076206e4066605e8057505050495042403b4034402d5026401f40190012e00ca00640000) else (if page < 21 then (0x1f20f107703901a80d006283001600ad04200472e02fc13e03a0175e010007f03c81840aa03801bc600b005501c0080032016e202fc13fc407f82ffc81840bc058028010407c03c0180083c41dc0ec07403901a80cf06282c01098d01bc0cf05f027c12c02e00e60020009e04101f00f007002000f804f8185e01f80f807801c8092019d6065d0e2858010006102f016009e0208003f81e40dc04f02080dc03e01a00cff83f01f40f807b03801bc0cf06002fb5813c09804b8226000ff07c83d01b00b78f01840bc03e01d807c03a016ba00dc0608230038018ba00900085d004c0062e8027803d74013801cfe07e03e4180011ba05a70115d22d4808ae9169c13c02200f5d827c1360860426f02f81760b7050027c11c084bf40ac048010406202f8003f41f20f606c02e3fc1fa0f1074034019e0b08c01e40c202000c80580118d016c0ae03f80fed80fe07903881b80bc03e01c00dc064016bc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d7e01580a802080c6000c205e02e014007802000e80680294006001e40c204101f00f0041a00cf05782b412208c0446ae0e282000fe07d03c813c07c03b01b8066f808003e81d00d804d00ed8010006102f01700a0019d006682c013e09d048823b1a02b8150041018dfc10007d036013407802000e8032f808003e81940b804501e5f023808003e81b009a03c01000740197809b02d810007d03c819c07c03801b80ca5007902480c0052024003de010007d03c81a00ae038be02000fa079036016c0830007103601a009a03c01800b4052011d5c1c5030814409fc40800304141ac0cba1c50660322000c205e028013405a01d00ceae0e281566c0b603b00f806e02600b6b032e87140cbac0cba1c5038814409f0007f03e81b80bc03e01d80bc04001f00e803bf41e20bc05682a8148091d6065d0e2814409e011,0x159514fe14bf145b140413e113be134212c5125f11e2117c10fc107f10020fc60f7c0f180ecc0ea70e820e5d0e380dfc0dd70db20d730d370cd40c880c3e0be80b910b520ac80a4c09dd099e092108bd086707da0783072c06d60697062605cf055104c6046f041803c10344030502d502960233020e01b70185013900a2004c0000) else (0x4001840bc05b02800ec04001d00a70236184781b40d602f013c07c02000f807403200ed841c506a50017e0a1040010407c03c01c6b00e282b813806102e812005dc40a002000fe0410105f02020fe07983040fc078030816c07602ded45d00e2030416006101680a403c019e203fc1e60c102770207981e40c205a02cf030e203a81cc0e404001f40f207102e00c005a029cbc0ba05b027808203f01be362e882b8150041018f1028004101e00c0041740aa811e05d826c116086042010406e02f00255402f017007c03c010007c03a0190070030009c407d02bc15a09ade05b828013e09a0474b00e204d01e00b4052011bc02000f207603281140713a05d01e807c03c01d808e000ff07982f813c01ee203fc1fa0f904f4001840b005502800f004001d0064700c205b01d808003a00ce2030415c0ac0540280121c404001e40d006101800a4048019008df805d829012208b01880bc053f40f206102f013c09a02d0107e83e41ec0e8060f141ec0b805b82c814c0968003f81e40e806e034017807c037e060f00386af07983800f205a02c8153f41e20ee07403401612803c819406e02f01680a78a04d002e002000d004101800b405202000471025c04101780b4022007e203c41820a0c906282e01600ad054829bb583f81f8081020dc00fa079038813c06002d014f1007e01f8c012406e02000f8064029ac0cba1c504001f40f206102f014007801d00ce001b008203b01780b4052020ff07d03e41ec0ee070833e5806c01e00b4054024008c780bc037017808003e01900772035019e0cc064831415e0a904e82467407f03580f807803b017806aa010007902480e00600290100067880bf057dd02aa047817609d04d80f80400160088013880f605f02bc152096bf40ac05401040620118e017008202000e8050019fa0f105e02b41540910464001fa0f4070033c19a0c005802b413c0910470082fc034016009f0488238082039aa81c40a080f8078030017808003e004f907b03d01e20c906002e00230107c83c4180011,0x174f16df1638161315af154914ff147413f413b7136b12c4126b121f11d5113b10a11064101b0fc40f6d0f160ecc0e8f0e1f0dc80d710cf30c8d0c2b0bef0b980b280b030aaa0a610a0a09e70977092008f0089a085b07f707d4077d06e30680062a05d3056f04f2048e041e03fb036e032402d80281022b0186012000a0003d0000))) else (if page < 24 then (if page < 23 then (0x5f810007f03c817809e037017df80fe079038817809e03e01bfc83d81e80f106c02e230061024810403a0190047883341760b0056821bb819e0be05802bc14c084e203b81600af04f8213880fa05e028013e0960430213a01c80d406603141600af05682a412208de806282dc1600a90488228109780bb05b8274134099048f2035019e0c505802a41400910425d0050824406e02200b802800e004f1067833418a0ad0548244114084e283e01e20cf066830015a0a80488212000f1070836419e0cd056824410804fe203cc1d00b005682a71b05c01a80c505f82ec1600af04001c40dc05001b00b0050010ee06802f81600af0500244109dc0c505f02ec1600af05680eb5783c01b40d606a01c2e8026006e02200b80280099209104502273c19a0b00568280122084b00090017807c02400f00268033c1600a004882301099e0c905802b41400910427101e20af0568247880ee05802bc11c084d006482c015a0a0048823b8419a0ad054827c1237401820a100e0062e8030414201e00c7702dc15e0ad054826411c084cf064831c1760ad04e821009fdc0cf06282ec16e0b005782b6bc13e08f0427101600af053027c10c084ad048823410d8a0a90488228113d80bb05802b4118086cf04f823c1090007f83901a80cf05f02df2415208a044f8833c19a0a905002441099a0ad046821b3c12208f0427702f815e0ad05482381095f8aaa012b0055504800480219e0af0478212bc12208f042450218109f00f0072033c1600af05682a4132096047021e800c004001fc08203b01c0083fc1f20f107703901a80cf06483141600848003e81e80e806102f017009204501e00838a13a03580f807603700f8076f011804001e40e804902280e004001900a4b80dc03e01780a805200eb802000e206e0360140053840bc04d01f00ec04001f00e804401d1e02f00f806e01f00e8068033ac0cba1c504001fc0fa079037013c076037,0x161715b3154f150614af1466141013c6136212d81275121f11af113c10cc104e0fd00f860eb80e550df20da60d4d0d1e0cc80c6f0c190bc30b860b3c0ae60a9d0a5e0a1f09bc095908f608c708700841080507bc078d0736070706b10682065305fd05d80599056a053b05190482041e0394030a02a6021b01c4016d00f1008d0000) else (0x2aa83cc15802cf305d82bc14c09e0470100063e60e006002f81760b702f8103cc1c00c005f02dc08003fcba1c507983000c205ff3070030016e09e0206b032e8714180061028f983c41800bb030817408001daa816102f00f807602000f807402360079830017006102f01700a0040ed61c407983c419e06102f807f880f306002b813c0400188046aa044410a03b01b80c005a0290120047cc17c0b7053026410fc0c1e606f032013c05fabcaa80f302a007c03601900b80138a160079830013a07903081780b0040e284781e60e0060027408001f00b798087cc15a0a904e8266fc83f01f00f307803001740b605701b808203efc07982e808203dfc07c03cc1e0081020eaf07f83cc1e00bb0560204083c0c2820f305d81f40f207102080ec06e02de203e81780a004f8264122086ff079838419c0be057027fe01d80dc05e02d0148038011c407082c015e0a004f82381099741fc0f3070828012208e04602200fe0790278104076037e203cc1c20cf050027c123e60cf06282c0140099048823b8a0f307001fc0be04fe0617e07982e816c08003f81e40dc06402f00fbf81f80f306002d815c0ad05302200c805e028013c08003e00b004401dac0cba1c503f81f40f206e02780ec06fc407982f4120010e0617e07982000fe07903701900bc03e01ddb01fc0f206e030817807603801b809bab1c5c1e607f037813f8103cc0fe05f02a013f4383f41e60bc04e81c40da02daa8136067832416c08e04402100fe07901d80dc0097441e60ae04e826412004101880bf880f30568274132091e283f81e60f0037813fcc19e0c5058028013a091f306783141600a004e8244109abc2fc0fe07982000fe07d032015009e03e8083f81e60e0060828013c09d04c8100021fa0f3078838413babc1e60e00307e83cc1c20c105e02772e87141fc0f3070828013c09d03f81f408002c00f806002200ef305e02b415209904a7101e60d0067830014009e04c8244080031e0617e0bc05c01e607f03c81d80e206c01f00ec070030c681c505b02b810007f03e81b80bc03b00d6b032e871419e0b00500264123ac0d0058028013c09804b8247e010007d03c81840bc05c02b814006f280388194082038014809afc08003f81c40bc05702780f806f7e04001fc0f205b02780f8076037,0x1a3a1a0819a5194218ec18a01857180b17a8173516c4165e15fa157a153114e5147213f41383136e13321298125c121311ad112010bc106610050fa10ee00e890e260ddc0d420c5d0bdd0ba00b130a960a4a09fe099808f1087e083407ea0794073106a4061905dd05ab05620494044b03c0030c027f021901b6013900e200710000)) else (if page < 25 then (0x1abc1e6013ed665c07982bc10b7402820f3078021409202d0148047c419e0af0488230111dac1e60f1060021409204101680a4023fe0f807983601920af04f026410b820b704f8264128088bf012807c03cc1920c604c0214023740aaa0f307801c2fc03cc1220850208058017e60a4042eaf0bf03cc10007f03c81900a804f02080ef1a05001800a905382000fe04101e00e0041abc2820f304001fc0fa07903701900bc05402480f007001d0096af07f03cc18008003e81900a804f02080ec071abcd0e1c407e03cc1c008003c8074029abc1e60e003c81680b3c407f83f41e60f0070f0307982000fe07903b01c40c204901c00a4023dac1e60c906082140f1f00f3074032418c0c404c022010d55025008501c00dc0600290120044015abc3880f306002b015009802080c0031abc3880f3078830013004101800b405202400c5e025008003c819c06e030014f030e203cc0fa07902080c005a0290127101e60f007002b015009104281c408203000cf101fe0f307802b01500910428104060019b4e0f305400a2300f80798380070019009cb02500f307802b015009004281040760370180064021c407f838418209fe203cc1e00e8062030415808804301fc0f20300148064021c407983c01800ac054021408003000c8043fc1e60e106782f815fdac3880f307803041500780085d02aa84e823c05b01f00f007602000f805b880f105682a6aa030010a04101f00dc06002900e8064015c407983c418009e04e81025c0c002080f806e03001780a804001d00c801eaa07102820f305702a013c08501f00f006002400c802abf07100fe079026810404c02000e8064009c407983c41820b80580240021e60c005702b0150031e203cc1e20b905802bc123c407983c41600af054027012208c0440100033e60f006002b0150031e203cc15e0ac0540240062010e203cc15c0a902080c4023c0c2f00f303c81d80e206a02c0104070037b4e0f305700baf007903b01c40ca04101c7c83cc1e20e806002dc0235541e60a8014008bcc1d00d80648310110086e203cc1820ae05602a013e097048022b880f306203041620af05402701180880428064028011e203f81f80f307803801880ac0540270118085018006402c014008dd82c015e0ad0520233880fe07e03cc150028fc07983c01c00cd06202b013808c0457e03cc1e00dc066831015808c04579830015003e01d808c032011,0x1b8d1b681b291ab61a6d19ed197d193418c1188218291807177a16ed161f1585150514b9146f13d51389131912991219117f111b109b10030f780f460eef0e3d0e000d410cb60c6d0c070b7a0b4a0abd0a6609ce091a088d082907e0078906f106a8064405ed0560052e04d70481044203ec036e02bc01e3019a015000d300630000) else (0xed66af0e2050425812807982f814a09c042810407603801b80c005a0290120080024011ed65d007982bc10a011ff07e83cc1e20be057f6b0e203c41820bc05c02c00800209404602200f304280e006002900c8044019740aa8118079830410a03801800a404401e00571023c05b010007c022007,0x3a00284023801ef017c00f100570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1607 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9188 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000200001100000000000008000000000000400000201000002000000000000000020981221100060000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9189 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9189 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9189 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9189 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9189 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9189 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9189 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9189 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9189 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9189 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9189 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9189 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9189 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9189 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9189 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9189 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9189 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9189 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9189 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9189 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9189 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9189 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9189 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9189 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9189 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 7, refAt (1600+i.val)<9189 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1607) : refAt i<9189 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9189, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1607) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9189, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1607
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57500a0c144c0283051100a0c143c0283057b00a0c15e40283014100a5c08140297050100a5c0cdc029707ad00a5c09340297002d00a5c097c0297030900a5c15dc029709a900a5c14340297060500a5c15ac02970ac100a5c10940ac90141844b8050618d60141823e80506066a0141829c8050602aa01418310805060f1601418577805060bf20141819c805060a7a0141823c80506093a0141824b8050617b601418509805060d720141836f80506173a0141818d8050605f20141819b805060dba014180b0825fa027f00a3009fc31ac027f047d009fc0cd4027f053b009fc11ec027f0479009fc1244027f0493009fc18d4027f052f009fc14ac027f0569009fc3084027f092f009fc1484027f0c3d009fc1474027f0a59009fc029c027f0621009fc2fd4027f01d1009fc082c027f028903634029e03fa09cc8051c31ac0147047d0051c0cd40147053f0051c11ec014704790051c1244014706350051c14bc0147052b0051c028c014f05690053c24bc014f05210053c08dc014f0c790053c1474014f06210053c1fe4014f01cf0053c308c014f06c30053c07f414b100a386358028e08fa00a3819a8028e092e00a382fc8028e046a0c288007c31f4001f05290007c31ac001f047d0007c0cd4001f0a950007c1244001f04930007c125c001f049b0007c2f6c001f06350007c14bc001f052b0007c149c001f05230007c322c001f051d0007c15b4001f056f0007c1484001f013f0007c15a4001f000f0051c08d4190d000f82968003e18d6000f823e8003e066a000f829f8003e08f6000f82488003e0926000f823a8003e0976000f825c8003e096e000f85ab8003e001e00a380518029e014e014182a2805060bae0141849b8050605ce0c048053c12dc014f04bb0053c12e4014f0b570053c01dc014f05d10053c31ac014f047d0053c0cd4014f047b0053c1244014f04930053c11d4014f04c10053c12fc014f04bd0053c0cac014f06a90053c029c0283032d00a0c069c02830c0300a0c0c7415d500a7809c8029e00ee00a786358029e08fa00a7819a8029e0a7200a782148029e0ba200a7829f8029e08f200a782398029e0a6a00a7831f8029e05a600a782f58029e066200a7829b8029e173200a780aa8029e01da00a7862d8029e0a0600a786088029e063600a7836e8029e02da00a784be8029e09aa00a7809e81812001f04b70007c12ec001f052d0007c12e4001f0b570007c01dc001f0c6b0007c11f4001f03350007c14f4001f04390007c14e4001f04930007c126c001f0bdb0007c18d4001f04c10007c12f4001f069b0007c1544001f000f0053c0504014f09870053c140c014f0c590053c04e4014f0a170053c0cc4014f01a70053c17240a6900a3803b8028e18d600a3823e8028e066a00a3829e8028e087200a3829c8028e085200a381818028e17b600a380518029e014e014b844c8052e135e014b829b8052e029605d3802d8174e15de05d385558174e12ea05d3862c8140a014f0c6b0053c11f4014f03350053c14f4014f04390053c14b4014f053f0053c0c0c014f049b0053c14d4014f063f0053c2eb4014f0b970053c0cc4014f05d30053c2a7c014f0b990053c052c12f900a3803b8028e0a5a00a386358028e08fa00a3819a8028e0a7e00a3829e8028e0a7200a3823d8028e060600a3824d8028e17b600a3831a8028e0a5e00a382958028e0a4e00a382918028e0a3e00a382648028e098e00a381848028e014600a78053819fe049a067f80ef819fe0c42067f83c5819fe15de067f829b819fe1132067f829a819fe0c7e067f85d6819fe053a067f85cb819fe0662067f82e9819fe11c2067f85cc819fe0272067f8565819fe02aa067f8495819fe12fa067f8088819fe0322076e809fc31ac027f0491009fc18d4027f052f009fc14ac027f0527009fc148c027f0c8b009fc15b4027f0493009fc15bc027f0077009fc11f4027f0335009fc14f4027f0439009fc14e4027f0429009fc0bd4027f0c7d009fc14a4027f052d009fc1744027f0a95009fc14fc027f053b009fc0c0c027f0497009fc2f6c027f04c9009fc1314027f04bb009fc12e4027f0329009fc12dc027f04bd009fc1fcc027f0ae5009fc033c027f00d1009fc0534027f0c8d009fc04fc0cff000f033fc15440cff067f037bc2d5c0def06f70419c1fc4106708e70419c213410670b850419c16fc1067013d0419c20cc136b030504dac0c24136b09a104dac0004136b024104dac18b4136b0bd104dac314c136b01d30309419fe18d6067f823e819fe066a067f83f9819fe00ee067f829f819fe0606067f824b819fe098a067f8261819fe18ee067f8281819fe1506067f82a2819fe189a067f829a819fe053a0692809fc31ac027f047d009fc0cd4027f0a95009fc31f4027f0529009fc14b4027f0491009fc18d4027f052f009fc14ac027f0527009fc148c027f0c8b009fc15b4027f0493009fc15bc027f0c8d009fc31fc027f0539009fc10a4027f0077009fc2f6c027f053d009fc10e4027f0ae5009fc033c027f0303009fc0344027f08e9009fc3154027f0b1f009fc145c027f0169009fc0334027f0661009fc1fcc027f05d1009fc2464027f053f009fc126c027f02e9009fc147c027f04c9009fc131c027f04c3009fc0ca4027f09b5009fc1d54027f0323009fc0c24027f004d009fc0294027f024d009fc077c027f0a4d009fc19fc027f013f0647c14d4191f0bad0647c1c94191f0abf0647c0cc4191f0a810647c1514191f0c4f0647c27440b09013f8635804fe0922013f831a804fe0a5e013f8295804fe0a4e013f8291804fe1916013f82b6804fe0926013f82b7804fe00ee013f863e804fe0a52013f8296804fe0ba2013f823e804fe066a013f854a804fe0606013f85ed804fe1132013f8626804fe027e0c8f829b8323e0a8a0c8f845582afa191b0c7f0646c31ac191b047d0646c0cd4191b05390646c10a4191b00770646c2f6c191b053d0646c10e4191b0ae50646c033c191b03030646c03441919) (ReplayFast.packedGroup 3 0x14b82ac8052e187e014b829b8052e1882014b844b8052e0dca014b80d88052e1822014b854b8140a028304bd00a0c12fc02830c6b00a0c12440283047d00a0c0cd402830c3900a0c0cac028306a900a0c14f40283049300a0c17e40283033d00a0c10e40283033b00a0c04e40283053900a0c10b40283041500a0c14fc0283047900a0c12740283049700a0c126c0283047500a0c11cc02830bdb00a0c18d40283052f00a0c14ac0283052700a0c148c0283051f00a0c1324028304c700a0c13140283033900a0c188402830aa900a0c1e2c02830aef00a0c14dc0283089900a0c06740283015500a0c30fc0283053500a0c158c0283092d00a0c24840283051500a0c225c0283059d00a0c04440283))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa3848c8028e149e00a386358028e08fa00a3819a8028e152a00a3829d8028e0a7200a3823c8028e092200a382498028e093a00a382398028e17b600a3825d8028e097200a3825f8028e096e00a3825e8028e0146013f85ab804fe027e014182fc8050618720141844580506183e0141819d80506065601418216805060d52014180a08052e18e6) (ReplayFast.packedGroup 1 0x28e001e00a3831a8028e0a5e00a382958028e0a4e00a382918028e0a3e00a3863e8028e0a5200a382968028e0ba2))))
def a0 : List (Nat × Nat) := [(7,0x76b07982bc10a011), (81,0x76b07982bc10a040), (83,0x16e09f04c8244110085)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb83bc8157201d30c6b0074c11f401d303350074c028c01d307f30074c2f6c01d3053d0074c10dc01d306610074c14e401d304270074c12dc01d304bb0074c31f401d305290074c14b401d304b90074c04fc01d30b570074c186c01d301690074c003c01d308b90074c151401d304910074c050401d309950074c05b401d301a70074c2e6401d3012f0074c06cc01d304bd0074c12fc01d306a90074c124c01d3094f0074c2a5401d3047b0074c11e401d302c50074c193c01d3031f0074c29cc01d3075f0074c0c6401d300eb0074c03a403a3031d00e8c140c03a3039300e8c1bc403a3027903794050618d60141823e80506066a01418051805060fe6014180078050611720141809f8050602da014180d38050609260141824880506129e0141863e805060a520141829680506096e0141825d805060972014185ab80506189601418629805061732014180a0807460a8a01d1818d8074601ea01d1863a8140a034f0c6b00d3c11f4034f033500d3c14fc034f049300d3c126c034f0bdb00d3c1304034f04bd00d3c14dc034f070f00d3c2264034f063f00d3c14d4034f069b02e4405b60282016d8635805b608fa016d819a805b60146016d83f9805b617b6016d829e805b6086e016d8330805b60a72016d8213805b6096e016d825d805b618fa016d8294805b60a5a016d825c805b6027e016d85ab805b60c36016d80c5805b602d2016d80a6805b60926016d8248805b6129e016d8007805b61172016d82a2805b60ba2016d854a805b60936016d80a5805b61876016d829b805b61132016d80aa805b60a6a016d85c7805b60646063280a5c1fcc02970bdb00a5c14f40297043700a5c19840297053900a5c109c0297061b00a5c14fc0297061300a5c187402970c5d00a5c2f3c0a69014180518050618d6014182498050609220141809f80506129e0141825b8050609760141863e805060a5201418296805060972014185ab8050608fa0141819a80506001e0141845c805060a8a014183f9805060a7a0141829d805060a720141823d8050608f20141831a80506039e014180538050618a60141862580506189201418100805060a6e014185e180506178a055c809fc31ac027f047d009fc0cd4027f000f009fc22e4027f0545009fc14f4027f00a3009fc10dc027f0661009fc1fcc027f0c7d009fc14a4027f052d009fc2a54027f053f009fc11ec027f0479009fc2f6c027f0635009fc08dc027f0c79009fc190c027f07f9009fc073c027f0831009fc1b54027f0b99009fc0c64027f0293009fc0a34027f0a33009fc06d4027f0503009fc1544027f05cb009fc04bc027f00f5009fc1a4c027f075d009fc04140a69000f86358003e08fa000f819a8003e0a72000f80518003e084e000f829e8003e086e000f83f98003e001e013f863e804fe0a52013f8296804fe18fe013f831a804fe0a5e013f8295804fe0a4e013f8291804fe0a3e013f82e8804fe1232013f8527804fe0a32013f854a804fe0a76013f8248804fe0926013f8181804fe17b6013f819e804fe183e013f819d804fe163a013f8572804fe0192013f8066804fe019e013f809f805060672014180b680506157e014180a08052e029601a782a28069e18a201a7834a8069e115601a780108069e12e201a7818d8069e0a6e01a7853c8069e0c2e01a7831e8069e006605ba80b6c2f6c02db0c6b00b6c11f402db033500b6c14f402db043700b6c2b9402db00d100b6c033c02db053900b6c109c02db030300b6c130402db04bf00b6c12f402db08a700b6c239c02db09ab00b6c2e1402db05bf00b6c00f402db004b030b4052e001e014b809f8052e0672014b85ed8052e0146014b86358052e08fa014b819a8052e0a7a014b821b8052e0926014b82488052e183e014b85728052e025e014b854a8052e0a7e014b829d8052e092e014b81938052e0c86014b80a08052e0a8a014b83058052e0d2a014b84558052e068a014b818d8052e0a6e014b85f58052e1132014b80d28052e0ebe014b818e8183a02830bdb00a0c028c02830c6b00a0c11f40283033500a0c14f40283043700a0c003c0283049300a0c124402830c1f00a0c2b940283018b00a0c05a4028300d100a0c033c0283033b00a0c0cf40283066100a0c31f40283052900a0c14b4028305d100a0c2a540283053b00a0c14e40283030300a0c0ca4028304bd00a0c31340283053500a0c32240283053700a0c0554028301a100a0c313c0283090900a0c21340283004d00a0c24040eb1013f85ed804fe0146013f8635804fe08fa013f819a804fe0a7a013f821b804fe001e013f8249804fe0922013f860f804fe15ca013f806a804fe019e013f831a804fe0a5e013f8295804fe0a4e013f8291804fe0a3e013f863e804fe0a52013f8296804fe0ba2013f848c804fe149e013f828c804fe18fe013f858e804fe0676013f819e804fe14b6013f829c804fe084e013f8330804fe0fe6013f854a804fe082a013f829d804fe08f2013f8181804fe093a013f824b804fe08ea013f8239804fe0992013f8262804fe027e0141862980506139a014180e98050603ee01418120805060d960141819b80506060a014183f7805061126014183ec805060eb6014182a38050607fa014182818050601320141814c805060a8a01418626805060272014180aa805060a6a0141855f8050619120536809fc2f6c027f00a3009fc31ac027f047d009fc0cd4027f053d009fc10dc027f000f009fc124c027f0491009fc307c027f0ae5009fc0344027f00cf009fc18d4027f052f009fc14ac027f0527009fc148c027f051f009fc31f4027f0529009fc14b4027f05d1009fc2464027f0a4f009fc1464027f0c7f009fc2c74027f033b009fc0cf4027f088b009fc2a54027f053f009fc14e4027f047b009fc0c0c027f049d009fc126c027f0c43009fc25c4027f0617009fc012c027f07ef009fc19f4027f055b009fc1544027f01df009fc1c6c027f029d009fc14d4027f0899009fc3134027f0537009fc22ac0a89) (ReplayFast.packedGroup 3 0x7590051c19f4014705170051c0c8c0147046b0051c2094014704e30051c242c014704070051c2c7c01470c550051c296c01470c790051c0a340147058b037e4003e18d6000f823e8003e066a000f829e8003e0a72000f82488003e0926000f81818003e17b6000f831a8003e0a5e000f82958003e0a4e000f82918003e0982000f825d8003e0972000f825f8003e096e000f825e8003e18fa000f82948003e0a5a000f82e88003e0146000f83f98003e0cc2000f821b8003e084e000f8007803a6117200e982a2803a6027e00e985ab803a6129e00e9830d803a6036600e98068803a6029a00e980b4803a6028200e984ca803a60d0200e984e9803a611ce00e984d5803a601d200eb809e803ae0266))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53f0051c11ec014704790051c0c0c014704750051c2f6c014704bb0051c12dc014704b90051c20ac014704c10051c12fc014704bd0051c1fcc014706610051c28dc014707ab0051c2744014700cf0051c0344014700d70051c05a4014705530051c313c014709950051c1554014703eb0051c15340147054f0051c118c0147004d0051c29440147) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4930051c003c014708530051c17440147052d0051c14a4014705250051c1484014708230051c10e4014705390051c1244014708210051c10a40147051d0051c0fb40147) (ReplayFast.packedGroup 0 0x1470c6b0051c11f4014703350051c14f40147))))))
def a1 : List (Nat × Nat) := [(7,0x3b583cc15e085), (81,0x3cc15e08504001e40b0041), (165,0x3b59c0c3880f3078038419c0be04f01e40e2041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b80d982ad2007f000f001fc214c007f05d1001fc14b4007f0529001fc1494007f0521001fc1474007f03ed001fc31ac007f047d001fc0cd4007f0a95001fc14fc007f047b001fc11e4007f0491001fc125c007f049b001fc0244007f04bb001fc12dc007f04b9001fc20ac007f008b001fc0cc4007f003f0049c206c0127008d0049c17e4012702610049c296c0127054f0049c06c4012705610049c1dc40127091d0049c296401270a550049c102418190091825d80246096e0091825c8024610560091826080246097a009180488024e08b6009382308024e0a9605528048c0fac012304bb0048c12dc012304b90048c20ac012305310048c1304012304bf0048c12f4012305570048c15540123045d02a9400fe0116003f8049800fe0662003f8635800fe08fa003f819a800fe0a7a003f8249800fe001e003f8429800fe0ba2003f8296800fe0a52003f8292800fe0a42003f8411800fe0872003f829c800fe0922003f8410800fe0852003f828e800fe07da003f854a800fe0a76003f8181800fe092e003f824d800fe17b6003f825d800fe096e003f825c800fe1056003f8264800fe098a003f8260800fe097e003f825e800fe146e003f80d5800fe0366003f80d0800fe15ca003f8064800fe019e003f8068800fe02d2003f83ad800fe060a003f801f80246012200a1804780286048200a183a680286084a00a18237802860e6600a182a98028614b200a182aa8028603a600a181f5802860a9a00a18299802860a9e00a18026802860c8600a183ac802860d2e00a18191802860b92050a8049c0cc401270c6b0049c11f4012703350049c14f4012704930049c003c012708530049c17440127052d0049c14a4012705250049c1484012708230049c10e4012704910049c2084012703ed0049c2a54012703030049c2f6c012704bb0049c12dc012704b90049c20ac012704c10049c12fc012704bd0049c0c840127013b0049c04d4012701310049c04e4012705030049c154c012705550049c0fac0127054d0049c153c0127004d0049c023401270a370049c06d401270ae50049c1584012700d10049c0a3c012707590049c0c8c09b9008d824b802360936008d840d80236046a02608045c31ac0117047d0045c0cd4011705390045c12440117000f0045c214c011705d10045c14b4011705290045c1494011705210045c2084011704290045c124c011708230045c14740117053d0045c0c0c011704bb0045c12dc011704b90045c20ac011704bf0045c12f4011700a30045c206c011705f90045c296c011700770045c03a40117008d0045c0584011701630045c0594011701670045c23a401170c550045c022c012701350049c04c4012700930050c15540aa5008b86358022e0926008b82e88022e0a5a008b82948022e0a4a008b82908022e1046008b82488022e1042008b828e8022e0bf2008b852d8022e00ee008b823e8022e066a008b829e8022e0872008b829c8022e0852008b829d8022e08f2008b81818022e093a008b85ed8022e0ea6008b83ad8022e0002008b82088022e011600a180478028614b200a185288028618e600a1828b802860bca00a1858f80286186e00a1822580286089a08428046c003c011b08530046c1744011b052d0046c14a4011b05250046c1484011b00a30046c206c011b00e90046c31ac011b04930046c208c011b04910046c2084011b051d0046c17e4011b0a5b0046c01dc011b047d0046c0cd4011b05390046c10a4011b053b0046c0c0c011b04bb0046c12dc011b04b90046c20ac011b04bf0046c12f4011b008d0050c242401430c4f0050c154c014305550050c024c0143075b0050c02440db9009386358024e0926009380078024e10a6009382e88024e0a5a009382948024e0a4a009382908024e10460093823e8024e066a0093829e8024e07da009382608024e0a9a009380268024e07d60093828e8024e1036009382fc8024e14b6009381958024e08720093829c8024e0922009384108024e08520093854a8024e0a760093823c8024e06060093824b8024e0936009382398024e17b60093825d8024e096e0093825c8024e1056009382648024e098a009381908024e02760093809c8024e0a06009382a78024e18220093811a8024e0b56009384918024e0506009382b08024e0dca009384f78024e05f6009380ec8024e06460093859f8024e1682009381208024e153e009380068024e005a009381828024e00ae0093802c8024e0142009385678024e0b66009384aa8210a011b0c6b0046c11f4011b03350046c003c011b08530046c1744011b052d0046c14a4011b00a30046c206c011b05250046c1484011b00e90046c1e2c011b0aef0046c124c011b08230046c1244011b08210046c1474011b05f90046c296c011b00770046c14f4011b04390046c0fb4011b03030046c12ec011b04b70046c12e4011b082b0046c1304011b04bf0046c12f4011b005b0046c0234012703210049c04ec012701350049c04c4012701390049c140c012705530049c1554012703eb0049c15340127054f0049c0134012702350049c0a0c012707590049c0c8c13dd008d802380236008a008d86358023608fa008d819a802360a72008d8248802360ba2008d8296802360a52008d8292802360a42008d8410802360852008d828e802360a7a008d829d8023608f2008d824e8023617b6008d825d80236096e008d825c802361056008d843980236133a008d83a5802360dba008d84f88023614b2008d823880236011a00938049803ae02b600eb80aa803ae126600eb8639803ae108600eb81bd803ae124200eb841c80f8201d30c6b0074c124c01d308230074c124401d308210074c147401d305f90074c296c01d300770074c0cac01d3047d0074c0cd401d3053b0074c14e401d304790074c0c0c01d3049d0074c11cc01d30bdb0074c12e401d304bf0074c132c01d306210074c31cc01d30a590074c264401d305030074c315c01d30c710074c0c8401d300450074c058c1339) (ReplayFast.packedGroup 3 0x4730026c12e4009b04bf0026c118c009b004d0045c2944011707590045c19f4011705170045c11ac011708250045c138c0117090b0045c101c01170b1f0045c3154011706170045c296c01170a1d0045c31e40117028d0045c140c011704cb037a401e6063600798195801e618d600798249801e60ba200798296801e60a5200798292801e60a4200798411801e6092200798410801e60a3a0079823c801e608fa0079824e801e6092e00798239801e617b60079825d801e6096e0079825c801e610560079825f801e6097a00798193801e602720079803c8022e0d52008b86088022e0a06008b807a8022e01f6008b82b08022e14b2008b835c8022e0416008b81068022e14b6008b840d8022e0006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d10026c14b4009b05290026c1494009b05210026c31ac009b04930026c1244009b0a370026c11f4009b03350026c14f4009b08230026c10e4009b0ae50026c035c009b00d10026c033c009b06610026c0fb4009b00910026c00fc009b00790026c153c009b031b0026c14e4009b08210026c10a4009b051d0026c11ec009b04790026c0c0c009b) (ReplayFast.packedGroup 0 0x26c2f6c009b000f0026c214c009b))))
def a2 : List (Nat × Nat) := [(31,0xf305782140f2058), (38,0x1e60af04281e40d6041), (60,0xe040f304281e40e2059), (70,0x19702000f105f02bc14a040), (72,0xe800f3)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f30001c2b94000700cf0001c03440007014d0001c23a400070c550001c013400070003003cc140c00f3086f003cc1c8c00f3054f003cc0cc400f307f1003cc239c00f3054d003cc155400f30553003cc04f400f309a103a74000e019e000386358000e0926000384118000e0922000384108000e00ee0003823e8000e066a0003829c8000e08520003828e8000e0a76000381818000e18f600038001801e6182a0079819081d4a009b03530026c0e14009b0b1f0026c29440a2d000d817d8003618d6000d824980036001e000d8429800360ba2000d8296800360a52000d8292800360a42000d8411800360922000d84108003600ee000d823e80036066a000d829e800360872000d829c800360852000d828e80036152a000d820a800360a7e000d829d8003608f2000d818180036093a000d824b800360936000d823a8003617b6000d825d80036096e000d825c800361056000d826480036098e000d840d8003618e6000d82f2800361552000d8026800360e42000d836f800360f3a000d82b0800361682000d828080036001a00798016801e6049a00798184801e60eaa007984c5801e6131a00798444801e600ae00798405801e6081e007985678210a009b000f0026c214c009b05d10026c14b4009b05290026c206c009b00790026c31ac009b047d0026c0cd4009b049d0026c11e4009b053b0026c31cc009b06210026c1e2c009b0aef0026c00fc009b0bdb0026c12ec009b04b70026c12e4009b082b0026c0764009b0a130026c0134011705610045c0b9c011709210045c0fa40117089901f340136001e004d8429801360ba2004d8296801360a52004d840d8013618d6004d823e80136066a004d803c8013603b2004d8509801360662004d81f6801360122004d8558801360a9e004d817c80136009a008b824e8022e08f2008b829d8022e18e6008b83108022e0f16008b85778022e0a4a008b82908022e0a3a008b82f28022e1552008b817d8022e007e008b829c8022e0922008b84108022e0852008b82498022e1046008b823d8022e0606008b85ed8022e01da008b80458024e14aa0093852e8024e0b5e0093818e8024e05fa009383ae8024e0252009380958024e09a6009384ba8024e0222009382818024e053203e88045c2aa40117053d0045c10e4011705390045c2f6c011704b70045c00340117002d0045c2b44011709970045c207c011708430045c165c0117080b0045c04a40ec100798635801e608fa0079819a801e6001e00798429801e60ba200798296801e60a5200798292801e60a420079828e801e6093a0079823c801e60a7600798639801e60bca00798554801e605f600798249801e6104600798248801e610420079803b801e60a7a0079821c801e60a7200798214801e6152a0079820a801e60a7e00798181801e6092e0079824d801e608ea007985ed801e609760079825b801e6097200798415801e6099200798263801e60d7200798365801e60d2200798106801e616820079817c801e60a02007982b0801e6001a00798016801e6049a00798184801e61316007984c6801e611120079841c801e61016007982078210a009b0c6b0026c11f4009b03350026c003c009b08530026c1744009b052d0026c14a4009b05250026c1484009b051d0026c1274009b04790026c14ec009b0c730026c1794009b0aa90026c0bec009b04930026c208c009b04910026c2084009b00770026c14f4009b04390026c2a54009b053f0026c0c0c009b04970026c126c009b04750026c2f6c009b04bb0026c12dc009b04b90026c20ac009b04c90026c131c009b031b0026c1ae4009b06cb0026c1a44009b020d0026c2d04009b02f90026c1404009b05610026c0034009b002d0026c0934009b03090026c1d54009b098d0026c015c009b0a5f0026c048413c1003f8635800fe0926003f8007800fe10a6003f82e8800fe0a5a003f8294800fe0a4a003f8290800fe1046003f828e800fe07da003f823e800fe066a003f854a800fe0a7a003f823c800fe093a003f824b800fe0936003f8048800fe17b6003f825d800fe096e003f825c800fe1056003f801f801360636004d803c801360a9e004d80458013614b6004d80268024e1036009382d58024e1246009382b08024e15da0093807c8024e14b20093859f8024e1682009383658024e1552009380878024e006e009380068024e02020093817c8024e14be0093801c82782009b000f0026c214c009b05d10026c14b4009b05290026c1494009b05210026c1474009b008b0026c296c009b0c6b0026c11f4009b03350026c14f4009b04930026c208c009b04390026c14e4009b04910026c2084009b04290026c0c0c009b02e90026c2f6c009b03290026c1fcc009b06610026c28dc009b0ae50026c0324009b00cf0026c0344009b004d0049c23a4012700930050c296401430c010050c0004014309710050c21c4014305a903a94024e18d60093823e8024e066a0093829c8024e0922009380078024e10a6009382e88024e0a5a009382948024e0a4a009382908024e1042009382148024e09260093851b8024e17b60093829e8024e10460093821c8024e15ca009380678024e01a2009381818024e0a3a009380458024e14b6009384748024e18aa0093806b8024e019a009383308024e007e0093818d8024e152a0093829f8024e08f20093824e8024e092e0093824d8024e08ea0093825d8024e096e0093825c8024e1056009382648024e098e0093835c8024e0d960093817c8024e03ae009382f28024e186e009385768024e0ac2009381038024e0a020093852a8024e049a0093818481dfa0117000f0045c0fb4011700910045c214c0117003f0045c01e40117054f0045c17440117052d0045c14a4011705250045c14840117051d0045c31ac0117047d0045c0cd401170a950045c14ec0117047b0045c11e4011704bb0045c12dc011704b90045c20ac011702370045c31e4011706430045c073c011700a70045c20c401170a590045c03e40ac1) (ReplayFast.packedGroup 3 0xd8047800360642000d8528800360482000d84438003609ea000d8323800360a2e000d832b800360ac2000d818d800360602000d8408800360192000d802a8003615ca000d8474800361036000d862a8003615e2000d84b180036158a000d816c80036163e000d812f800360806000d84a08302a00070c6b0001c124c0007000f0001c214c000705d10001c14b4000705290001c1494000705210001c208c000704910001c2084000700770001c00fc0007047d0001c0cd40007053d0001c10e4000705390001c10a40007051d0001c0fb4000703030001c125c000700910001c2f6c000704bb0001c12dc000704b90001c20ac000704c50001c130c000704c10001c12fc000704bd0001c00340007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd828e800360006000d852c800360002000d8249800361046000d803b8003608fa000d819a800360a7a000d821c800360a72000d821480036152a000d829f800360a76000d823d800360606000d824b800360936000d82398003617b6000d825d80036096e000d825c800361056000d826480036098a000d83a8800360ea6000d843c80036060a) (ReplayFast.packedGroup 1 0xd8635800360922000d80078003610a6000d82e8800360a5a000d8294800360a4a000d8290800361042))))
def a3 : List (Nat × Nat) := [(1,0xf3057826410a011), (6,0x2500f907982bc10a011), (31,0x7982bc10a079), (38,0x5d02aa83e01e6078)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf000ec2054003b034f000ec3064003b0525000ec145c003b0529000ec2c7c003b052d000ec185c003b0c2d000ec314c003b0003000ec16e4003b02fd039c4003e18d6000f823e8003e066a000f829f8003e000e000f83fc8003e0bca000f845c8003e05ea000f80068003e05fe000f85ed8003e0a7a000f821c8003e15ca000f806a8003e01a6000f80688003e019e000f829c8003e084e000f83308003e0fe6000f820a8003e05d2000f801d8003e1546000f80248003e0f4e000f849e8003e1146000f85428003e099e000f804c8003e0fee000f83b18003e009a000f82348003e028e000f80aa8003e028a083a8006c2f6c001b0c6b0006c11f4001b03350006c14f4001b04390006c2b94001b00d30006c1984001b00010006c14fc001b04910006c0ba4001b037d0006c304c001b038b0006c185c001b0a850006c2acc001b03710006c1fe414b5000785ed8001e18d60007823e8001e066a0007829e8001e0872000785728001e01a6000783308001e0fe6000780008001e0a760007829c8001e08f2000782488001e05d20007852a8001e000e000d81be800361826000d81c5800360c2e000d802480036150a000d855980036185e000d81b88003614b6000d805380d62000f0bdb0003c31ac000f047d0003c0cd4000f053d0003c10e4000f0ae50003c033c000f05390003c109c000f06610003c0004000f03030003c001c001b0a5b0006c3154001b096b0006c0d3c001b0c190006c145c163d0007852a8001e17b6000786358001e08fa0007819a8001e0a7a0007821c8001e15ca000780678001e0192000783308001e0fe6000780008001e0a720007820a8001e06060007845c8001e000e000d852c800361866000d84c980036127e000d80268003602be000d849e80036069e000d860c800360a2e0b1e8003c31ac000f047d0003c0cd4000f08b90003c0bd4000f0a550003c2f6c000f053d0003c10e4000f0ae50003c035c000f00d50003c034c000f00cf0003c0334000f05390003c109c000f06610003c1fcc000f04750003c124c000f00010003c177c000f053f0003c14ec000f04790003c0c0c000f049d0003c125c000f049b0003c0ba4000f04730003c1324000f04c70003c1304000f04b90003c12fc000f04b70003c12f4000f02fb0003c029c000f05e50003c1404000f002d0003c25dc000f024d0003c1364000f07390003c08ec000f07210003c1b2c000f06e30003c0c54000f00030003c151c000f004d0003c30dc000f00070006c169c001b001d0006c1dac001b0ab90006c00ec001b0aa30006c0124001b08a30006c133c001b05b30006c11a4001b09ab04214001e18d6000781818001e08fa0007819a8001e0a72000782138001e17b60007829e8001e0872000785728001e019e000780018001e0002000781748001e10f20007849d8001e069e05bc8001c00f4000703fb03a84000618d60001823e80006066a0001829f800060a7a0001829d800060a720001823c80006092200018249800060606000181748000617b6000180078000610a6000182e8800060a5a00018294800060a4a00018290800060a3a00018410800061046000182148000608720001801f8000600020003852d8000e0bf20003845c8000e1036000380268000e0cc20003851b8000e15ca000380668000e019e000380018001e14b2000780538001e0bca00078003800360c2e000d801e80036004a000d83a88003607f6000d839c8003605fa000d80168003613960a548003c003c000f08530003c1744000f052d0003c14a4000f05250003c1484000f051d0003c000c000f0a590003c2f6c000f0c6b0003c124c000f04910003c0004000f0a5b0003c17e4000f081b0003c28dc000f047d0003c0cd4000f053d0003c208c000f04390003c2b94000f00d10003c11e4000f03030003c1274000f04970003c31b4000f08b30003c0be4000f0a550003c080c0dbd000385ed8000e001e000384298000e0ba2000382968000e0a52000382928000e0a42000386358000e0926000382488000e0a3a000380008000e14b6000382fc8000e10360003851b8000e08fa0003819a8000e0a7a000384118000e0872000385728000e01a2000380678000e007e0003845c8000e009a000381c28000e10420003829c8000e06060003823a8000e08e6000384b88000e0a8e000386368000e11660003844a829520003003f0000c31ac0003047d0000c0cd4000305390000c12440003000f0000c214c000305d10000c14b4000305290000c1494000305210000c2084000304290000c124c000308230000c14740003053d0000c0c0c000300770000c000c00030a590000c0034000303850000c013400030be70000c0004000f0c550003c23a4000f00070023c0154190900018635800060922000182e8800060a5a00018294800060a4a000182908000610420001828e8000614b2000180008011e0926004784118011e00ee0047823e8011e066a0047829e8011e08720047829c8011e08520047820a8011e0606004781748011e17b6004780678011e008a004780238016e00b60079804f801e615ca00798474801e61036007985aa801e60c2e007984c1801e6190600798398801e6007a00798640801e6155200798227801e60132007982298210a001b0c6b0006c1244001b000f0006c214c001b05d10006c14b4001b05290006c1494001b05210006c2084001b051d0006c000c001b0a590006c0004001b04930006c208c001b00770006c00fc001b047d0006c0cd4001b053d0006c10e4001b05390006c10a4001b03ed0006c2a54001b047b0006c125c001b049b0006c11d4001b00910006c2f6c001b04bb0006c12dc001b04b90006c20ac001b000d003cc033c00f30045003cc016c00f3012b003cc05e400f30ae5003cc206c00f30963003cc153c00f305d5003cc2b6c00f30331003cc0b9c00f302d9003cc0b8400f30825003cc158400f30c03003cc22ec00f30689003cc03b400f3031d003cc210c00f30a2b003cc043415e5) (ReplayFast.packedGroup 3 0xa510006c3064001b07d90006c1d44001b075b0006c117c001b04130006c118c001b07c10006c16dc001b03870006c25ac001b05c30006c1fdc001b01470006c2264001b014303b24001e17b6000786358001e08fa0007819a8001e0a7a0007821c8001e15ca000780678001e0a72000782138001e0cc2000780008001e06060007800380036001a000f80078007614b6001d862a8007612d6001d81a7800761832001d828b82c7a001f00070007c0034001f0bdb0007c31ac001f047d0007c0cd4001f053d0007c10e4001f0ae50007c033c001f00cd0007c14e4001f04270007c1984001f07f30007c0004001f053f0007c11ec001f04910007c124c001f03030007c126c001f07f90007c1794001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4910003c11cc000f00010003c1e6c000f053b0003c14e4000f03030003c125c000f02e90003c11d4000f0bdb0003c1324000f04c50003c1984000f04270003c2b94000f00cf0003c0344000f00d30003c001c001b04050006c0be4001b008f0006c0904001b0a770006c29d4001b05e50006c0094001b05470006c2c7c001b05170006c311c001b) (ReplayFast.packedGroup 0 0xf0c6b0003c11f4000f03350003c14f4000f04390003c12fc000f))))
def a4 : List (Nat × Nat) := [(0,0x3cc15e085), (1,0x9400e006e030014809001e007), (3,0x17401e608502080c005a00a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d80008007618d6001d823e80076066a001d829e800760a76001d829c8007608f2001d8248800760926001d81818007605d2001d85ed800760c6a001d8297800760a56001d8293800760a46001d81d0800760ade001d85ff800760712001d81cd800760cc2001d821b80076084e001d8572800760c2e001d854280076019e001d852b8007612e2001d862a8007606b6001d80538296a001b000f0006c11d4001b0c6b0006c124c001b00010006c177c001b04bf0006c1244001b04730006c1e6c001b047d0006c0cd4001b053d0006c14ec001b05390006c11ec001b04790006c0c0c001b04970006c0ba4001b0bdb0006c18d4001b052f0006c14ac001b05270006c148c001b04c90006c131c001b04c50006c0034003b03a1000ec15bc003b0bff000ec0e24003b039b000ec1984003b0437000ec109c003b0ae5000ec2a14003b003b000ec013c003b00cf000ec034c003b0a57000ec19bc003b0969000ec266c003b07e7000ec29dc003b0663000ec0bcc003b0503000ec296c003b03a3000ec0904003b01ef000ec0a140d8d000f823a8003e18d6000f82498003e0002000f82ef8003e097e000f82488003e08e6000f83cd8003e08fa000f819a8003e0a7e000f829d8003e08f2000f824b8003e0936000f82648003e098e000f82628003e0972000f82fc8003e0b8e000f801e8003e159a000f81208003e049a000f84028003e0cae000f834881402001b0c6b0006c11f4001b03350006c14f4001b05390006c0004001b06350006c14bc001b052b0006c149c001b00070006c1474001b05710006c02dc001b00490006c1244001b05230006c15b4001b04290006c1484001b088f0006c10e4001b03030006c2f6c001b05690006c2b94001b066f0006c0344001b03ff03aa4001e097e000786358001e0922000782398001e0002000783cd8001e08fa0007819a8001e0a7e0007829e8001e0a760007823d8001e08f2000781818001e093a0007824b8001e0936000785ed8001e0992000782628001e000e000d8007800360482000d812280036001a001d8390800760ff6001d852c8007614aa001d845a8007600ae08b28006c31ac001b047d0006c0cd4001b04970006c1324001b04bf0006c1244001b04730006c0004001b079b0006c14ec001b04c50006c003c001b02410006c29d4001b05c70006c14f4001b00070006c0034003b05e5000ec00cc003b0aa9000ec0fcc003b03f5000ec2944003b0517000ec2c7c003b004b000ec10e4003b0303000ec0ba4003b0bdb000ec2fd4003b0ae5000ec0334003b00d1000ec2a14003b0755000ec0eec003b03b7000ec0ffc1069000f86358003e08fa000f819a8003e0a7a000f80038003e001a000f82f28003e0066000f85548003e07e6000f81fa8003e14a2000f828b8003e163e000f80258003e0872000f823a8003e0926000f80008003e0bbe000f829f8003e0a76000f829c8003e0606000f824d8003e17b6000f82648003e098e000f817c8003e0476000f81268003e0a02000f80078007611d2001d83aa8007614b6001d8475800760bf2001d80668007615ca001c8007c31ac001f047d0007c0cd4001f0aa90007c14fc001f02e90007c2f6c001f00d10007c0164001f0ae50007c2a4c001f001d0007c17e414b5000d80038003608ea000d8635800360926000d8000800360bbe000d825f800360922000d8239800360f36000d823e80036066a000d829f800360a7a000d829d800360606000d824b8003617b6000d826480036098e000d82628003614ee000d8331800360482000d80ef8003603a6000d852a8003614b2000d845a8003600ae08b28003c11d4000f0c6b0003c124c000f00010003c177c000f04bf0003c1244000f04730003c1e6c000f047d0003c0cd4000f053f0003c14ec000f05390003c0c0c000f04970003c2f6c000f06350003c14bc000f052b0003c1324000f04c70003c1314000f00070006c0034001f000f001fc29dc007f0663001fc0904007f01df001fc074c007f0a55001fc2964007f042b001fc1024007f003d001fc0e44007f0569001fc0d44007f0381001fc2244007f0a51001fc145c007f0b1f001fc185c007f089f001fc011412e1003d8635800f6092e003d8264800f6097e003d8248800f608e6003d8000800f60f36003d823e800f6066a003d829d800f6098a003d853b800f60482003d8249800f608ea003d82fc8303a001f00070007c0034001f051b0007c1464001f04750007c31ac001f04930007c0004001f05df0007c11f4001f03350007c14fc001f049b0007c0ba4001f0bdb0007c1324001f04c70007c1794001f0aa90007c003c007b0517001ec2944007b0c19001ec1044007b03f7001ec104c007b0381001ec17e4007b05c7001ec2d3c007b024d001ec0bf41135000f82f28003e000e000f80068003e08ea000f86358003e0926000f80008003e0bbe000f823e8003e066a000f829f8003e0a76000f829c8003e0922000f824d8003e08e6000f82648003e098e000f825c8003e001e003d811d800f60cae003d8126800f605fa003d8280800f6003a003d82fc800f6040a0acc800ec31ac003b047d000ec0cd4003b0aa9000ec0004003b053d000ec14e4003b0491000ec124c003b02e9000ec2f6c003b0635000ec14bc003b052b000ec15a4003b0351000ec0ecc003b088d000ec2244003b0b1f000ec19dc1135000f86358003e08fa000f819a8003e0bca000f85548003e097e000f82488003e08e6000f80008003e0f36000f829e8003e0a76000f829c8003e08f2000f824e8003e092e000f81748003e0992000f82628003e0482000f82e38003e0722000f81a88003e0766000f85fa8003e163e000f83908003e0cee000f852c8003e114a0bc88006c12fc001b0c6b0006c1244001b04730006c0004001b079b0006c11f4001b03350006c14ec001b05390006c11e4001b049d0006c125c001b02e90006c1324001b04c50006c0be4001b02410006c171c001b0a770006c0e04001b0bf50006c1c8416a9) (ReplayFast.packedGroup 4 0xec126c003b000d000ec14b4003b05d1000ec214c003b08b9000ec1514003b017b000ec032c003b0539000ec109c003b053d000ec10dc003b0415000ec14fc003b0303000ec2f6c003b0635000ec1324003b04c7000ec1edc003b024d000ec1544003b02fd000ec003c003b0a8b000ec1a8c003b0535000ec0c8c003b01ab000ec11b4003b057f000ec28b4003b040b000ec0d8c003b0ba7052c4003e05e2000f80e48003e14aa000f820681cba001b053f0006c14f4001b0a750006c090c001b0c070006c1edc001b06930006c19a4001b0a8b0006c0b8c001b01c902e54001e0a7e0007829c8001e0002000782648001e098e000782a48001e08ee000781108001e038a000785718001e1516000781268001e14ea0c068000c31ac000304930000c1244000300010003c003c000f0c270003c003c000f00010003c31ac000f047d0003c0cd4000f053d0003c14e4000f04910003c0c0c000f02e90003c2f6c000f06350003c14bc000f052b0003c149c000f05230003c0ca4000f000d0003c0074000f04390003c001c0077051d001dc15b40077088f001dc148400770571001dc10a400770525001dc15a400770049001dc02dc00770529001dc2b9400770aa3001dc19bc0077052d001dc033c007700d3001dc174400770c7f001dc24f400770003001dc133c00770919001dc1194007709b7001dc11a40b09001d800680076001e))
def a5 : List (Nat × Nat) := [(0,0x1e6085), (3,0x1740aa81c408f03cc1e20bc05682a012204101780a0014004), (6,0x1c407983c417e0bc05682a0122028), (7,0x5d008e02b412208d01e0080034005), (14,0x1a1cba01c40a083cc1e20b005682a81500a50488104050005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb990022c06d4008b04310022c18d4008b052f0022c14ac008b00470022c14d4008b0c630022c0114009305670024c0c4c0093022102d84011e0a4a004782948011e0a5a004782e88011e10a60047829b8011e0a8a004785cc8011e036a0047823b8011e0862004785ed8011e0c6a004782978011e0a56004782638011e0986004784038011e05720047818e8011e09a2004780978011e1626004782b38011e0bb60b2e8022c1744008b08530022c14dc008b01b50022c2f6c008b04430022c2e7c008b018b0519400fe0a4a003f8294800fe0a5a003f82e8800fe10a6003f85ed800fe0c6a003f8297800fe0a56003f8264800fe098e003f800e800fe0d32003f829a800fe0a6e003f8556800fe0886003f8631800fe0ace003f8110800fe0496003f8189800fe173e003f80c58031a007b0541001ec150c007b0335001ec309c007b030f001ec0004007b0bdb001ec18d4007b052f001ec14ac007b04c5001ec130c007b04bb001ec12e4007b04bf001ec12dc007b0391001ec15a4007b081b001ec0ecc007b0351001ec0e04007b0521001ec14a4007b09df001ec27fc007b006b001ec01b4007b051d001ec14b4007b0a5b001ec2d5c007b0a51001ec1744007b05cd001ec2c8c007b0517001ec214c007b0b1f001ec16b4007b0549001ec1914007b0477001ec0714007b079b001ec2d34007b06d5001ec0bb4007b01c1001ec2964007b066b001ec10cc007b0315001ec09ac007b0881001ec2dec007b03d5001ec00f4007f03d3001fc1a64007f0209001fc0804007f0537001fc2954007f05e5001fc0314007f05e9001fc1024007f001f051d400f60c6a003d8297800f60a56003d82b4800f60a42003d828e800f61036003d85f9800f617ee003d807c800f6007a003f8092800fe17da003f85ef800fe020e0a54801ec03e4007b0351001ec0e04007b0635001ec14bc007b052b001ec15a4007b0521001ec1474007b0a51001ec145c007b0b1f001ec2f6c007b04c9001ec1314007b0983001ec2904007b03bf001ec0be40479000781818001e092e0007824d8001e184e000780008001e17b60007831a8001e0a5e000782958001e0992000782628001e09760007825c8001e096e0007829c8001e0a760007829e8001e0a7e0007820a8001e000e003d81c8800f60ad2003d840d800f60766003d81a8800f60702003d8214800f60a42003d8294800f600d6003d8036800f60a3a003d8296800f614b6003d85ab800f614a2003d82e8800f61172003d828b800f610a6003d81ea800f6163e003d801d800f617ea003d81e9800f614ee003d84e4800f60bce003d84a9800f6162e003d82a4800f614aa003d80ea800f6081a003d821d800f60482003d8240800f60f5e003d82a8800f60b96003d8008800f60d26003d8431800f60a6a003d8236815f200770bdb001dc007400770535001dc226400770537001dc29d40077059b001dc1a64007702a3031040076057206328003c14fc000f053d0003c14e4000f0c270003c0c2c000f0bdb0003c1984000f04370003c109c000f0a270003c22a4000f05250003c14a4000f052d0003c1744000f08530003c001c003b00c7000ec0cc4003b0989000ec19a4003b01af000ec2ab4003b0b99000ec29d4003b059b000ec1a5c003b02a3030e4001e144e000782928001e0a52000782968001e18fe0007831a8001e0a5e000782958001e0a4e000785738001e0ba20007848c8001e14a20007828b8001e163e000784548001e184e000780008001e000e001d81c5800760102001d852d800760076001d80e480076038a001d852a800760a92001d820680072007704bb001dc12dc007704b9001dc309c00770635001dc14bc0077052b001dc149c00770ae7001dc22a400770a27001dc149400770529001dc001c0077038b001dc020400770a5b001dc22e4007705c5001dc03240077052d001dc31fc007705d1001dc246400770a51001dc145c00770b1f001dc14fc00770539001dc12740077049b001dc0c3c00770001001dc2f6c0077003b001ec2e9c007b0a59001ec2294007b0983001ec03e4007b00fb001ec0edc007b0503001ec1fec007b0291001ec0824007b01df001ec2d340f45003b831a800ee0a5e003b8295800ee0a4e003b8573800ee184e003b8454800ee144e003b8292800ee0a52003b8003800ee0716003b8040800ee14b6003b8296800ee18fe003b82e8800ee1232003b8528800ee0a2e003b858f800ee061e003b8000800ee17b6003b852a800ee003a003b8206800ee0812003b82a4800ee14b2003b84e4800ee0f46003b8145800ee1646003b83f481682003b053d000ec10dc003b04bb000ec12dc003b04b9000ec18d4003b052f000ec14ac003b0527000ec2b9c003b038b000ec0204003b0a5b000ec22e4003b05c5000ec14e4003b0427000ec1054003b0303000ec16d4003b012f000ec032c003b0a27000ec1494003b0529000ec14b4003b05d1000ec214c003b08a9000ec14fc003b049b000ec0c2c003b0bdb000ec15fc003b046d000ec0ee4003b0989000ec1a4c003b02b9000ec18cc003b0331000ec0b3c003b031d000ec2e64003b0537000ec23c4003b0859000ec317c0ebd000780668001e0192000782968001e18fe000782e88001e1232000785288001e0a2e0007858f8001e10a60007829c8001e084e0007829e8001e086e000783308001e082a0007829f8001e06060007824d8001e061e000785ed8001e098e0007825d8001e09720007825b8001e00de000780348001e14b60007845c8001e0a8a0007800380076001a001d800e800ee048e003b8113800ee0452003b801d800f614aa003d82da800f6081a003d82bf800f608de003d8236800f613b2003d81cb800f60662003d8167800f605c6003d829b800f61732003d80aa800f60bba003d842c82792007705d1001dc214c007708b9001dc151400770539001dc12740077049b001dc2f6c00770ba7001dc1fec00770953001dc296400770b99001dc17940077040b001dc03e412bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5290023c2824008f09df0023c27fc008f052d0023c1744008f0c7f0023c2464008f08530023c2944008f05450023c145c008f04310023c2c7c008f05490023c00fc008f0b990023c2fcc008f0bf70023c06d4008f00450023c0afc008f07770023c14d4008f046d0023c011c009305670024c26640093081d0024c317c0093055f0024c29a40093090d0024c1e24009301570024c05f4009303210024c213400930a710024c0c8c0fc50047823b8011e11be004782968011e0ba2004784298011e0a8a004782188011e17b60047831a8011e0992004782638011e0ce2004781108011e16ee004781258011e0aa20047818982692008b05250022c14a4008b052d0022c1744008b08530022c1514008b) (ReplayFast.packedGroup 2 0xf04970003c126c000f0c270003c0c3c000f00010003c2f6c000f06350003c14bc000f052b0003c149c000f04bb0003c12e4000f03290003c12dc000f04bd0003c001c008f03350023c150c008f05410023c00f4008f08df0023c289c008f0ae70023c22a4008f05250023c197c008f))))
def a6 : List (Nat × Nat) := [(3,0x3cc1800ae054029406200a), (14,0x1fa0f307883841780ad), (29,0x3b587101e60f107082f015a040), (30,0x1c507983001700ae054010006200a), (31,0xc6a0f3078838419e0c005e02b411606402a013c082038), (34,0x63507f03e01e60f107003001780b0056822c0c805e02a014009e041)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9490024c0aec009301cb0024c1e5c0df1000786138001e061e000780008001e0c6a000782978001e0a560007825d8001e09720007825b8001e097a0007824d8001e092e00078003801260092007981c8801e60ad20079840d801e6076600798290801e60a5200798035801e600da0079828e801e60a5a0079852d801e616ae007982e8801e610a60079803c8024e00d2009381e98024e002e0093819a8024e0a860093832f8024e057e009383bb8024e0a6a009380188024e0576009382cf82d8a006300010018c150c00630b230018c206c00630bf70018c18d400630bf30018c14bc0063052b0018c15a4006305210018c1474006305290018c0bbc00630b170018c2f6c006304c10018c12ec00630a110018c1544006305890018c098c006301b90018c04140063027f0018c1b5400630bed0018c0a94006302f10018c0724006301270018c179400630a550018c00ac13c1001781e98005e0c6a001782978005e0a56001782b48005e0a420017828e8005e1036001782948005e0002001781778005e162e001782648005e098a0017829d8005e0a7a0017829f8005e14ea001785fa8005e009e001785fd8005e0b22001784a98005e0bce001780ea8005e0aba0017852a8005e04820017800b800c617e2003180188024e0902009383d78024e0aa2009380708024e01c6009380058024e0faa0bec803cc206c00f30529003cc14b400f305d1003cc214c00f30001003cc0bbc00f30b17003cc2f6c00f304c9003cc131c00f304c5003cc130c00f30537003cc01e40127053b0049c00ec012708990049c22e401270bf50049c0f5c012708070049c29dc012705e70049c0754012702410049c254c012704810049c1ebc0b950079840d801e60a5200798296801e60ba200798429801e60a6e007981f9801e607ea0079831a801e60a5e00798295801e60ad200798290801e60a3a00798528801e60a2e0079858f801e6076600798000801e605de0079858b801e607de0079825d801e6096e0079825e801e6066a007982a1801e60a820079832f801e616460079800b801e600f2009381e98024e17e6009380458024e011e009381eb8024e0cd20093815c8024e05ba009382798024e16c60093836d8024e1422009380e48024e037206d48047c14a4011f052d0047c1744011f08530047c14dc011f06350047c277c011f05e90047c2824011f0bdb0047c066c011f0b9f0047c063c011f0a690047c2604011f060704404022e0c6a008b82978022e0a56008b82b48022e0626008b85fc828fa00f30635003cc277c00f30529003cc14b400f30541003cc17a400f30001003cc150c00f30b23003cc12f400f304b7003cc0cd400f3065f003cc174400f30853003cc131400f304c3003cc007400f30535003cc015400f30b63003cc0b9400f30b61041b401560a52005585ed801560c6a00558508801560aa2005580dc80156168a0055841880156041600558104801560402005581788015614b20055852a801560bca005582248015602160055806282b82009304970024c126c00930c270024c2f6c009306350024c289c009308a90024c1494009305290024c14b4009305d10024c214c009300550024c0074009305350024c110c009300690024c14dc00930aad0024c2264009305410024c237c00930a090024c277c00930049003cc151400f30b9f003cc10c400f3018b0063401a60d32006982a1801a60c82006985e581e8a00ab0a27002ac149400ab0529002ac14b400ab05d1002ac214c00ab08a9002ac18d400ab052f002ac14ac00ab0527002ac2b9c00ab0303002ac125c00ab0c27002ac0c2c00ab0bdb002ac131400ab04c3002ac2e6400ab00550034c14e400d3053b0034c14f400d3053f0034c105400d304270034c10dc00d300570034c14dc00d30a750034c166c00d3031f0034c016400d301af0034c1eac00d3012f0034c05a400d3017b0034c212400d3005b0034c22e400d306950034c0b5400d30a5b0034c0c6c00d307230034c232c0a05005b82e88016e10a6005b825d8016e0972005b825b8016e0a8a005b84ac8016e08da005b82af8016e12ba081c802cc289c00b30525002cc14a400b3052d002cc174400b30853002cc22a400b30535002cc0b3c13110057829c8015e084e005783308015e0a7e0057829e8015e144e005782928015e0a52005782968015e1732005782e88015e10a6005784548015e184e005781858015e17b60057825d8015e09720057825b8015e1132005780d28015e16260057829a8015e1312005780978015e02d2005780c58015e0d260057816e8015e063a005782a28015e02aa0057853d8015e0d0e0057842c8015e18be075e802ac289c00ab0525002ac14a400ab052d002ac174400ab0853002ac22a400ab0497002ac126c00ab0c27002ac0c2c00ab0bdb002ac18d400ab04bb002ac12e400ab0329002ac12dc00ab04bd002ac150400ab08df002ac282400ab09df002ac2fcc00ab0bf7002ac151400ab01b5002ac012400ab004b002ac14d400ab0989002ac0ae400ab02cf002ac13cc00ab0537002ac0c7400ab0601002ac134400ab018f002ac1d1c00ab0745002ac054400ab0153002ac213400ab055f002ac05cc103900498189801260092005584668230a009704430025c14a40097052d0025c1744009708530025c237c009705450025c06d4009704310025c2fdc009706350025c2fcc009705410025c2f6c009709a50025c28cc009708810025c04bc009700f5053440126096e0049818980126119a004984fd8166a008f05290023c14b4008f05d10023c214c008f08df0023c1514008f046d0023c2e64008f01b50023c10c4008f0bf70023c18d4008f0bf30023c277c008f0a090023c1504008f05430023c0cd4008f00010023c2f6c008f04bb0023c12e4008f03290023c12dc008f04bd0023c2664008f0c630023c2074008f0c5f0023c0afc008f055f0023c29a4008f090d0023c1e24008f01570023c05f4008f03210023c2134008f0a710023c0c8c0fc5) (ReplayFast.packedGroup 3 0x4bb0024c0fc4009302ef0024c142400930049003cc284400f30551003cc162400f30263003cc06e400f30b11003cc041400f3027f003cc1b5400f303d5003cc0a9400f302f1003cc072400f301a9003cc179400f30a55003cc134400f3002b003cc049c13c1004984a4801260f2e07b68018c206c006305290018c14b4006305d10018c214c00630c270018c0c3c006300010018c12f4006305430018c12dc006304bb0018c12e4006303910018c0ecc0063006d0018c2d5c006303350018c197c006302bf0018c1ddc006305350018c01a4006303d30018c18d40063052f0018c14ac006305690018c14840063051d0018c01ac00630a5b0018c001c006304c10018c00f4006302ef0018c00c40093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5290024c14b4009305d10024c214c009300010024c12f4009305430024c12dc009303350024c197c009302bf0024c1ddc009305350024c2c8c009306350024c27fc009300690024c0f4c00930bf70024c2fcc009303510024c0e040093052f0024c14ac009305690024c14840093051d0024c2944009305170024c2c7c00930bdb0024c13040093) (ReplayFast.packedGroup 0 0x24c206c0093))))
def a7 : List (Nat × Nat) := [(3,0x1e60c005702a014a031), (11,0xe203fc1e60f107003001700ad048810005e00b), (24,0x1c507f83cc1800b805702a0080031), (35,0xcba1c507983c41c00c005801f408203b), (36,0x1c507f83cc1e20c005e02c015c0ad052024408000b), (37,0x32e87141e60c003e818408203e), (42,0x1974ba05540e283cc1c20d006602c015a091047021c0fe07d02f00bc01c004), (43,0x1c407983801800ae05401fc082031), (44,0x7f83cc15c0a803e010406202c), (45,0x1abc2f817807c03cc10007d0308150076037), (52,0x3fc1e60f1070830015c0ad), (69,0x3cc1c00c005701fc08003f), (71,0x197438a0fe07983c417007d030814009e03e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x853002bc012400af0a5b002bc00f400af0057002cc237c00b3006d002cc10c40a890057831a8015e0062005785138015e0a4a005782948015e184e005780038015e1152005782978015e0a56005782938015e15ce005780248015e14b60057801e8015e0aa2005782968015e0ba2005784298015e06160057829f8015e1172005782548015e01260057829a8015e00b20057815c8015e0c660057802b814da012705d10049c214c012705450049c14fc0127053d0049c14e401270bdb0049c22640127046d0049c06ac012705370049c1eac012700690049c29d40127012f0049c05a40127017b0049c2e640127059b0049c016c012701050049c0c7c012708450049c26c4012700f303e8401b60c6a006d8292801b60a52006d82a8801b60a5a006d863f801b60ba2006d848c801b614a2006d828b801b6163e006d8429801b60002006d85ed801b6096e006d825e801b6066a006d82a1801b60a82006d84ef801b613fe006d8508801b60cbe006d8591801b6168a006d8030801b60952006d83e3801b616a6006d836a801b605e2006d80e4801b614aa006d8220801b600d6006d829a801b60216006d80368024e1732009380348024e0416009381008024e0a6e0093852c8024e0bca009382f68024e0bd2009382d182b8200db05290036c14b400db05d10036c214c00db08df0036c151400db01ab0036c295400db06710036c18d400db004b0036c2fcc00db0bf70036c0c4c00db08f50036c13ec00db01fd052c401ae0952006b825d801ae096e006b815c801ae0c66006b836d81a4a00c305250030c14a400c3052d0030c174400c308530030c18d400c3052f0030c14ac00c304c10030c159c00c300550030c14d400c304b10030c0ae400c30a030030c1a8400c3048703cb401560a5200558296801560ba2005584298015611be005582a2801560c6a005584ef801561412005582a0801560356005580238015600d20c628024c02040093006f01c5400f60002003d84a4800f60a7e003d82a1800f611be0b628018c001c00630c270018c0c3c006306350018c14bc0063052b0018c1304006304bb0018c12e4006304b70018c0e44006305690018c206c006303b30018c1484006305290018c01ac0063006d0018c14740063052d0018c296c00630b570018c00c4007b0949001ec0aec007b01cb001ec14fc007b06f9001ec1a84007b0797001ec1254007b02ef001e400c6103600318294800c60a5a003182e8800c610a600318018801260a6e004981a88012607020049831a801260a5e00498295801260ad200498290801260a3a00498528801260a2e0049858f80126096e0049825d801260972004981c8801260766004980368012616ae004980358012614b60049800380126184e00498187801260002004985ed80126097a0049802480156066a005582a1801560a82005585048015613be005584ff8015614220055832f801561646005582f4801560c02005582d680156168a0055802a80186095e00618104801860392006180fc80186040600618045801860be6006182f28018617ea0061852c801860612006181df8018616120061803082a7200ab081b002ac18d400ab0c27002ac14bc00ab052b002ac15a400ab0521002ac147400ab0391002ac0ecc00ab006b002ac296c00ab04b7002ac12ec00ab0529002ac14b400ab04b9002ac01b400ab0b57002ac174400ab0853002ac00c400ab0537002ac012400ab09df002ac282400ab0541002ac001c00ab0a55002ac024c00ab0055004fc0f5c013f04b1004fc0ae40c650055831a801560a5e00558295801560ad200558290801560a3a0055800080156097a005580358015614b60055825b8015609760055840d801560a5200558296801560972005580368015616ae00558024801560a860055819a801560cbe0055859180156061e0055850880156168a00558100801560bca005580628015610da005581ea8015606a2005581c08015614a20055828b80156163e005582a08015613fe005582d6801561412005582e8801560c02005584ef801560bd2005585ed8015600aa009f80cb8027e140a009f858b8027e159208128049c18d40127081b0049c14a4012705510049c14b4012705d10049c214c012705370049c2f6c012704bb0049c12dc012703d30049c022c012706db0049c01e4012705350049c066c012709730049c063c173d00798263801e6098600798258801e6057206e88024c206c009305290024c14b4009305d10024c214c009306350024c14bc0093052b0024c15a4009305210024c2f6c0093053b0024c14fc009309c70024c00ec009308990024c2fd4009303d70024c29dc009306930024c254c0b950031840d800c60a5200318296800c60ba200318429800c6096e0031825d800c60972003181c8800c6076600318036800c616ae0031831a800c60a5e00318295800c60ad200318290800c60a3a00318035800c614b600318003800c6184e003185ed800c600d2003181e9800c600620049829c801260a760049829e801260a7e0049853a801261172004985fa801261292004985fd8012612a6004981ea801260b22004982a88012614aa0049836d801260aba004980718012617e200498349801260a6a004983f58012608da0049863080126170e004984cc80126081e0049840e8157a00630c270018c12dc006304bb0018c206c006305290018c14b4006304b90018c0e44006303b30018c01b400630b570018c01a4006303510018c0e04006306350018c14bc0063052b0018c15a4006305210018c147400630a510018c145c00630b1f0018c01ac00630a5b0018c001c0063030f0018c000400630bdb0018c12f4006303350018c150c006309ff0018c197c006302bf0018c2c8c006307770018c00c4009304950024c126400930049003cc152400f30477003cc071400f30b4d003cc1b5400f305f3003cc1a8400f301dd003cc123400f3048b003cc0aec00f3066b003cc1b6400f30267003cc1c6c00f3027f003cc0a940b41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x441002bc1b3400af06e5002bc0abc00af0069002bc080400af001d002bc1f2c00af0537002bc2ab400af05e5002bc0c9400af011f002bc055413c90031861a800c60a8600318000800c616460031825b800c6097a0031819a800c616d20031832f800c611be00318247800c60c6a0031825c800c60a4a00318030800c60ce200318254800c60f8e003184a4800c6162e00318598800c6142200318131800c60daa00318493800c60e4e0031815a800c6039200318250800c60d9a00318372800c600d200318100800c60e3204fa8003c0c3c000f06350003c14bc000f052b0003c149c000f0c270003c001c00630031002bc289c00af0ae7002bc22a400af0525002bc14a400af052d002bc174400af) (ReplayFast.packedGroup 2 0x2bc30d400af08df002bc151400af0431002bc00c400af0521002bc147400af0543002bc000400af0b23002bc12dc00af04bd002bc0cd400af0b69002bc197c00af0541002bc2f6c00af04b9002bc196400af04b5002bc1b5400af0927002bc1c9c00af02b5002bc072400af0b33002bc125400af04a1002bc295400af0263002bc205c00af))))
def a8 : List (Nat × Nat) := [(3,0xf306002b8150031), (24,0x18d41e60f106002c015c0ad0548244082038), (30,0xf307883341800ad0540290122041), (36,0x1e60ae0540104062011), (42,0x32e87141e60f106002c015c0ad03e8104076038), (43,0x3b583cc1e20cc06002c015c0ad054824408203e), (53,0x3f41e60f106602ec15a09c), (60,0xfd07983c41b80ad)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f831a801be17e6006f82a0801be17b6006f8297801be0a56006f8293801be08da006f8023801be0096006f82b3801be00ba006f8255801be0ae2006f81cd801be06ce006f828e801be00f6006f8563801be154a006f852d801be1102006f852c801be01ea006f80de801be121a006f819081c0200db05410036c150c00db05250036c14a400db052d0036c2e6400db05d10036c214c00db06350036c14bc00db052b0036c01b400df05350037c011c00df004b0037c159c00df031302e7401b60a4a006d8294801b60a5a006d85cc801b60ba2006d8429801b611be006d82a2801b6036a006d8218801b617ee006d831a801b617e6006d84ef801b61412006d82a0801b60a86006d819a801b617b6006d8297801b60a56006d8263801b60986006d802a801b60a6e006d8403801b60c02006d818e801b609a2006d8097801b61626006d82b3801b60b9e006d8189801b6007e006d821f828ca00ab0001002ac12f400ab04b7002ac197c00ab0a43002ac0afc00ab02cf002ac0ad400ab0737025a400fe0ba2003f8429800fe0a8a003f85cc800fe17b6003f8263800fe0986003f825d800fe0972003f8194800fe096e003f825e800fe0752003f8403800fe063a003f8268800fe031e003f83a3800fe0e8a003f80a8800fe02a6003f8426800fe0abe003f80b982072006300070018c0c3c006300010018c18d40063052f0018c14ac006305270018c131c006304c30018c1304006304b90018c12dc006304bd0018c123c00630c350018c0cd4006305430018c1504006308df0018c197c00630031001fc015c007f0525001fc14a4007f0a09001fc277c007f052d001fc1744007f0853001fc1514007f0431001fc0154007f003f0036c147400db05710036c017400db00590036c2e6400db0bf30036c2fdc00db004b0036c14d400db06690036c0ae400db06e90036c0b3c00db069f0036c1a8400db00450036c1e5c00db02750036c01ac00db04b50036c2ea400db0b3b0036c0ad400db0b290036c1b940d99005982e88016610a6005985ed8016600d20059800e801660a6e00598556801660a6a0059822180166173e005980c58031a007f030f001fc001c007f0c35001fc00c4007f0057001fc0154007f08df001fc1494007f0529001fc14b4007f05d1001fc214c007f0545001fc10c4007f0c7f001fc18d4007f09df001fc2824007f0541001fc0cd4007f048f001fc0004007f0bdb001fc14bc007f052b001fc149c007f04c9001fc130c007f0a5b001fc01bc007f0a01001fc15c4007f003f002cc0c5c00b3079f002cc0aec00b30881002cc295400b308ff002cc110400b302f1002cc2c9400b30275002cc01e400b30535002cc06ac00b3006d002cc2e6400b30069002cc14dc00b30601002cc17a400b300590049c31940127049f0049c163c012705990049c1ed4104d006d846f801b60a52006d8296801b60ba2006d8429801b60a8a006d8199801b617ee006d83f2801b612f2006d852c801b605ee0b92801fc1494007f0529001fc14b4007f0c7f001fc1744007f0919001fc2944007f0517001fc2c7c007f0c35001fc18d4007f09ff001fc1504007f08c1001fc2804007f0055001fc237c007f0853001fc1514007f0431001fc277c007f0a09001fc0004007f04bd001fc150c007f04b7001fc0cd4007f065f001fc0ccc007f0bdb001fc12e4007f03b5001fc12d4007f0927001fc0ad4007f0a59001fc00fc00db0b990036c1b9400db0bf70036c06d400db00f90036c1d8400db01250036c048c00db017d0036c018400db02ef0036c011400db06450036c220c00db0a430036c277400db068b0036c1d2400db05350036c108410810061858b8018616520061813181b32007f0c35001fc0154007f08df001fc1494007f0529001fc14b4007f05d1001fc214c007f0545001fc10c4007f0635001fc277c007f0a09001fc1504007f0543001fc123c007f0001001fc01a4007f003f0030c14dc00c30b170030c180400c305e90030c01640f910055846f801560a4a00558294801560a5a005582e88015610a6005582a28015608620055831a801560a5e0055829580156095200558258801560ace0055802a814d200b30c35002cc237c00b30545002cc01a400b30537002cc068400b30431002cc2f6c00b30495002cc128400b3001d002cc0eb400b308c3002cc14d400b30155002cc110c13c9005782908015e102a0057828e8015e00de0a5a8018c0004006304bd0018c001c00630c350018c150c006304b70018c0cd40063065f0018c237c006305410018c2bec0063048f0018c0c3c00630bdb0018c12e400630b690018c2c8c00630031002bc214c00af05d1002bc14b400af0529002bc149400af0521002bc205400af051d002bc017400af0057002cc196400b304b5002cc1b5400b30927002cc1c9c00b302b5002cc2ccc00b30a59002cc128400b306ff002cc098c00b30817002cc0c1400b306cd002cc0c6c00b306e5002cc080400b305e5002cc006400b305fd04874015e0ba2005782968015e0a52005782928015e0a420057828e8015e0002005785918015e097a0057825b8015e186a0057819a8015e0cbe0057857d8015e091e005785ed8015e0976005783cf8015e16ca0057815d8015e1292005780e58015e0f5e0057852a8015e04e20057840c8015e0d42005780de8015e0dde005782588015e14b20057818e8015e0b1a005782048015e1686005782f28015e0032005782fe828e2006300070018c30d4006305430018c000400630b230018c12dc0063030f0018c12f4006303350018c2da40063065f0018c237c0063048f0018c2f6c006304bb0018c1514006304310018c00c400af0521002bc205400af051d002bc017400af0057002cc1e7c00b30b65002cc0aec00b301cb002cc135c00b307af002cc295400b30271002cc1a8400b30503002cc0bb400b301bd002cc110400b306ef002cc12c400b30a59002cc163400b302ad002cc14d400b300fb002cc1afc00b301ab002cc0c84134d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d50427401be02f6006f80b4801be025e006f85ed801be0656006f8236801be00b6006f8422801be1362006f8079801be020607d08036c00c400db09ed0036c149400db05290036c14b400db0b990036c174400db08530036c001c00db030f0036c2f6c00db06350036c14bc00db052b0036c0cd400db05430036c150400db08df0036c282400db09df0036c151400db04310036c06d400db006d0037c01bc012705350049c0154012704ad0049c14dc012705670049c31a40127018b0589401be061e006f8003801be0062006f84f6801be00da006f8188801be0936006f824a801be0a4a006f8294801be0a5a006f85cc801be0ba2006f8429801be11be006f82a2801be036a006f8218801be17ee) (ReplayFast.packedGroup 2 0x14303190050c14b4014305d10050c214c014305350050c18d401430a430050c0b3c0143055d0050c18fc014300e302a84027e056607cc8049c14fc0127053d0049c14e4012705d10049c214c01270bdb0049c2264012701af0049c14dc012707ab0049c29d40127059b0049c0c7c0127006f0049c15140127))))
def a9 : List (Nat × Nat) := [(24,0x3cc1e20c005702b4082031), (31,0x6af07f03f41f00f307003001780ac04001b80c805e02a014007c02c), (42,0x7f83f41e60f106783141600a9), (43,0x6340570240082031), (44,0xd5e0f307883841800bc05702b40c8054027810407c038), (48,0x7403601a00cf06482a4114084), (54,0xe283cc1e20e006002b8082031), (55,0xd5e14107982000fa0790308178076037), (73,0x35787101e60f105481f40c2041), (79,0x1fa0f907b03c41700a9), (80,0xd0e0ff07983c41d00bb05801f00c2051)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb8383803ae0e2a00eb80fa803ae03e200eb8250803ae158600eb8109803ae162e00eb8599803ae0daa00eb832c803ae037e00eb8138803ae09d2027e8068c12fc01a304c10068c1c2401a304b70068c000401a304bd0068c150c01a303350068c2da401a305cd0068c132401a304c70068c12ec01a306710068c12a401a3006d0068c1c6401a301e50068c2cb401a302490068c088401a30b170068c06dc01a306d50068c07d401a301cb0068c197401a3027f0068c098c096900b78468802de067e00b7803880d1a00db04a90036c123c00db00010036c128400db02510036c183400db00630036c088400db0b170036c084c00db07c90036c2abc09ed006382548018e0992006382638018e0be6006381248018e0bb6006380f4814020083048f0020c0c3c008304c10020c12fc008304bd0020c14e40083053b0020c14f40083053f0020c2d7c008304a10020c12a4008300310020c29d4008302430020c08e4008308090020c1ab4008301c30020c1aac008308b90020c270c068d0031829f800c609520031829d800c6091e00318000800c612b60031858b800c604420031831b800c6090a05f28005c001c0017030f0005c000400170bdb0005c1324001704c50005c12e4001700310005c27b4001705250005c14a40017052d0005c1744001708530005c01b40017000b0020c14d4008300410031c14e400c7053b0031c14f400c7053f0031c198400c70c1d0031c226400c704a10031c033c00c705370031c22e400c702950031c1a6400c70a750031c0b6c00c705450031c2f2c00c7059b0031c1fac00c7061d0031c2b5400c7031f0031c1eac00c7064b0031c018c016f00cd005bc0264016f0907005bc2c5c016f07db005bc084c016f0b890120402660c6a00998297802660a5600998293802660ae20099828e802660412009981058026606ce0099852c80266005a0b028020c00c4008309ed0020c1494008305290020c14b4008305d10020c214c0083000b0020c14d40083006d0020c0004008306350020c14bc0083052b0020c149c008305430020c1504008308df0020c2824008309df0020c1a64008305450020c14dc00830aad0020c10c400830c630020c159c00830041004cc062c01330b9f004cc0c4c0133005d004cc17b4013308c3004cc15c40133039b004cc0a8401330b2d004cc29240133051d004cc01ec01330201052d401060062004184f6801060c6a00418297801060a5600418292801060a5200418296801060a82004184ef8010600da004182a1801060d32004182e88010610a600418005801060a6a004185568010614120041846f801060a8a004182188010618c6004182b3801060a6e0041845f801060002004185ed801060a4e0041826d801060b1e00418063801060ae2004181cd80106104e00418189801060bda0041828e8010600f60041815080106165a004185248010604020a5a8005c01b4001700310005c27b4001705250005c14a40017052d0005c1744001708530005c001c0017030f0005c2f6c001706350005c14bc0017052b0005c2e6c001702e30005c213c001705450005c10c40017000b0020c0cd4008305430020c150400830a090020c277c008300550020c14dc008301a10020c00440083018b0020c2c4c008305670020c12b4008305cf0020c0c4c008300c70020c10fc0083044101b2400460a4a00118294800460a5a001182e8800460c02001182f48004603420011831a800460a5e001182958004609760011825c8004606520011825b80046097a00118634800460ace00118256800460b9e00118189800460e8a001183a38004602a2001180a980046109a001182af8004602e6081c8005c00c4001709ed0005c1494001705290005c14b4001705d10005c214c001700070005c01b4001702e30005c213c001705450005c10c4001706350005c246c001705510005c2e6c001709190005c0c3c00170bdb0005c14bc0017052b0005c149c001705230005c131c001704c30005c14e40017053d0005c14fc001706610005c3074001704150005c10dc001704ad0005c1a4c001707250005c0c74001703230005c02dc001705370005c0684001701550005c163c001700cb0005c0344001700d50005c033c001702950005c0294001700630005c15bc00170bff0005c0d9400170a510005c145c001700e90005c0bc4001700110005c002c008306450020c010401330c2b004cc026401d7065b0075c2d9c01d701bd0360403a60a7a00e9829d803a617b600e98263803a612ce00e98396803a614ae00e98204803a614ee00e983d8803a6040200e985e68196a014b0bdb0052c0e6c014b03670052c004c014b072d0052c2784014b04230052c02940ead00cf831a8033e0a5e00cf82958033e0a4e00cf82918033e148e033e805bc3074016f053f005bc14f4016f053b005bc14e4016f030f005bc18d4016f052f005bc14ac016f0527005bc1a64016f0a75005bc2f2c016f0619005bc166c016f061d005bc2b54016f02c7005bc0c7c016f02a7005bc018c016f0571005bc0d9c016f033f005bc1474016f0013005bc17d4016f0907005bc1f6c14b1006d8018801b613da006d8292801b60a52006d8296801b60ba2006d8429801b6000e006d8187801b6098a006d85cc801b600da00b7829d802de094200b78049802de0a6a00b7804f802de0a8a00b780da802860a5a00a182e88028610a600a18262802860a7600a1825080286012600a1829a80286013e00a182a2802860a7e00a1834980286063a00a1829e80286086e00a1829c80286084e00a183308028617b600a183d580286025e00a180b480286014e00a183af80286014200b78303802de056a05028053c14e4014f05d10053c214c014f031f0053c028c014f05370053c29d40b3500a3825d8028e097200a3825b8028e14f608588050c14b4014305d10050c214c014305350050c1a4c0143031d0050c109c01430bdb0050c1344014303190050c2aec014303250050c0284014705370051c055413c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xed8372803b60b2a00ed83c6803b601da0101836a8040605e2010180e5804060cba0101859980406038a0101825a8040612b6010180308040604ca010184618040604fe0101818f8040603e601018357804060432010182d280406062201018254804060962010185e98040617ae01018063804060a3a010180658040603160101852c8040614aa010182048040601e60101842980406157e0101829b804060a8a0101829a8040600e20101847c804060ee603aa8079c2f6c01e704bb0079c12dc01e704b90079c20ac01e705d10079c158401e708250079c285410c100ed846f803b6096e00ed8000803b6097a00ed82a1803b6066a00ed85b4803b603fa00ed82ca803b6040200ed8387803b603f200ed8068803b60a8200ed85d2803b6097e00ed8260803b60e1200ed8591803b60b9a00ed8247803b617b600ed825d803b6097200ed8415803b6098e00ed8261803b6065200ed8176803b60cb200ed8598803b6036e00ed80df803b604e200ed83e3803b60a0600ed8355803b609d200ed813f803b603e600ed8075803b6118600ed8313803b6092a00ed833a803b617a600ed85eb803b60bee00ed8063803b60a3a00ed8064803b602d200ed852c803b614aa00ed8535803b616f205608075c132401d704c50075c19ec01d704a1011f40346097e00d18260803460e1200d182a180346000200d1859180346096e00d1825e80346066a00d185b4803460b9a00d1826480346098a00d1825c8034601a2) (ReplayFast.packedGroup 2 0x3b6061e00ed8003803b6001600ed83df803b611a200ed8020803b611be00ed805b803b601a200ed82a0803b6174a00ed825f803b6098200ed8384803b60a8600ed8000803b6164600ed825b803b6097a00ed819a803b616d200ed82e6803b6091e00ed85ed803b6097600ed825c803b6040200ed80fe803b603f2))))
def a10 : List (Nat × Nat) := [(5,0x1e60f106002b8082031), (8,0x6350bf03f41e60cf05702b00fe079032015009e041), (24,0x3880f305f02c015a0a9), (32,0xe203cc1e00c005682a4062010), (49,0xf305d82c015a0aa052027812a03a), (54,0x3e01e60f006282fc1760b705802b415203a), (76,0x8f03cc1c20ae05082440bc03e01d80dc05c01f), (80,0xd0e1c407983c41800b005482000c2041), (81,0xd5e17807982000fe079030817c070037), (82,0x12c08e03cc1760ae05602700d805c02680f007602e), (83,0xd5e1c40bc03cc1e208003c81840be038), (91,0x1e60f00570240082031), (103,0x3cc15c0ac0480104062010), (104,0xe283f81f00f3078030017e0b005702b4152091), (116,0x5d02d307102380f307082f015209102e00f003a00c), (117,0x38a0f305f02dc152096), (118,0x3f81e60c0057027c082031), (121,0x38107141e60e006602000bc04f01e007402800c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x321006ec123c01bb07b5006ec27ec01bb08df006ec141c01bb02fb006ec295401bb0441006ec0bc401bb031f006ec0c5401bb05e5006ec150401bb0333006ec2f6c01bb0635006ec2f4c01bb00c7006ec29b401bb00f3006ec032c01bb0169006ec214c01bb0abf006ec1cbc01bb0a8d006ec151401bb0535006ec01c401bb002f006ec114401bb0af7006ec11b4122500d382f28034e0a8600d380008034e164600d3825b8034e097a00d3819a8034e16d200d382e68034e11be00d382a08034e15f600d381998034e091e00d3831a8034e0a5e00d382958034e097200d380e58034e09ae00d3836a8034e0a0600d381768034e166200d380db8034e037a00d3806e8034e0f8e00d3832b8034e0b2a00d3852c8034e00ba00d385ea8034e01a6010181898040601d609f48069c2f4c01a70bdb0069c12ec01a704b70069c12e401a7082b0069c0ca401a700d30080c031c02030a550080c05a4020302090080c29ac020305610080c17f411a500d380008034e17b600d382208034e081200d380638034e019200d383d48034e0efa00d3807d8034e003e00d380268142200bb01cb002ec12c413ad002380058008e02060023828e8008e0bca002380768008e000e002384688008e0f7e002380208008e0a86002380008008e016e002385918008e066a002382e68008e11be002382a08008e096e0023857d8008e061e002385ed8008e098e002382618008e09820023825d8008e09720023825e8008e096a0023832c8008e0daa002381788008e03920023832e8008e1666002381758008e04c60023813f8008e14aa00238011801760882005d82588017601a6005d80388017600ba0101800c8040616ae010181f18040618de0101855f80406138201018218804060c8a010182fe8040600560101839f8040613460101806680406063a0101826d80406066206e68069c002c01a707bf0069c12c401a700b70069c001c01a708d10069c010401a705430069c000401a703350069c173401a70b230069c0c3c01a704bd0069c12dc01a706590069c1b5401a701c90069c040c01a7051d0069c295401a704410069c0c9401a704b50069c2ccc01a702630069c0bac01a702f10069c0c5401a705e50069c03b401a70b690069c237c01a705410069c123c01a700910069c2f6c01a706350069c14bc01a7052b0069c149c01a704bb0069c12e401a708150069c0d3c01a70c190069c189401a705c50069c247c01a703b50069c149401a705170069c10c401a700890069c2adc01a705290069c2c7c01a7052d0069c168c01a706450069c00ac01a700d30080c256c020301010087c27dc021f03b70087c20a4021f0af704d14034e088200d385ed8034e098e00d382618034e062600d381648034e15f200d383738034e019600d3818e82782004705430011c0004004703350011c173400470b230011c12f4004704b70011c1964004706d50011c072400470a550011c12ec004704c10011c1974004704b50011c2ccc004702630011c09fc004703250011c0bc4004703150011c179400470b690011c237c004705410011c0ccc0047048f0011c2f6c004706350011c131c004704c50011c2f4c004705f70011c1a94004700230069c1c0c01a70a650069c128c01a707b50069c0c4c01a706270069c1eec01a705070069c1c5c01a700c70069c09a401a703050069c120c01a708a10069c032c01a700d30087c1b2c021f03090087c0bdc021f0a8d0087c0434021f0af701db404360032073c8081c18d40207052f0081c14ac020705270081c12ec020704b90081c12dc020705210081c15c4020705250081c01c4020705290081c2d5c0a590023825b8008e00020023825e8008e16d2002381058008e0b2a002382e68008e16460023832c8008e0daa002380e48008e0bee002385e98008e064a0023825a8008e1666002381318008e05d6002380e28008e05e2002385ed8008e0976002381948008e0bca0023852c8008e14aa002382048008e0202002381898008e05920023857c8008e14da002384d68008e0196002380648008e0636002381348008e0fc2002383978008e101a002383998008e0e6a002385b68008e08a20023822b8008e0056002381bf8008e0046010381fc8160a0203020b0080c12f4020304b70080c1964020306d50080c2ccc020301c90080c123c020306350080c14bc0203052b0080c149c020307c30080c256c020302af0080c27dc020100ed8003803b6001600ed8468803b60f7e00ed8020803b60a8600ed8000803b6016e00ed8591803b6066a00ed82e6803b6061e00ed8260803b6097600ed825f803b6096e00ed825e803b60e1200ed80768040e0206010d808280436096a010d832c804360daa010d832e804361666010d8131809fa020b00010082c2c8c020b03350082c1734020b04b90082c12fc020b01cb0082c135c020b06d50082c2cc4020b01b70082c09c4020b04e9013f4040e0bda0103846f8040e01a2010382a08040e174a010382a18040e0002010385918040e096e0103825e8040e066a010385b48040e0b9a0103857d8040e091e010385ed8040e09860103825d8040e0972010381948040e063e010382ce8040e04f6010381538040e0552010381558040e0412010381058040e0b2a010380808040e03960103826b8040e0e3e0103836a8040e0a06010385e98040e0bee010381768040e14c6010385988040e018e010380758040e0f8e010380648040e019a010380b48040e17ae0103828e8040e0bca0103852c8040e14aa010385358040e0f52010382048040e15fa0103807d8040e154e0103800c80eba020305950080c0004020304b70080c1e340203048f0080c2f6c020304b90080c12f4020304b50080c1964020306d50080c1b34020302f10080c2ccc0203095b0080c1e44020306af0080c0864020305a50080c0c44020304a90080c12c402030bd30080c2f5c020300c70080c1474020300cb0080c179402030a590080c2954020306850080c1f84020303c70080c042c0799) (ReplayFast.packedGroup 3 0xdd82e58037614aa00dd838180376088200dd8251803760f6a00dd83dd8037613d200dd82838037613f600dd82418037604d200dd836580376120a00dd817b8037601ba010183738040609e6010181988040605960101811680406018e01018079804060ce60101806580406157e010183978040600e20101801680ec201bb000b006ec02dc01bb07bf006ec001c01bb08d1006ec010401bb0543006ec000401bb0335006ec173401bb0b23006ec0c3c01bb04bd006ec12dc01bb0103006ec147401bb00d3006ec196401bb06d5006ec2ccc01bb0b69006ec03b401bb0023006ec0a7c01bb01c9006ec1c0c01bb04a3006ec1eec01bb0483006ec12d401bb09e9006ec09a401bb06cb006ec0bdc01bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2380768008e000e002384688008e0f7e002380208008e0a86002380008008e016e002385918008e096e002381878008e097a0023819a8008e16d2002382e68008e11be002382a08008e091e002385ed8008e098e002382618008e0bca002380698008e096a0023832c8008e004600dd836a80376063e00dd814f8037605e200dd80e4803761666) (ReplayFast.packedGroup 0 0x8e0016002380818008e0a3a))))
def a11 : List (Nat × Nat) := [(17,0x1e60c00570278082031), (46,0xfd06682b4152091), (118,0x1fc0f306002b8082031), (129,0xbf20f307802b8082031), (130,0x38a0f3077037819e0cd05802b4152091), (134,0x9701b809e03e01780a804c01f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f0076c206c01db03d30076c2fdc01db06350076c2fcc01db09df0076c14bc01db052b0076c017c01db092f0076c14a401db052d0076c2f6c01db04c70076c131401db04bb0076c12e401db00d30076c164401db02a50076c0afc01db02570076c097401db0a7f0076c1bac01db08130076c0efc01db03d50076c0cc401db042d0076c11b401db09990076c207401db0abd0076c157c01db015b03c44034e103600d381e98034e17ee00d3831a8034e17e600d384ef8034e141200d382a08034e0a5200d382968034e17b600d381ec8034e011600d380cd8034e011e00d385cf8034e094600d380c78034e11b2035c802fc0f4c00bf03b3002fc000400bf04b7002fc12f400bf00d3002fc0f5c00bf00ed002fc0cd400bf0543002fc2da400bf01fd002fc07e400bf035d002fc0dac00bf0409002fc03c400bf0591002fc0f6400bf008b002f403c6089200f18204803c6103600f185fb803c60c6a00f185f9803c60a8600f18263803c6098a00f18189803c603ea00f1802f803c6057e00f18375803c6066200f1816a803c6154a03d4802fc18d400bf081b002fc2fcc00bf0541002fc14a400bf052d002fc174400bf0853002fc0f6400bf008f002fc017c01e304a502a2403b601a600ed81eb803b6000200ed82f3803b607a600ed840d803b60a5200ed8296803b60ba200ed8429803b60c6a00ed8297803b60a5600ed82b4803b60a4200ed85ed803b6099200ed8263803b6097600ed825b803b6097a00ed829d803b60a7e00ed861a803b6138e00ed853b803b6117200ed844c803b6074200ed85fd803b60f6200ed81ea803b60a6e00ed858b803b6149600ed82c8803b6049a00ed82ae803b60fea00ed8243803b6158e00ed82a8803b6051a00ed8514803b60daa00ed82c6803b6037e00ed842a81bc201a703d30069c0ecc01a700d30076c14ec01db0a770076c1ec401db03b30076c0f4c01db00d30076c14fc01db06930076c0c7401db053b0076c29dc01db0bfb0076c131401db00710076c0f5401db05390076c10b401db06350076c14bc01db052b0076c15a401db05210076c271c01db0c350076c000401db05e70076c2f6c01db04c90076c131c01db0b170076c292c01db024d0076c1fd401db04870076c037401db0b6b0076c07e401db035d0076c241c01db0b710076c1c4401db00f90076c0c6401db02f90076c0bdc01db04cd0076c04940e6500dd829f803760d2600dd800080376097600dd825b803760f5a00dd836d80376057a00dd8146803760dfa00dd836a80376037e06088069c131401a700710069c0f5401a700010069c12dc01a704bd0069c0cd401a705430069c2da401a700550069c07f401a701f90069c0f6401a7035d0069c0dac01a70409002f401c6094a0071815981f3200bf081b002fc2fdc00bf0635002fc2fcc00bf09ff002fc150400bf0351002fc0e0400bf052f002fc14ac00bf0569002fc148400bf051d002fc294400bf0517002fc2c7c00bf0001002fc2f6c00bf04c9002fc131400bf00f9002fc067c00bf0435002fc1d8400bf085d002fc049400bf018f002fc0be400bf09dd002fc2dfc00bf0509002fc0efc00bf04a1002fc084c1585002380058008e07660023840d8008e000e002381878008e0002002380488008e0c6a002382978008e0a56002382648008e098e002382618008e09720023825b8008e097a002384988008e00e6002380338008e00be002384978008e0742002382f38008e091e002380208008e066a002382a18008e0a82002385038008e0b9a002385b48008e0402002380fe8008e03f2002381e98008e06ba002383c68008e06d6002385fb8008e004600718258801c600ba0071824f801c607a20071825a801c60cb2007182e5801c6094a00718083801c60daa00718373801c609e600718372801c6038a00718198801c6064600718030801c6145600718190801c6029e073a8011c0dac004704090011c206c004703d30011c2fdc004705430011c0004004703350011c1734004706350011c150400470a070011c27fc0047048f0011c0d44004703810011c14bc0047052b0011c15a4004705210011c147400470a510011c145c00470b1f0011c14a40047052d0011c1744004708530011c2f6c004704bb0011c12dc004704bd0011c0f5c0047058d0011c06b4004704490011c0424004707870011c2a9400470a350011c0bc4004705450011c0bf4004704010011c1b54004704a50011c1524004706590011c1694004702710011c1bec0047022b03774002e000e000b81878002e0002000b82638002e098a000b825b8002e097a000b80058008e11a2002383df8008e0082002381998008e066a002382a18008e11be0023805b8008e0b9a002385b48008e1646002380768008e02060023828e8008e004600718543801c6054a00718100801c603fa007180fc801c614b20071852a801c6081200718220801c601a6007185e9801c614ca00718189801c615f200718065801c60192007180388037601ba00f180e5803c609ae00f1836a803c60a0600f1817682de201bb0441006ec2f6c01bb04b7006ec12f401bb0659006ec1b5401bb02f1006ec2a3401bb0863006ec042407b5007181ee801c600e203b68069c110401a704090069c000401a704b70069c12f401a70b690069c07e401a701fd0069c1e3401a704b90069c080401a706e50069c0a9401a70b230069c173401a7048f0069c0c1c01a70bdb0069c132401a704c70069c130c01a704c10069c12ec01a703290069c12c401a7005d0069c127c01a7060d0069c12d401a706590069c172c01a703150069c1b5401a706e70069c13cc01a702f10069c197401a70b330069c071401a703310069c08b401a702eb0069c098c01a700610069c09fc01a702190069c0b2401a707750069c0be401a701ef0069c093401a709f90069c031c01a700cb0069c032401a708030069c2a3401a70c450069c1cc401a707330069c114401a704570069c0fe401a7076d0069c160401a700f10069c03bc07bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10078c12dc01e304bd0078c246c01e30b9b0078c0b8c01e306690078c0e8401e300650078c24bc01e305e70078c0a5401e302010078c1b1401e306c90078c1a7401e306590078c0cd401e3053f0078c271c01e30a770483403b6004600ed8005803b6076600ed8003803b6061e00ed8000803b60c6a00ed8297803b60a5600ed8262803b6097200ed825b803b6097a00ed802f803b6125e00ed8032803b6074200ed8247803b6186a00ed819a803b60a8600ed832f803b601da00f181eb803c600e200f18258803c6057200f1803c803c60d4200f1834f803c604ea00f18243803c6096a00f18493803c6056a00f183728018201db00010076c12f401db0c350076c150c01db04b70076c0cd401db) (ReplayFast.packedGroup 2 0x107817c8041e07b20107831a8041e0a5e010782958041e0ad20107823f8041e0f62010782418041e147e0bba8081c0004020704b70081c12f40207020105b44040617b60101853b8040611320101829b804060d320bca8078c03b401e300230078c18d401e3052f0078c14ac01e3000b0078c15a401e305210078c0ecc01e300070078c0c3c01e3))))
def a12 : List (Nat × Nat) := [(5,0xf306002b8082031), (17,0x1e60f006002b813e031), (47,0x1e60f107003001600ae054827c122040), (56,0xfd07c83d81e20a9), (105,0x38a0fe07983c41c00c005702a40fa040), (110,0xe203f41e60f107003281600a904e024411c08c), (118,0x1e60e006002b813e031), (120,0x1fa0f306002b813e031), (128,0x3b587101e60f107082b813e07d), (129,0x79838419e0c505802a413e091), (131,0x1fc0fc079830017c0ae05682a413e09704381900bc050027810002200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b81878006e0c6a001b825d8006e0972001b825b8006e05ea001b85f48006e003600658032801ce00e600a982a0802a6141200a984ef802a613fe00a981d0802a616ae00a98500802a617c600a98087802a607ae00a980548048602420127834c8049e07b2012782f48049e018a01278093804ae14a6012b85cf804ae032e03d48093c0d44024f03810093c18d4024f052f0093c14ac024f05690093c1484024f051d0093c2944024f05170093c2c7c024f081b0093c14a4024f052d0093c2f6c024f04bb0093c12e4024f04b70093c0614024f018d0093c1d04024f073f0093c2f84024f035d0093c2f64024f09270093c0dac024f05030093c00bc024f08570093c20740abd0121835b8048617b207048087c206c021f06350087c277c021f05410087c0cd4021f03750087c1884021f05290087c14b4021f04c50087c01c4021f00550087c12c4021f06690087c0f54021f03d90087c0074021f03310087c17a4021f00c50087c0f4c021f0bf50087c03b4021f0b7f01df402a6103600a9831a802a60a8200a98500802a6000200a9825e802a60c4200a9825b802a6066a00a9832f802a6074200a984ff802a613be00a981ba802a60a5200a98296802a60ba200a98429802a6076600a985ed802a607ae00a980548043e0a6e010f80348043e057e010f81e98043e1052010f85fa8043e14fe010f81df8043e07aa010f80608043e08da010f80d48043e020e010f807f8043e01e2010f82688043e0252073e8083c10b4020f0bdb0083c12ec020f04b90083c12dc020f081d0083c2af4020f055f0083c056c0f1100f1817e803c606a200f181c0803c60c6a00f18297803c60a5600f182b4803c60a4200f1828e803c614a200f1828b803c6163e00f18000803c617b600f18264803c6098e00f184cc803c6006a00f18409803c60a9200f18254803c6044202488076c18d401db09df0076c12dc01db05290076c14b401db08290076c2f6c01db01850076c063c01db073f0076c29a401db04d10076c115c18bd00a981eb802a6103600a98294802a60a5a00a982e8802a60a8200a981d9802a60c6a00a98504802a617c600a98500802a6074200a984ff802a613be00a981ba802a606a200a981c0802a60a5e00a98295802a60ad200a98290802a60a3a00a98528802a60a2e00a9858f802a617b600a9825d802a6097200a9825b802a6065e00a982f4802a6018a00a98069802a614a600a981ea802a6032e00a985cf802a6030a00a980c6802a60e8200a9839f802a617c200a981ae802a6172a00a98493802a606d600a98281802a6005e00a9842b802a6103a055e8011c002c0047081b0011c14a40047052d0011c1744004708530011c0ecc004700070011c0c3c004700010011c18d40047052f0011c14ac004700230054c03b4015300f10054c0f5c015301010054c0cd4015305430054c150401530a090054c277c01530b2d0054c1a64015302a10054c0f64015301030054c24bc015300650054c294c015303a10054c0f54015301070054c065c015303130054c2e7c015301830054c0604015301890054c064c0153010f0054c04840153041f0054c105c0153042d0054c0efc015302510054c2b74015308130054c0bf40153016f0054404860626012180cb8048608da0121840d804860a5201218296804860ba2012182a0804860c6a012185048048617c601218000804860a8601218596804860a5e012182958048606520121825e804860242012781ae8049e17b2012784938049e06d6012782818049e08920127849a8049e0fae012781df8049e02a2012781288049e15ba012784268049e10260127817e82a62024301970090c11b4024303350090c0ccc024306350090c14bc0243052b0090c15a4024305210090c1474024300010090c2f6c024304b70090c12f4024301210093c0c54024f0b0b0093c12d4024f04090093c1e7c14a90121818980486091e012182a08048610360121831a8048613be01218294804860a5a012182f4804860002012182a180486165a01218297804860a56012182b4804860a420121828e804860a060121844080486056a012184a18048613720121852a804861026012184a28048603ca0121858b8048616520121835980486090606fe8087c11b4021f03330087c206c021f0bdb0087c18d4021f01fb0087c07fc021f036b0087c0d74021f04090087c10d4021f09430087c2c2c11010107840d8041e0a52010782968041e0ba2010784298041e07ae010780808041e0a860107834c8041e0c6a010782978041e0a560107819a8041e0206010784978041e14a6010781ea8041e0a82010785008041e13be010781ec8041e0bd2010781a88041e0702010782b48041e0a420107828e8041e14a20107828b8041e163e010781d98041e13fe010784dd8041e0542010780008041e165a010785048041e17b6010783f58041e021e010780fd8041e03fe010781b58041e06ba010782248041e08120107821a8041e02420107858b8041e0a92010783d88041e020e012781df8049e0e3a012785bf8049e05fa012780c1820ba024301fb0090c0dac024301ff0090c0d74024304090090c15040243081b0090c18d4024309df0090c14a40243052d0090c17a4024305d10090c0ecc02430a090090c2f8c024300010090c150c02430b2d0090c0d44024303810090c14bc0243052b0090c15a4024305210090c147402430a510090c145c02430b1f0090c0bbc024308830090c0484024f071d0093c03ac024f02fd0093c078c024f0b8d04094048617b60121831a804860a5e012182958048605f2012180f7804860e620121831b804860302012184338204a021f03d70087c294c021f03d50087c11b4021f048f0087c0f64021f081b0087c14a4021f052d0087c1744021f03b30087c2f8c021f00010087c18d4021f052f0087c14ac021f06b50087c1ac4021f01070087c2c5c021f0a4b0087c1214021f048b0087c204c021f06f90087c10f4021f08670087c05bc021f03230087c06540ed1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6210054c0194015303b30054c0dd4015305410054c00640153081b0054c18d4015309ff0054c277c015303350054c14a40153052d0054c1744015308530054c12dc015300690054c0154015303d30054c20a401530bf50054c0f5c01530bf30054c0efc015300c10054c01cc015305450054c0b54109d007381e9801ce103600738294801ce0a5a007385ed801ce08da00738083801ce01fe00738078801ce09a20073809481cfa00cb081b0032c14a400cb052d0032c174400cb08530032c0cc400cb084f0032c19a400cb03d50032c0f5c00cb01a90032c065c00cb03d30032c1a640a6d001b80058006e0046001b81ba8006e0c42001b840d8006e0a52001b82968006e0ba2001b81d98006e000e) (ReplayFast.packedGroup 2 0xd381d98034e07b200d380628034e0a8200d3840d8034e0c6a00d384ef8034e0a5200d382968034e0bd200d3800c8034e13fe00d385048034e06a200d381c08034e0a5e00d382958034e0ad200d382908034e0a3a00d385288034e0a2e00d3858f8034e17b600d38069803c6173e00f18105803c6030a00f181ae803c60e8200f185f081cfa0153))))
def a13 : List (Nat × Nat) := [(13,0xf306002b8062011), (17,0xf306002b813e031), (50,0x7983c419e0c005682a4102040), (57,0x7983801800ad04001f40f205e02a014008003e01b807c01c004), (84,0x7141fe0f307883001600ae05682a413c040), (105,0x1c507f03cc1e20c005702a414209104001f408001f), (118,0x65d0e285fc1e60e004001e40c205002780f803e00e), (131,0x35783cc1c008003c81d00c205e02d01500a0037), (135,0x1c507e83cc1e20c005802b415209e028010005e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1381ba8004e0a820013863f8004e12320013831a8004e0a5e001382958004e0ad2001382908004e0a3a001385288004e0a2e0013858f8004e00020013840d8004e13fe001382d18004e1412001383008004e023e001384ef8004e000e001383108004e1636001385ed8004e0186001385808004e137a001384098004e030a001385fe8004e0e82001381088004e004a05088005c0dd4001705410005c047c001700010005c12f4001706210005c12dc001703350005c197c0017081b0005c2f6c001706350005c1314001700710005c2aec001703d50005c0ad4001705030005c12d40017004f0005c246c001703d30005c2fd400170bf30005c03d4001703bf0005c1d84001700c30005c05540017018f03a34001e17b60007831a8001e0a5e000782958001e000e000b80058004e0ad20013840d8004e0766001381c08004e0a42001382948004e0a3a001382968004e14a2001382e88004e10a6001380118004e0c42001381ba8004e0036001384978004e003e0013829c8004e0a760013829e8004e0a7e001384e38004e11720013820a8004e17ea001383158004e0076001381ea8004e0d32001381438004e1862001381d08004e07b2001381b58004e139e0013844c8004e02aa001380168004e07ae001383498004e12360013818e8004e07a200138009800e601d2003984cf800e606ba0039810582e42003f000b000fc18d4003f052f000fc14ac003f001b000fc24bc003f0023000fc0dd4003f0621000fc206c003f0529000fc14b4003f05d1000fc214c003f03b3000fc001c003f030f000fc0004003f04bb000fc12e4003f04b7000fc12f4003f0335000fc1504003f09df000fc27fc003f0b69000fc0384003f001f001cc0e8400730067001cc014400730b57001cc00e4017b0813005ec02f4018300190060c0f5c018300d30060c0304018b03310062c213c0a89001981d0800660c420019831a800660a5e00198295800660ad200198290800660a3a0019825680066003200c582e780316088a00c5838c8031614aa00c5810482fd2018303d90060c065c01a5001981ba800660766001981ec80066018a001981d080066003200c183108030606a200c181c0803060c6a00c18297803060a5600c182b4803060a4200c1828e8030614a200c1828b80306163e00c185ed80306095a00c18349803060b9e00c1818e803060e3200c185fa80306123600c185cd80306041600c181e88030606d600c181ae8030600260ae0805ec206c017b0529005ec14b4017b0375005ec1504017b0635005ec277c017b00e1005ec0064017b0335005ec1884017b0bdb005ec0154017b0699005ec0f5c017b03d3005ec2fd4017b0447005ec2fcc017b03bf005ec0304017b00a9005ec0f54017b01a9005ec0194017b0ac70440402a605aa084e8032c2f6c00cb046d0032c03d400cb01070032c139400cb07610032c03fc00cb04590032c05f40ecd0039840d800e60a5200398296800e606ea003982a0800e60c6a003984ef800e601c2003981d9800e600320039825b800e600020039825e800e60c420039819a800e616d2003982e6800e61646003985ed800e60ce20039805e800e608720039801c8019600ca00a9802a802a60d3200a981eb802a607a600a985fa802a617e600a981df802a60e2e00a982c9802a6066200a9816a802a607aa00a98236802a613320106801cc2f6c007304b7001cc12f4007303d1001cc1964007306d5001cc07340073036b001cc23dc0073002d001cc00e4015300ad0054c1f7c0153041b00554019607b2006581d980196017a0065840d801960a5200658296801960a820065831a8019613be00658070801960ba2006585048019617c60065800c80196098a006580278019601a6006581eb8019600e20065848d8019607aa006581e980196176a006585f9803b2009f03310027c213c009f03d50027c065c009f019f0027c0f5c009f091b01e94007e0016001f840d8007e0a52001f82968007e0046001f81ba8007e0a82001f831a8007e13be001f80708007e0c42001f80008007e0a5e001f82958007e0036001f84978007e066a001f82e68007e13fe001f85918007e0766001f80038007e061e001f80488007e00ca001f84988007e0c56001f84098007e009e001f800f802a600ba00a981ec802a6015200f180cc80f5a01c304bb0070c12e401c304b70070c045401c3011b0070c20740abd001f805e8007e0a82001f800c8007e1036001f831a8007e13fe001f819a8007e06a2001f81c08007e0a5e001f82958007e0ad2001f82908007e0a3a001f85288007e0a2e001f858f8007e0a52001f82968007e0ba2001f84298007e0002001f85ed8007e098a001f82618007e009e001f818b8007e0396001f84408007e0daa001f81768007e036e001f80de8007e0a12001f81ae8007e003e00e184c780386063600e1807b8038601f600e181e9803860a8a00e182528038605ae06ec8054c0dd4015303b30054c02f4015300650054c206c015305290054c14b4015305d10054c1504015306350054c282401530be30054c0064015304b70054c0004015304bd0054c1884015303350054c2da4015305cd0054c27fc015309df0054c2c8c0153052f0054c14ac015305690054c14840153051d0054c2f6c015304c10054c12fc015303d90054c1c24015305e90054c013c0153005d0054c0414015303d70054c167401530a050054c082414a9004f805e8013e0032004f81a88013e0702004f831a8013e0a5e004f82958013e0ad2004f82908013e0a3a004f85288013e0a2e004f858f8013e0002004f85ed8013e096e004f825e8013e07a2004f832c8013e0daa004f81788013e0392004f80e28013e06d6004f82a48013e11ee004f80168013e01c2004f802781f4a00cb03b30032c0dd400cb05410032c006400cb04b70032c000400cb04bd0032c188400cb03350032c2da400cb081b0032c18d400cb00650054c02a401e300d30078c0f5c01e304b10078c043c01e3001d0078c2fcc07a5) (ReplayFast.packedGroup 3 0xb81878002e0002000b825b8002e097a000b83108002e06ea000b858d8002e0586000b85a38002e066a000b82a08002e1412000b832f8002e0c02000b80058004e07ae001380098006e0a8a001b82528006e10d2001b84258006e07a6001b80618006e17e6008e8009c0dd4002705410009c31fc002705d10009c2464002706350009c14bc0027052b0009c15a4002705210009c147400270a510009c145c00270b1f0009c00040027081b0009c27fc002705a30009c214c002705370009c047c002709df0009c2824002700070009c2f6c002701970009c004c003703bf000dc188c003704a1000dc0c4c003704ef000dc2e7c003702f9000dc06140e81001382e88004e10a60013829b8004e032e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81b0009c18d40027052f0009c14ac002704c50009c130c002704b90009c1294002708690009c294c00270b7b0009c167c002703d30009c24bc00270bf30009c2da40027008f0009c07f4002703130009c1b8400270b210009c135c0c75000b840d8002e0c6a000b82978002e0a56000b82b48002e060e000b82e88002e10a6000b829b8002e000e) (ReplayFast.packedGroup 1 0x2703d70009c150c002702c30009c0004002704bd0009c12dc002703350009c197c002705410009c2cdc0027))))
def a14 : List (Nat × Nat) := [(3,0x79830015c031), (5,0x6af07f03cc1e20c00548278080031), (9,0xe283f81f80f907983c41800b005782a413e040), (12,0x3f81fa0f307883001760ae056028413c09102f013c080004), (39,0x7983c419a0c005482040fe040), (50,0x35783cc1c008003e81e40c205e02a014009203e01e00dc03e00e), (84,0xff07c83cc1e20a9), (112,0xd5e0f302f815009e01f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x853008ac14dc022b01a1008ac17a4022b0601008ac1484022b0bdb008ac18d4022b052f008ac14ac022b0527008ac110c022b0c63008ac159c022b0b59008ac093c022b0313008ac15cc022b015504f2401d60c6a00758297801d60a5600758293801d60a4600758547801d606760075803a80cf2021f000b0087c1744021f08530087c14dc021f00070087c0c3c021f0bdb0087c18d4021f052f0087c14ac021f05270087c148c021f00c50087c14d4021f08990087c0cd4021f05430087c135c021f00bd0087c0aec021f00f70087c01dc021f0a8f0087c0cec021f0075019e403de057600f7813b803de058600f78000803de163600f7825e803de096e00f7832f803de098200f78395803de0daa00f780e0803de0cd600f7823b803de090200f784a3803de0d1e06d0803bc18d400ef052f003bc14ac00ef0391003bc0e8400ef00770497403c60c6a00f18297803c60a5600f1846f803c614a6092e805ec150c017b02c3005ec0004017b04bd005ec12dc017b0335005ec197c017b059f005e40316000200c585ed80316097600c5825c80316123600c58069803160a7600c5829e803160a7e00c5854a803160d2600c58062803c6053a00f1858b803c6042a00f185f2803c601da00f18321803c60c7200f1859b803c603aa00f18324803c6048e06d28076c0b0c16e900d3815b8034e11ba00d3816e802f2018b02b70062c131c018b04ad0062c1e84018b02dd0062c02f4018b0a950062c2714018b066d0062c078c018b02c30309402f6000200bd825b802f6097a00bd819a802f60a8600bd826b802f60cbe00bd82f7827ba001705d10005c214c001705370005c001c0017030f0005c000400170bdb0005c12e4001704bf0005c12dc001704bd0005c002c017b0013005ec1514017b0431005ec0684017b00bd0062c184c018b0b1b0062c0b0c018b0b470062c0144018b03350062c1504018b03130062c197c018b00c50069c19c401a704eb0069c089401a702110069c2c5c01a700d90069c036c01a704d70069c09c401a700d30076c13a401db018b0076c09fc01db00c70076c167401db091b045f4036e000200db825e8036e096e00db858d8036e058600db85a38036e066a00db832f8036e096a00db815a8036e157600db831d827ba01b3048f006cc12a401b305db04df4034e000200d3858b8034e097a00d383098034e096e00d3819a8034e0cbe00d381998034e0ba200d384298034e0a6e00d3825c8034e097e00d3826b8034e04e200d382818034e09d200d3806c8034e01b600d3813f8034e173e00d382ce8034e123605348062c0004018b04bd0062c1744018b08530062c14dc018b00bd0062c184c018b04b70062c2c6c018b02c30062c2d1c018b03350062c197c018b00130062c1514018b00510062c0c4c018b05410062c0ccc018b01a10062c10c4018b0bdb0062c12ec018b04b90062c1c4c018b067b0062c1284018b06550062c13bc018b06cf0062c0be4018b02b50062c140c018b04b50062c0364018b00db0062c17a4018b06010062c0304018b00cd0062c062c018b0c690062c1d14018b07470062c0dcc018b01530062c1364018b055f0062c1164103900c185ed80306018e00c1858980306088600c18220803060bc600c183e280da2017b05d1005ec214c017b0013005ec1514017b01a1005ec10c4017b0001005ec2f6c017b0635005ec12dc017b04bd005ec2cdc017b001b005ec0cd4017b0543005ec1504017b065f005ec0b0c017b0051005ec0c4c017b0253005ec0964017b0067005ec031c017b0b13005ec1104017b05e3005ec2f54017b0819005ec0da4017b0abb005ec1e7c017b02b505084019e0666006780d08019e0862006780c58019e00ce00bd80aa800e200cf05d10033c05a400cf018b0033c2b6400cf08010033c180400cf05e905de401460a82005182a1801460666005180d0801460862005182e8801460002005183288014616ea005185908014604220051810780146162e00518111801460bc6005180118014602d2005180c5801460072005180598014602aa0051856c80146100200518300801460bd20bbc801cc068400730635001cc205c007303bd001cc149400730a09001cc277c18d1002385ed8008e0b1e0023858980ef200370001000dc2cdc0037053b000dc14fc00370a77000dc1ec40037020f000dc194c162d001385ed8004e098a001382528004e11be001381598004e109e001383e68004e11720013844c8004e1502034a8005c1744001708530005c14dc001700070005c0c3c00170bdb0005c13140017000b0009c006c002705450009c1294002702b30009c1f34002703d70009c004c1131001b800f8006e0002001b80118006e00360039833d800e60f620039810782cd200370023000dc007c0037042d000dc000400370b37000dc206c003705d1000dc214c00370537000dc18d40037052f000dc14ac003704b7000dc12f40037053b000dc0cd400370543000dc150400370a09000dc277c0037065f000dc0b0c00370601000dc17a400370651000dc2dd40037001b001cc0c1400730211001cc2aec00730b17001cc0ad400730223001cc12d400730813001cc246c00730bb301e94008e1036002382e88008e10a60023829b8008e0002002385ed8008e0c6a0023825b8008e097a002381898008e14ee002381298008e04b20023819a8008e0a86002382a08008e1412002384ef8008e0cbe002381618008e0c02002382f48008e00360023855d8008e056a002382818008e096a002380278008e1236002385de8008e07a6002380c78008e01ea0a68800fc0efc003f025903114006e0a86001b81618006e0a82001b80008006e166e001b840d8006e0c6a001b82978006e0a56001b81eb8006e0026001b81ea8006e0036001f81298007e04b2001f84098007e177203be800dc065c00370541000dc150c0037081b000dc000400370635000dc14bc0037052b000dc188c00370651000dc2dd400370b01000dc084400370813000dc088c162d) (ReplayFast.packedGroup 3 0xa5b0071c0d0c01c7042f0071c147401c700450071c150c01c706410071c190c01c7053f0071c226401c70adf0071c2edc01c7060f0071c14d401c701df0071c00740db500458290801160a4a004582e88011610a60045829b801160002004585ed801160c6a00458297801160a56004582608011609760045825b80116097a0045858d8011605860045842d80116066a004582a08011611be004583328011613be00458508801160cbe004582a2801160bd2004580d080116022a0045829a8011609620045803c8011615760045800e80116063a004581328011617320045807180116008a011b82688046e0b12011b80978046e04fe011b85898046e0b3a011b82b38046e04a60b58808ac1744022b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70071c0c3c01c700010071c01d401c700e3008ac0204022b0821008ac0e4c022b0115008dc2c6c02370045008dc216c02370431008dc237c0a8901158263804560a8601158320804560c860115829f80456180e0115856f8045603be006a8071c174401c708530071c14dc01c703270071c2f6c01c704c70071c12ec01c704b70071c0cec01c7) (ReplayFast.packedGroup 0 0x1c7010f0071c002c01c705d10071c214c01c7))))
def a15 : List (Nat × Nat) := [(5,0x1abc1fc0f30788300152031), (9,0x3e41e60f106002a40fe041), (13,0x3880f305802bc15209f), (15,0x3cc1800af054827c080036), (17,0x2800f306002e816c08003f8104078038), (28,0x1abc38a17e07982e816c07f03c813c082036), (34,0xd5e5f907f03cc1e20cf06603001600af0568134082038), (40,0x6af0e283cc1dc0c005f02c015e0a904701fc0f2041), (51,0x1abc38a14107982e816c07f03c813c08203e), (58,0x1e60ac0540240082031), (59,0x3cc1800ac0540240080031), (94,0x1c507983c41d80cd06002c015e0a8), (96,0x1dac2800f3066830017408003f810407c038), (98,0xfe07e83cc1e20cd06002c015e0a8), (105,0x1c507e83cc1e20cd06002c015e0a8), (108,0x7982ec1600ad05502a411603a), (109,0x7983c419e0cc05802bc1580a9), (113,0x35783f81e60f10600240082031), (118,0x3c419e0be05802bc14c084), (120,0x7141fc0fc07c83cc180090), (123,0x3cc1e20ed06783341900c505802bc150091), (135,0x1abc1fc0f30788334180031)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d50004c14d4001305f70004c2954001302f10004c197400130b330004c042c001302630004c09fc001300090005c0c4c001701f50005c031c0017059d0005c1794001700cb0005c082c001707e1052c4002605860009829280026061a000980768002610be0009810a800260c2208168002c001c000b0bdb0002c131c000b05d10002c214c000b05370002c002c000b010f0002c0114000b00e30002c0014001305430004c1904001306430004c14fc001308990004c2b7c001303d70004c077c00d5000582e88001610a60005829b8001600160005808780016008a000580718001618fe0005848c800160c6a00058297800160a56000582b4800160a420005828e8001614a20005828b80016163e000581e8800161036000581c880016000e00058187800160002000585ed80016097e0005825b80016097a0005858d8001605860005842d80016066a000582a0800161412000584ef8001613fe00058508800160cbe00058300800160bd20005801580016125e000580028002614fe000985008002610ca000982a280026013600098189800260256000980988002602fe000983a48002610ee00098004804ce05d6013382a4804ce043e01338368804ce042e07988098c18d40263052f0098c14ac02630bb50098c1d1c026308130098c055402630b3901df404ae0662012b80cb804ae0cd203d6804dc206c01370635004dc000401370b1b004dc216c013709ff004dc150401370865004dc2804013702c3004dc2f6c0137052f004dc14ac013700ed004dc19440137021d004dc087c01370813004dc2c5c01370549004dc120401370215004dc0024013703bf004dc1d240137009b05d5400ae0002002b825e800ae096e002b858d800ae10b6002b819a800ae0cbe002b831a800ae1036002b8508800ae13fe002b84ef800ae1412002b82a0800ae0586002b863f800ae0ba2002b848c800ae0a5e002b8295800ae0ad2002b8290800ae0a3a002b8528800ae0a2e002b858f800ae07a2002b8429800ae0a6e002b8260800ae0976002b825f800ae0236002b8481800ae0a6a002b8093800ae0daa002b8178800ae0392002b832e800ae1666002b80e2800ae06d6002b8131800ae0a92002b8085800ae04fe002b8095800ae0562002b82a2800ae032e002b8015804c601da01318328804c6042a0131810e804c6077e013183088204a0057081b0015c18d4005709df0015c2824005705410015c1744005708530015c14dc00570bdb0015c0c4c005701f50015c2e7c005703750015c060c0057002b04f0404ae0892012b8178804ae0002012b825e804ae096e012b858d804ae10b6012b819a804ae0cbe012b8161804ae0ba2012b8429804ae0a6e012b85ed804ae0d76012b84f7804ae0662012b8191804ae045a012b8273804ae144a012b818982e7a024f02c30093c2d4c024f01b90093c087c024f06d10093c139c024f021703cc4038e103600e380038038e061e00e380008038e0c6a00e3825e8038e0f2a00e3803b8038e163200e380718049e0586012781458049e168e0127819a8049e14220127808a8049e04da0127855d8049e0c7609ee808ac0a2c022b02c3008ac0004022b0b19008ac12fc022b06d5008ac1b24022b01cd008ac1a74022b0477008ac121c022b06d1008ac139c022b021703cc4038e000200e3858c8038e0c6a00e382978038e0a5600e382b48038e0a4200e385ed8038e099200e382618038e097600e3825b8038e0a8600e383208038e0c8600e3829f8038e113200e386128038e12a200e384e38038e07ae00e3824f8038e0d2600e382cc8038e0db600e380fe82f1a008b010f0022c002c008b05d10022c214c008b05370022c001c008b030f0022c0004008b0bdb0022c12ec008b04b70022c038c008b0b190022c0114022b0a37008ac1484022b0525008ac02d4022b0543008ac1904022b0643008ac14fc022b0899008ac2544022b0535008ac1a4c022b06db008ac0804178d00b58000802d6163200b5831a802d6097e00b58161802d6051600b585a3802d6066a00b5846f802d6142200b5805a80456157601158136804560daa0115836480456039a0115834e8045608ee01158243804560da20115827380456042e0798805ac0004016b0b19005ac0b0c016b0b47005ac0cd4016b028b005ac18ec016b09ef005ac1ff4016b026d005ac0994016b070d005ac1b54016b06c9005ac0824016b02ab005ac1a74016b0489013f4011600020045858c801160ba20045842980116096e0045825e8011616920045819a801160a860045846f801160cbe0045825a801160586004582a28011612060045821880116022a00458022802d60a3a00b5808d802d6024200b5852a802d60ba200b58429802d6169200b5846f802d60a8a00b5829a802d608da00b58221802d60a6e00b580d0802d6086200b58000802d6097a00b582a1802d6096e00b5819a802d60cbe00b5858c802d6120600b582a0802d6066600b585ed802d6024e00b58100802d60bca00b5805a804ae023e012b8063804ae02d2012b80bd804ae0316012b84f1804ae10a2012b809a804ae1446012b850d818c2024f05d10093c214c024f0b490093c237c024f05450093c14d4024f046d0093c110c024f05370093c0684024f04310093c150c024f02c30093c0004024f04bd0093c12dc024f03350093c197c024f0b190093c2f6c024f0b990093c1c34024f01090093c1ff4024f06bb0093c0c8c024f026d0093c1704024f06d50093c05ec024f022d0093c031c024f03130273404861692012182a18048605860121819a804860412012180e4804860e1a012185188048604da06ba808dc12f4023704b7008dc0004023704b5008dc12ec023704b1008dc01e402370abb008dc0074023706db008dc09b4023701c9036a401160ba2004584298011611be004582a28011608620045825e80116096e0045800080116066a0045825a80116062a004582a1801160c6a0045829080116008a011b844081492022b0821008ac01140725) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb82a08002e156e000b80d08002e0cbe000b825a8002e1636000b81618002e107a000b815a8002e124e000b85908002e102e000b855d8002e14b2000b81898002e0a6a000b85178002e0886000b840c8002e14fa000b82c78002e1812000b82f28002e019a000b85b78002e023e000b83018255a001300050004c20940013052d0004c14a4001305250004c14840013051d0004c206c001300070004c0c3c001300010004c2f6c001304c10004c12ec001304bf0004c12dc001304bd0004c20840013042f0004c020400130a5b0004c2c6400130b490004c0cd4001305430004c1504001308df0004c197c001304b50004c0b0c001305450004c240c001301270004c046c001301a10004c04840013) (ReplayFast.packedGroup 2 0x98002800260a5a00098294800260a4a00098290800260a3a0009840d80026000e0009818680026061e000980008002617b60009831a800260a5e00098295800260a4e00098291800260a3e0009825b80026097a00098412800260012000b80098002e091e000b861a8002e0a8a000b819a8002e0a86))))
def a16 : List (Nat × Nat) := [(2,0xd5e0fe07983c4180031), (4,0x76b07f03cc1e20cc06002b40fe031), (90,0x65d07f03cc1e20cf06603001600af05602a0122041), (138,0x1e60f106783301600af05602a0122088), (141,0x3f41e60f107703401980c505802b412208e), (144,0xfe07e03e01e20d006483001600af056828413a091), (147,0x3c41cc0cf06482c015e0ad054024411c089)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b852c8026e0b2a009b852a8026e018e009b82048026e0192009b85538026e0efa009b840b8026e05f2009b82508026e041e0ac28040c000401030b190040c008c010302c30040c2d1c010303350040c135c01030b270040c0a2c010304b90040c12fc010302730040c09dc010306550040c1b54010301b70040c13a40103027f0040c07d40103059d0040c1c4c010302ab0040c251c0103021b0333400ae0002002b858c800ae0046002b8161800ae168e002b806d800ae09ae002b8593800ae0516002b8260800ae0972002b825f800ae097a002b83d9800ae09c2002b8108800ae162e002b8274800ae04e2002b8243800ae04fe002b836a800ae0436002b835d800ae1576002b84f7800ae055609148011c150c004706410011c006c0c8500098002800260a5a00098294800260a4a00098290800260a3a0009840d80026000e00098000800260122000982998002617b60009825b80026097a0009801180026066a000982a18002611be00098506800260012002b858d800ae0586002b829b800ae07d2002b8429800ae0862002b801580206164200818189802060102009b804d8038e096a00e381918038e057200e3832a8038e124e00e382858038e078a00e3852c8038e088600e380d58038e018e00e380b48038e02f600e384728038e143208428040c001c010300050040c14b4010305290040c206c010305250040c1484010300230040c00240103030f0040c237c0103002b0040c020401c7034d0071c000401c705430071c2c6c01c702c30071c2c8401c703130071c123c01c703e90071c10c401c705370071c214c01c704bd0071c12dc01c703350071c197c01c70a0d0071c0c2c01c7051d0071c0c3401c700910071c14cc01c70bdb0071c0aec01c708470071c17ec01c700e30085c1ff40217087b0085c0c8402170a550085c17dc0217050b0085c0cc4021700c70085c032c021701690085c05ec0217097b0085c286c1085008182a18020605860081819a8020600020081825b80206097a008185b4802060102010b802e8042e020a010b83dc8042e0556070c8040c0004010304bd0040c12dc0103065f0040c12d4010306590040c0ad401030b6f0518400ae000e002b8002800ae0a5a002b8294800ae1036002b8292800ae0a42002b8011800ae0012002b846f800ae0a86002b819a800ae0a3a002b8000800ae096e002b825e800ae0732002b8040800ae14b6002b85b1800ae0136002b8085812d20047051d0011c30d400470b490011c208400470081052d40026000a000980048008e07da002384298008e0056002384128008e0a5a002382948008e1036002382928008e000e002381878008e00020023825b8008e097a0023819a8008e118e002382a18008e0a820023846f8008e141a0023832f8008e096a002385d88008e1636002381618008e175e0023804d8008e0572002380858008e091e002385908008e107a0023815a8008e0626002382838008e102e0023835d8008e0662002380878008e18120023840c8008e17aa002380118046e008a011b80c58046e09e203e68087c0004021f0b210087c0c4c021f03230087c1494021f05210087c1474021f081b0087c2f6c021f02f10087c08b4021f06d10087c0844021f0b170087c071c021f0a550087c17dc021f09e50087c031c021f01550087c032c021f017b0087c288407cd010b815c8042e000e010b82a18042e0586010b80008042e1636010b825e8042e096e010b819a8042e0cbe010b80028042e0a5a010b82948042e1036010b846f8042e0a4a010b82908042e0a3a010b81878042e0992010b82638042e0982010b825d8042e097e010b84108042e0102010b852d8042e1206010b80938042e0daa010b80908042e0cba010b85998042e038a010b81168042e045e010b81318042e0da2010b82738042e04fe010b810b8042e03ea010b83898042e0a02010b83388092201370007004dc150c013702c3004dc000401370b1b004dc12f4013704b7004dc0cd4013704b5004dc197c01370005004dc14b401370529004dc206c013708df004dc149401370521004dc14740137030f004dc1304013704bb004dc27bc013707fd004dc0ad40137026d004dc099401370821004dc020401370a5b004dc240c0137011b004dc1b540137070d004dc1974013702ab013f400ae0616002b8296800ae0a52002b8292800ae0a42002b828e800ae1036002b8003800ae061a002b8187800ae0002002b85ed800ae096e002b825e800ae0576002b80158026e066a009b84638026e0a86009b82a08026e017a009b846f8026e141a009b84e08026e0cbe009b85d88026e1636009b81618026e091e009b83cf8026e10f6009b85908026e175e009b83fe8026e14aa009b80588026e0662009b80228026e009a009b80718026e07ce009b82788026e0316009b804d8042e1626010b82d18042e0a0e010b812c8295a01c702bb0071c12c401c700790071c09d40d41009b840d8026e0162009b82928026e0a42009b828e8026e17b6009b80c58026e030a009b85898026e11ee009b82838026e04b20a568022c02c4008b04370022c2f6c008b04310022c2794008b0b130022c054c008b018b0022c210c008b017703a2400ae0616002b8290800ae0a3a002b8186800ae0a7e002b85a4800ae10fa002b80408296a001300050004c001c0013030f0004c2f6c001300090015c004c005705430015c30d4005708990015c03140a690013815d8004e062e001381858004e0a5a001382948004e1036001382928004e061a001380008004e17b60013858d8004e0586001381408004e10b6001384238004e0b3e0013835e8004e066a0013805e8004e10fe001381908004e0a8a001381988004e1252001382478004e10f6001382188004e086e001380588004e16260013806b8004e02d2001380058004e0a6a001382588004e00f20013813a81a82001705210005c14740017016f0005c24d4001709f10005c2b5c001708170005c03ec00170a510005c2cf40cb5) (ReplayFast.packedGroup 3 0x981778002616ce000980598002602aa0a0a8002c001c000b030f0002c0004000b04c10002c12e4000b04bf0002c00140013052d0004c14a4001305250004c206c001305210004c1474001300090040c28dc010308230040c01ec0103043f0040c296c01030b190040c008c010302c30040c036c0103028b0040c2c9c01030b470040c0c5c010304d70040c237c0103087f0040c00ac010303130040c020401c707fd0071c0cc401c7009b0071c038c021f010b0087c2c5c021f04e90087c09c404fd010b81618042e08ee010b81088042e128e010b834781b4201c701f502ce4026e11be009b819a8026e0a42009b828e8026e17b6009b82648026e098a009b80818026e0416009b81048026e0bca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9825d8002609720009825b800260a3a0009841180026087e0009803e8002616ae000981f18002607060009855f8002607ca000983148002618de0009829680026138200098218800260342000985d780026008a00098294800260792000982928002609d600098182800260422000981078002618ce0009858b800260a12000981e08002601aa) (ReplayFast.packedGroup 1 0x26061e0009800080026000e000985a38002611be000982a080026000a000985d28002617b6))))
def a17 : List (Nat × Nat) := [(2,0xfe07983c4180031), (4,0x2fc03f81e60ee06002b01520a10488238082031), (5,0x31a05e02740ee05d02bc15a0a9047021010007f03e81e40d004901f00f0076038), (9,0x1dacd5c0f3078833c19a0c005802bc15a07f), (17,0x3cc1e20ce06002c015e0a9), (21,0x3f81f00f3078830017c0b005782b0152091), (34,0x1c081e60c004001fc0f206e02f015008203b), (77,0x31a07141e60e106783001600af0548284122080024810407c03c), (133,0x1e20ea06782c015e0ac054824411c087)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db0095c12d4025706ad0095c08cc1109012582478049609920125826180496093e0125803d80496066a0125800080496096e0125825e804960f8a012580f580496096a012582f98049604660aae8090c12940243048f0090c0004024304b70090c12f402430b690090c040c024301fd0090c07e4024307bd0090c1e340243070b0090c12c40b49007b854a800c200a705430029c006c0c250009800280026000e00098187800260002000980488002617b60009831a800260a5e0009829580026096e0009825e8002600120053840d8014e07b2005384988014e0742005382948014e00a6007b803f801ee0a5a007b8497801ee0ba2007b8429801ee00f60121803e804860a8a0121845c8048606660121819a804860a82012185d280486140e012184ef8048616d2012182f480486024201258409804960c560125808180496003e012580fe8049603f2012585cc8049606ba012581b58049603460125821580496141e01258204804961102012583c280496024a012b80a7804ae0f02073a8090c22e4024305410090c206c024305290090c14b4024306350090c277c024305e90090c12dc024300010090c12f4024303350090c2da4024305cd0090c0244024309310090c281c02430b1b0090c2f6c024304bb0090c12e4024301210095c040c0257001f0095c07f4025701f90095c2e640257035d0095c0dac025701a30095c10240257089d0095c2bfc0257081d02af404861172012182a080486103601218294804860a5a0121831a8048613be012182f48048613fe012185048048601220121849880486140e0121819a80486094a012181a880486070201218297804860a56012182b4804860a420121828e8048614a20121828b80486163e012182e88048600020121826380486098a0121825c80486096e0121825e8048606ea0121805f804860b4601218093804860292012180c2804860f9e012181eb804860242012b8198804ae0346012b84d9804ae148a012b82ec804ae07a6012b825a804ae052e012b8259804ae13b6012b81ae804ae06d6012b813b804ae13fa012b836a804ae077e012b8531813ba024303290090c12f40243073b0090c1d14024307470090c05d4024304670426401f606a2007d81c0801f60c6a007d8297801f60a56007d82b4801f60a42007d828e801f614a2007d828b801f6163e007d840d801f60a52007d8296801f60ba2007d8048801f6000a007d8498801f607b2007d8003801f6061e007d8000801f6096e007d825e801f6033a007d803e8048601020121829f80486066a012182a0804861412012184ef8048613fe012185b4804860bd201218090804ae06ea012b805f804ae0b46012b8093804ae174a012b80c282ed2024f03510093c0e04024f06350093c14bc024f052b0093c15a4024f05210093c1474024f0a510093c145c024f0b1f0093c206c024f05290093c14b4024f0bdb0093c23dc024f08ef0093c1cfc024f036b0093c2f84024f020301ae40486096e0121800080486097a012185b480486103601218294804860a5a012185ed8048602060121800f8048603fa012185cc8048602aa0121805d8048606ba0121807c823ca0103030f0040c18ac01030671000d401f60122007d8002801f61262007d81ec801f6033a007d8195801f61036007d8294801f60a5a007d8187801f60002007d831a801f60a5e007d8295801f6096e007d825e801f60a7a007d8409801f6066a007d82a0801f6140e007d84ef801f60c56007d85b4801f60bd2007d8081801f603fa007d80fc801f61732007d8387801f606ba007d81b5801f60f5a007d855280f5a00f70007003dc18d400f7052f003dc14ac00f70445003dc10e400f7036b003dc204c00f7062b003dc094c09fd000980038002600020009858d80026000a0009818780026007e00098004801ee064a007b8087801ee00f6007d8456801f60752007d81d2801f600fa0081818880206086e00818220802060bc600818276802060a7a008181b280206066a008185d08020603ce008180f0802060b9a0081859881b5200fb0823003ec148400fb0525003ec14a400fb052d003ec18d400fb052f003ec14ac00fb0527003ec148c00fb056f003ec0bd400fb0307003ec000400fb0bdb003ec12dc00fb04bd003ec01f4010303350040c150401030a070040c2824010309df0040c2da4010300810090c17a40243011b0090c252c0739011b82188046e0166011b80aa8279200fb0431003ec2f6c00fb0539003ec14ec00fb0a95003ec006c00fb0661003ec2bd400fb0155003ec179400fb0615003ec05a400fb09e5003ec0c8400fb08e3003ec11c40c79007b8002801ee000e007b8187801ee087e007b803e801ee00f603e48087c00fc021f00e30087c0e9c021f007d01f14038e11be08b8803dc2afc00f70bdb003dc131400f701a1003dc014400f70539003dc14ec00f7053d003dc2a5400f70a91003dc006c00f70af5003dc0be400f70377003dc185400f700cd003dc05a400f7018b003dc1fb400f70321003dc203c00f708e3003dc11c41085005180d08014608620051855f8014617b6005182a0801460c52005185d780146008a005181e48014600a2007b8059801ee02aa09e48028c0f0400a3024f04a5400fe007e0051803d8014600fa0346801fc0cf4007f008701d240026061e0009800080026000e0009858d80026168e0009846f800260a820009800280026174a0009819a80026060e0009831a8002609760009825c80026096e0009825e8002605ea000985b4800260012003f8290800fe0a4a003f8294800fe1412003f84ef800fe0a5a003f82e8800fe16ae003f8429800fe0112003f803e800fe140e003f829b800fe0a8a003f82f4800fe00a2003f8189800fe0102003f8188800fe0882003f845f800fe007e00e3810480d92010303130040c10c4010305e90040c2f6c010306350040c14bc0103052b0040c149c010304b70040c2be4010309e50040c05340103018b0040c055401030b5d0040c31a4073d) (ReplayFast.packedGroup 3 0x7928095c206c025705290095c14b4025705d10095c214c0257007b0095c188c0257067b0095c1504025700530095c000402570b1b0095c2c840257027d0095c0cd40257048f0095c1324025704c30095c12e4025704b70095c12f4025704a50095c0484025700f10095c0cb4025704b10095c127c025701250095c1ac4025706b50095c04ac026305990098c1e3c026307c50098c08440263047f0098c24e40969012b803d804ae066a012b8247804ae0002012b825d804ae096e012b825e804ae11aa012b85ec804ae096a012b83c9804ae043e08848092c123c024b04a50092c1324024b04c30092c127c024b007b0092c0cd4024b00010092c12dc024b04bd0092c04940257078d0095c23540257))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12b84ef804ae0bd2012b8311804ae0cf6012b84ff804ae0122012b8002804ae1262012b8000804ae1636012b8590804ae04fa012b85d2804ae061a012b825d804ae0102012b805d804ae082a012b8095804c607aa013180aa804c6085a013185be804c6147a013180c3804c605f2013183ff804c614de0131836b804c60a120131817f804c608ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12b82b4804ae0a42012b828e804ae14a2012b828b804ae163e012b8187804ae000e012b8029804ae0012012b803d804ae0a82012b81ec804ae1036012b8294804ae0a5a) (ReplayFast.packedGroup 0 0x4ae06a2012b81c0804ae0c6a012b8297804ae0a56))))))
def a18 : List (Nat × Nat) := [(4,0x3f81e60cf06002b0152031), (31,0x1e60f00560240082031), (40,0xe283cc1e00c005782a40fe07903801b808203c), (41,0x3f81e60ce06002c015e0a9), (61,0x3880f305802bc15a0a9), (62,0x1fc0f3067830015209103c8100078031), (64,0x7983c01760af0548100076031), (113,0x7c83cc122041), (135,0x1e60f005601e0082031), (141,0x18008003f81e40dc05e02080f006e020), (144,0x7f03e41e60f006783141800b005682a413e091), (146,0x1dac1f20f307782f01600af05682a414207c), (147,0x11e079830014209102f015008003e01d807c01c004), (149,0xfe079830017c0a904f8100076031)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a3004bc14a4012f052d004bc1744012f0853004bc047c012f09df004bc0cd4012f04b7004bc12f4012f0b69004bc049c012f0185004bc1f3c012f03d7004bc12c402490037800a800de01ae00378003800de061e00378029800de00120037803d800de0266003782a0800de000a003785d2800de17b600378194800de11be00378283800de0a8a003781a9800de070a003781f1800de07d200378326800de0786003781bc800de10a600378044800de01660037808f800de0ba2003784e0800de00fa0037821b800de0ce200378589800de13ca0037848b800de02ba0037801b8210a00fb094d01e54005601ae0015800380056061e001580298005600120015803d800560266001582a080056000a001585d280056066a001580008005617b60015831a800560a5e0015829580056096e0015825e80056002a007d8073801f600fa009782188025e012e00af84a6802be077a00af81e4802be103200af81e7802be06e600af8574802be011200af8294802be023e00af8296802be023600af82e8802be00ce00af8220802be10a600af8060802be06d200af854d812d2012f007d004bc10c4012f04b7004bc0004012f030f004bc12f4012f0007004bc014c012f0009004bc01ec012f0335004bc1504012f0005004bc2e94012f0133004bc035c012f0015004bc039c012f0b69004bc2bec012f0bdb004bc10dc012f0135004bc0144012f00af004bc0224012f061b004bc0334012f00970065c14dc019703550065c0e1c019705ff0065c0dec019708530065c1744019705fd0065c14b4019709c10065c14a4019705250065c14840197051d0065c2944019705170065c2c7c019705a30065c20fc019707410065c009c1085009785ed8025e086e009782188025e015e0097830d8025e0316009780b48025e01aa009780658025e082a009783388025e0a82009781998025e0652009780aa8025e0236009780338025e13d6009785c08025e012e00fb83ff803ee100200fb847e803ee177e00fb808c803ee023e00fb85d7803ee138200fb8208803ee080a00fb860d803ee041600fb8104803ee06c200fb81ab803ee0b0600fb807d804ae12ca087e803ec001c00fb030f003ec014c00fb0009003ec01ec00fb0541003ec001400fb0ba5003ec04cc00fb00d7003ec005400fb00e7003ec024400fb0635003ec14bc00fb052b003ec0f6400fb0931003ec188c00fb0375003ec18ac00fb007d0095c05540257019d0095c030c0257042d0095c047c025708130095c10640257043b0095c24440257036b0095c008402570bd901ae4005601ae0015800380056061e001580298005600120015803d800560266001582a080056000a001585d2800560122001585ed800560c6a00158297800560a56001581948005602560015840d8005606a2001581c08005607b200158498800560c46001581ba800560c56001584ef8005613fe001580aa80056033a0015806180056085a0015800a804be023e012f8409804be16fa012f820a804be030a012f80c3804be1222012f841f804be0e7e012f83ff804be004e012f80198160a0257030f0095c001c025700530095c00240257007b0095c0014025700870095c0144025704370095c2534079100e785ed8039e0c6a00e782978039e0a5600e784978039e069a00e7833c8039e067200e780d08039e023e00e7808d8039e086e00e784a680d0201af0007006bc0c3c01af0053006bc002401af007b006bc04cc01af0541006bc0cd401af0005006bc2f6c01af012b006bc237c01af0131006bc10dc01af0671006bc141c01af00d70073c039c025f01130097c0144025f00890097c021c025f034d0097c296c025f051d0097c1484025f05250097c2c4c025f00b10097c14a4025f00670296401460a82005185d28014600a203e48089c0f8c0227008701a44039e000200e7825b8039e097a00e780fc82da201af012b006bc0c3c01af0007006bc014c01af0009006bc01ec01af08df006bc04cc01af0507006bc04c401af0671006bc10dc01af0541006bc001401af0ba5006bc2f6c01af0329006bc039c01af03c3006bc151401af0353006bc0e1401af03e3006bc0fa401af064d006bc0dbc01af00af006bc105401af0853006bc022401af061b006bc174401af0baf006bc035c0227018b0089c20b40227086b0089c22c4022707830089c2e0c0b0d00e780958039e026200e7821b8039e000e00e781878039e00a600e780048039e00f600e780998039e0a8200e780008039e163600e785908039e04fa00e780028039e174a00e7819a8039e17b600e7825d8039e096e00e7825c8039e105600e7825e8039e086200e7809a8039e015e00e780898039e0a6e00e781f28039e0bfe00e784298039e011200e780438039e0c3600e781a68039e025e00e785b48039e020600e780fe8039e0ac200e781af8039e01ce0139807c804e6119207608089c1054022700af0089c10c4022706710089c10dc022705410089c0ccc02270bdb0089c12ec022703290089c06840227058f0089c046c022701550089c0354022701690089c019c022701190089c044c02730097009cc27ac027307ff009cc2004027309c1009cc1014027302f9009cc104402730583009cc1b5c027302ef03c9404d6086201358338804d60a8201358002804d617b6013581e0804d6102e013581e2804d6011201358292804d6016201358589804d60a5201358033814b20267067b04a5404c6061e01318003804c600a601318004804c600f601318095804c611be013182a0804c6000a013185d2804c6066a01318000804c617b60131831a804c60a5e01318295804c6096e0131825e804c6129a013181e4804c60ace0131840c804c60796013181e7804c6011201318043804c60a4201318294804c613be013181a0804c60a3a01318296804c60bd2013185b4804c603f20131852a804c608820131808d804c6129608168095c0c3c025700070095c014c025700090095c18d40257052f0095c14ac0257012b0098c25341025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9783118025e06ea009783158025e07aa009782908025e0a52009785048025e13fe009780618025e023e009784098025e0a3a009782968025e14a2009782e88025e0a2e0097858f8025e0b460097804b8030601e200c1849780306096200c1805980306066200c1816f80306015e00c185cc80306030a00c184b080306106a00c1801280306006606448059c1294016700010059c131c016704c50059c130c016704b70059c12f4016709b30059c19d4096900af8260802be097e00af825e802be116200af8435826aa012f007b004bc1504012f0635004bc206c012f09ff004bc0004012f0351004bc0e04012f052f004bc14ac012f0569004bc1484012f051d004bc2944012f0517004bc2c7c012f) (ReplayFast.packedGroup 2 0x15818780056000e001580298005600120015803d800560a820015800280056174a0015819a8005600020015858d800560122001585ed800560c6a00158297800560a56001585908005601ae0015800a800de006e009782b48025e1036009781a88025e0702009781ec8025e1262))))
def a19 : List (Nat × Nat) := [(10,0x1fc0f306002f8152031), (40,0x7141fc0f3078030015e0a903c81c008203c), (62,0x3e01e60be05782b40f003a), (87,0x38185f81e608003f81c40dc06402f00f8076037), (89,0x8003f41f20f306282f01600a9), (137,0x3e01e60f004801e0082031), (153,0x38a0f305f02dc15e0a9)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabf0022c1504008b0ba50022c18a4008b0baf002240056000a001580048005618420015800380056061e001580008005617b60015829e80056066a001582a1800560a82001585d28005616360015800a801460952005184a68014609da0051812980146049e005180618014606260051817e8014611be00518028801b6157e006d81f2801b607c6006d8314801b60782006d81bb801b6175e006d80d0801b614ce006d808d801b6115e006d8220801b606da006d846b8014e04060bc08028c237c00a300010028c2f6c00a306350028c020c00a308210028c0df400a30c130028c0e6400a303950028c0dc400a3038d0028c148400a3011f0028c149400a308f90028c27fc00a301850028c168c0e7d0015800480056000a0015831a800560a5e00158295800560792001581c780056010608128004c0014001300070004c0c3c001300530004c0024002b007b000ac005400a300c10028c237c00a300510036c01b4013703cb004dc026c010d006d803d801b6066a006d8247801b60002006d858d801b60972006d825b801b6097a006d8494801b6043a006d8254801b600da00cb81298032e096a00cb806c8032e00c600cb858b8032e172600cb83c8825ba010f03c90043c021c0681009b80288026e0182009b800a8026e0626009b81878026e000e009b80298026e0012009b803d8026e0a82009b80028026e174a009b819a8026e091e009b80008026e0c6a009b825b8026e097a009b85b48026e013600cb81e48032e103200cb81e78032e019600cd8044803360a5200cd85048033613be00cd802e80336019a00d782968035e079a00d780c882e7a013704a9004dc3024013704ed004dc094c013707c7004dc07240a010051818780146000e005180298014600120051803d8014601820051846f80146002a00518189801460a820051800280146174a005185ed80146086e005183388014600a2009b81f48026e07ca009b82188026e0112009b80438026e0c36009b81a68026e029a00cc8028c0c3c00a300070028c014c00a300090028c01ec00a306710028c030400a304370028c005400a303130028c150400a300050028c2e9400a30bdb0028c18d400a3009b0028c10c400a30051006bc068401af061b006bc021c01af014d006bc062c01af00cd006bc296c01af051d006bc148401af0525006bc14a401af0a09006bc277c01af0c6902964035608da00d582788035611f600d584c28035602de00d584b68035610ea00d5808c8035602a200d583bd8161a019b007b0066c1504019b03350066c123c019b00010066c014c019b0b1b0066c12dc019b04bd0066c1734019b0b690066c032c019b04d70066c072c019b05030066c1b54019b00e50066c04dc019b0b310066c1cec019b021f0066c0c8c0df1009b81878026e000e009b80298026e0012009b803d8026e0ce2009b80608026e086e009b846f8026e002a009b81898026e0a82009b80028026e174a009b819a8026e0002009b858d8026e17b6009b825d8026e096e009b825c8026e1056009b825e8026e0a8a009b81f18026e0c9a009b80898026e10a6009b80448026e0b9a009b85b48026e0ba2009b85d78026e0a5a009b82948026e0a4a009b80658026e062e009b802e8026e0396009b843f8026e07ce009b836a8026e01ca009b804d8033609e200cd80de803360ac200cd80c7803360a0a07608065c0004019705cd0065c123c01970b1b0065c12dc019704bd0065c12d4019706590065c28c4019707290065c2ccc019707130065c07c412dd00c1800a80306061e00c180038030600a600c180048030600f600c1819a80306000a00c18048803060c6a00c18297803060a5600c181ec80306126200c1806180306102600c180608032e066200cb80ce8032e033200cb81ea8032e07ae00cb8258802ca01870253031540306018200c381ea8030e06a200c381c08030e0c6a00c382978030e0a5600c382b48030e0a4200c3828e8030e14a200c3828b8030e163e00c381878030e000e00c380298030e001200c3803d8030e0a8200c381ec8030e103600c384ef8030e0a5200c382968030e0bd200c382e88030e13fe00c385048030e002a00c381898030e000a00c385d28030e000200c385ed8030e099200c382628030e010200c385da8030e030a00c380618032e06ea00cb83898032e0b4600cb82508032e041e00cb85618032e05f207408061c206c018705290061c14b4018705d10061c18d40187007b0061c2824018703d50061c0c4c018705410061c277c018705e90061c2ed4018701930061c061c018703510061c0e040187052f0061c14ac018705690061c14840187051d0061c2944018705170061c2c7c018709ff0061c0244018709310061c000401870b1b0061c12f4018702590061c007c0187042d0061c0554018704150061c2444018707ff0061c0be4018705090061c25bc01870b150061c140c018707dd01ae4030606a200c181c0803060c6a00c18297803060a5600c182b4803060a4200c1828e8030614a200c1828b80306163e00c1818780306000e00c1802980306001200c1803d803060a8200c181ec80306103600c184ef803060a5200c18296803060bd200c184ff80306141200c1804880306000a00c1849880306002a00c1818980306174a00c1819a80306000200c1825b80306097a00c180608030e07ae00c380788030e173e00c385b48030e024200c380c28030e06ea00c383158030e0b4600c380938204a018304a50060c01ec018305410060c18d40183081b0060c277c018305290060c14b4018305e90060c174401830a090060c0cd4018304c10060c12ec018304b90060c12fc018304b70060c12f4018304b10060c02cc018302df0060c2e64018300370060c1d14018300970060c22c401830b830060c26ac0183055f0060c05cc1039009781df8025e003e0bf4801bc18d4006f0a07001bc2f6c006f018f001bc0644006f04d1001bc29a4006f031d001bc0c6c006f04f3001bc13f4006f0323001bc0c840e75) (ReplayFast.packedGroup 4 0x116002a004580028011600120045861080116000e004581878011617b60045831a801160a5e00458295801160a4e004582918011611ae0045821b8011601c60045802280146011200518041801461042005182b6801460732005181ca801460a42005180588014608620051829280146018e00518294801460316005182968014600a2006d82a0801b61412006d84ef831a200a305d10028c10c400a30bdb0028c10dc00a300b10028c031c00a3018b0028c05a400a300010028c2c6400a303290028c12f400a305390028c14fc00a30b470028c055400a304a90028c0c9400a309e50028c23f400a30c170028c22dc00a3084d0028c179400a306830028c11c40c790045800480116000a0045846b8011601c6004580038011600020045858c80116002a0045821b80116184200458187801160122004585ed8011609820045825d8011609720045825f80116096e004584928011616ae0045855f8011607ca004581f180116085e0045829680116034200458058801160a5200458589801160a4a00458064801160a420045828e80116008a0051829c801460a760051829f80146152a005184e380146168e005180aa80146043a0051845b80146064a0051826f8014613ca005183168014606ee0051808880146022e0051808e80146042a0051846d80146108600518599801460fd2005184ea82962008b03e50022c0684008b))
def a20 : List (Nat × Nat) := [(4,0xfe0798300152031), (10,0xfe0798300074031), (27,0xcba1c50bf83f41f20f305e02e010007103701840bc04f), (34,0xfe0798300082031), (41,0x79833c18a0b004e826412208e), (67,0x3cc1e00ba0480104074031), (75,0x3cc1c00c005782a4080036), (106,0xbf05f010007f03e81e40e4071037013c08a03e01e00ec044012)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb690011c01140047020901b540086088e002182168008608da0021831a8008613be00218504800860a8200218199800860a5200218296800860ba2002185ed8008609820021825f80086097a002185cc8008617e60021856380086020e002184408008601fe002184f980086161e002180ac8008602e209aa800ac206c002b0529000ac14b4002b0635000ac0024002b09df000ac1504002b0007000ac0014002b0543000ac13e4002b0375000ac0384002b0351000ac0e04002b052f000ac14ac002b0569000ac1484002b051d000ac2944002b0517000ac2c7c002b09ff000ac0004002b05a3000ac0cd4002b0333000ac0c3c002b0bdb000ac12ec002b04b9000ac12dc002b092f000ac2804002b00150010c0e84004300770010c01fc00430b570010c1a64004300a90010c036c004300550010c2e64004300970010c0f54004303170010c0f5c0043042d0010c2204004301a90010c11b4004300f50010c1d840043090d0010c048c004300df047640056103600158004800560a820015831a80056140200158294800560a5a001584ef80056000e00158002800560a860015827c8005606ea001580708005606a2001581c0800560a5e00158295800560ad200158290800560a3a00158528800560a2e0015858f8005613fe00158000800560b46001581628005616360015850480056066a00158199800560ba200158187800560122001585ed80056098e001582628005609820015825e80056002a00218498800860c560021804280086102600218410800861642002182478008606260021812d80086077e0021820a8008600460021814f800861542002183758008607aa002181988008605a2002181eb80086087a002180228008606d6002182578008617b2002184048008606ba0021818480086043e00218010800ce0a9200338477800ce0066009d8056802aa008b042d0022c1054008b0bdb0022c0ca4008b04bd0022c23dc008b009d0022c02b4008b01610022c2c34008b0a1f04264008e0122002384988008e1036002382948008e0a5a002385cc8008e0046004580d880116035a004581ea8011607ae004582588026a0047081b0011c14a40047052d0011c2e64004700010011c2c840047025b0011c0efc004703130011c0dd4004703510011c0e04004706350011c14bc0047052b0011c15a4004705210011c147400470a510011c145c00470b1f0011c2f6c004700450011c12c40047009b0011c0f54004700b10011c087c00470023005dc1524017704a3005dc00cc0177035d005dc03e409c900b18000802c6164200b18189802c6091e00b185ed802c60da200b18442802c60be600b18108802c607a200b1858b802c6160a00b180e380daa013702cd005940116103600458294801160a5a004585cc801160626004582478011606ea004581a88011607020045831a801160a5e00458295801160ad200458290801160a3a00458528801160a2e0045858f8011617b60045826080116097a004581eb8011600e6004581ea80116094a00458011801161012004582578011606d6004585f780116021204d08011c0c4c0047048f0011c0dd4004703510011c0e04004706350011c14bc0047052b0011c15a4004705210011c147400470a510011c145c00470b1f0011c0004004702310011c087c00470aaf0011c1ab400470b170011c1524004705030011c06ec004700330011c279c06b90015827c8005606ea0015816280056103600158294800560a5a00158000800560c6a00158297800560a560015825b80056097a0015832f800560d320015853f800560eee001585cc8005617ea001581ea8005607ae001580d480056077e001580398005606260015805c80056129a08128004c206c001305290004c14b4001305d10004c214c001306350004c14bc0013052b0004c15a4001305210004c0014001300070004c0c3c001300010004c12ec001304b90004c12dc0013053b0004c271c00130009000ac24bc002b00150011c0e44004700770011c021400470b570011c0b040047003b0011c2dcc17e90015800380056152a0015829f800560a7a0015829d80056061e00158000800560102001581078005601da00228004c18d40013052f0004c14ac001305690004c1484001309c70004c14fc0013053d0004c0014001300070004c0c3c001300010004c2c6400130b470004c0b14001302c10004c1884001300810004c22dc18410005800380016061e00058048800160c6a00058297800160a56000580028002600120015861080056002a004580228026e0722009b82b48026e1262009b82908026e010a009b84978026e013600b1829f802c6138e00b1845b818aa0137081b004dc14a40137052d004dc024401370931004dc0f6401370391004dc18d4013704c7004dc130c01370335004dc150c01370541004dc2e9401370a09004dc277c013709ff004dc281c013705e9004dc020c01370089004dc026c016303750058c0144016301490058c0614016307cf0058c0f5c016304b10058c02c401770331005dc068c0177062f005dc1b9c017703d3005dc0efc0177029b005dc082c0177036b005dc27f406b900b1840d802c60a5200b18296802c60ba200b18583802c6015e00b18191802c6077e00b1831982fd201370089004dc206c01370529004dc14b4013705e9004dc2f6c013704bb004dc12e4013704b7004dc01b401370201004dc07f40137036b004dc2e640137035d004dc068c01370433004dc102401370aff004dc20740137055f004dc03bc0137085d004dc115411e50089831a802260a5e00898295802260ad200898290802260a3a0089818980226017e0089805d8022614ae008981df8022604020bf88041c0004010704b70041c12f401070b510041c2d2c0969006d8000801b603f20ba08028c0d4400a303810028c18d400a3052f0028c14ac00a305690028c148400a3051d0028c294400a305170028c2c7c00a300010028c2f6c00a305a30028c23dc00a301270028c2e8c06d5) (ReplayFast.packedGroup 3 0xb590409400ce103600338294800ce0a5a0033831a800ce13be003382a0800ce0a860033827c800ce06ea00338070800ce0a5e00338295800ce187600338105800ce041200338189800ce04aa003381ae800ce06d6003384fe8204a004700090011c19ec004700150011c206c004705290011c14b4004706350011c277c004705410011c001c004700050011c150c004704f90011c0dd4004700e10011c0d44004703810011c14bc0047052b0011c15a4004705210011c147400470a510011c145c00470b1f0011c27fc004700010011c168c00470a090011c0cd4004705d10011c0c3c004704b70011c12f4004703a10011c008400470c3b0011c1a64004703130011c095400470c210011c204c0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70011c0014004705430011c13e4004703750011c0384004703510011c0e040047052f0011c14ac004705690011c14840047051d0011c2944004705170011c2c7c004709ff0011c0004004705a30011c0b14004703350011c0c3c00470bdb0011c008c006700830019c00cc00e70b990039c2fcc00e701070039c01cc00ef0999003bc0c4c00ef) (ReplayFast.packedGroup 1 0x11c11b4004700150011c206c004705290011c14b4004706350011c0024004709df0011c15040047))))
def a21 : List (Nat × Nat) := [(2,0x7f03cc180031), (4,0x1c40798300080031), (10,0xf30600240080031), (16,0x197438a0f3070030010007d03c817806e02d), (17,0x79830010007d03c810006e031), (34,0x1c0c38a0f305b02000fa079032017807c03b01b807c03a00e), (40,0x4781e60cf062830016009102f015009e04001f00ec03e004), (54,0x3cc19e0c5058027c13a091), (65,0x3cc19e0c505802b4140091), (68,0x79830014209103f810007e03b), (77,0x7f83f41f20f306282f01600a9)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa69003bc03f418bd00738011801ce07ae00738004801ce0a8600738000801ce066a0073800a801ce0b9a00738003801ce000a00738162801ce103600738294801ce0a5a00738187801ce098e00738262801ce09760073825c801ce096e00738198801ce0dd60073814f801ce173200738016801ce07aa007380d8801ce16ae0073802a801ce0eee0073835d801ce01a6007382f7801ce04da01148016c0c3c005b00050016c0024005b05430016c1a5c005b03130016c0054005b03350016c1504005b081b0016c18d4005b09df0016c27fc005b05290016c14b4005b00070016c13e4005b03750016c0384005b052f0016c14ac005b02550016c204c005b00510016c04a4005b04c70016c1314005b02c50016c1bac005b029f0016c2e64005b0bf30016c008c005b03d70016c0004005b05cd0016c2c6c005b0bdb0016c12dc005b04bd0016c00b400e704a50039c026c00e70bed0039c22f400e704b30039c0c7400e704b50039c168400e702770346400b6061e002d8003800b6000a002d8004800b60046002d81eb800b6005a007382a1801ce098e00738262801ce058a00738375801ce053e00738000801ce066a0073800a801ce0b9a0073827c801ce1636007385ed801ce09860073825b801ce097a00738610801ce0baa00738041801ce096200738544801ce094e00738373801ce096a00738381801ce03da007382f8801ce0daa0073810f82d4a005b05430016c0b14005b03350016c0004005b04b70016c12f4005b00a90016c2c44005b00d3025a4008e0012002382a18008e00020023819a8008e002a002382e68008e000e002380028008e058a0023840d8008e0a52002382968008e061e002382638008e098a0023825d8008e09720023825b8008e097a00238011800b60662002d8375800b6053e002d85cc800b60352002d80d6800b607aa002d85ab800b60152002d8588800b6119e04b48011c001c004700050011c0024004705430011c00cc004703bf0011c00540047081b0011c14a40047052d0011c18d4004709df0011c1504004704f90011c0dd4004700e10011c27fc004703350011c0c3c00470bdb0011c14bc0047052b0011c008c005b03d50016c2314005b0b990016c2fcc005b002d0039c0c4c00e702550039c204c00e700510039c04a400e704d10039c236400e701090039c0d7400e7036b0039c080c1715002d831a800b61036002d8004800b60a52002d8296800b60a86002d8002800b6000e002d8019800b6077e002d8011800b607aa002d8462800b61732002d85f9800b60002002d819a800b6002a002d82e6800b613be002d82a0800b609f2002d81ba800b601c2002d8162800b61636002d84ff800b6061e002d85ed800b60a5e002d8295800b60ca2002d8455800b616b6002d8184800b60c56002d8409800b60172002d820a800b6087a002d8028800b6015a002d8094800b60156002d846c800b6005a007381ae801ce0406036a8019c13e40067025b0019c30ec17e9) (ReplayFast.packedGroup 4 0x258002800960a860025800380096058a002580118009607ae00258013800961732002585f98009600e60025801980096077e0025800a8009613be002582a08009609f2002581ba8009601c2002584ff80096066a002581878009617b600258297800960a56002581c880096004a002981e8800a6110200298069800a601ea00298315800a60ec200298409800a602520029805c80142004f04c70013c1314004f029f0013c0b440dd50025803980096000e00258002800960012002582a1800960066002581df80096103600258294800960a5a0025831a8009613be002582a08009609f2002581ba8009601c2002581a880096070200258297800960a56002582b4800960a420025828e8009614a20025828b80096163e002584ff800960002002582d18009617b6002585cc8009617e60025803b800960252002580968009602d60025801380096005e0025801480096004a0035839f800d6006a06448017c206c005f05290017c14b4005f06350017c277c005f05410017c0384005f03510017c0e04005f052f0017c14ac005f05690017c1484005f051d0017c2944005f05170017c2c7c005f09ff0017c0004005f05a30017c2f6c005f07430017c2f74005f002f01b54009e1732002782168009e09760027825c8009e096e0027840e8009e157a002780838009e0abe0027820e8009e02b6002780138010e0dba004380218025200ef0529003bc14b400ef0b99003bc2f6c00ef0635003bc134400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c3000ac12fc002b04bd000ac237c002b02cd000ac14ec002b0a95000ac2b4c002b07a5000ac2984002b0c89000ac006c002b026f035340026000a000980118002607ae00098004800560c3e0015801680f52001306350004c206c00130009000ac14a4002b052d000ac0014002b0543000ac001c002b02c5000ac008c002b03d7000ac009c002b0b99000ac2fcc002b0073000ac00cc002b03bf000ac0054004b09df0012c1504004b04f90012c0dd4004b00e10012c27fc004b03350012c0c3c004b0bdb0012c14bc004b052b0012c0094005300550014c18ac005308130014c02e4005300510014c04a400530a690014c01dc005300f50440400960c6a0025840d80096001200258294800960a5a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2382638008e09860023825b8008e097a0023829d8008e0a7e0023854a8008e138e002385958008e0f42002383928008e1912002382f08008e02260023845b81e8a002b) (ReplayFast.packedGroup 0 0x8e0a8a002384298008e0ba2002382968008e0a52002382928008e0a42))))))
def a22 : List (Nat × Nat) := [(4,0x798300080031), (10,0x3fc1fa0f907982c015e041), (17,0x38810007f83f41f00f305781e0082031), (19,0x1fe0fd07983b81c20cf), (25,0x3fc1e60cf06002dc15e040), (59,0x197438a160079838010007902f014009e04d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1608 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1608 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1608 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1608 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1608 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1608 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1608 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1608 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1608 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1608 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1608 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1608 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1608 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1608 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1608 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1608 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1608 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1608 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1608 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1608 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1608 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1608 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1608 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1608 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1608 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1608 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1608 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1608 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1608 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1608 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1608 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1608 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1608 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1608 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1608 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1608 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1608 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1608 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1608 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1608 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1608 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1608 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1608 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1608 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1608 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1608 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1608 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1608 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1608 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1608 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1608 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1608 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1608 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1608 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1608 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1608 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1608 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1608 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1608 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1608 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1608 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1608 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1608 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1608 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1608 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1608 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1608 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1608 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1608 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1608 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1608 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1608 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1608 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1608 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1608 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1608 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1608 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1608 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1608 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1608 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1608 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1608 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1608 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1608 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1608 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1608 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1608 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1608 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1608 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1608 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1608 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1608 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1608 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1608 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1608 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1608 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1608 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1608 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1608 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1608 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1608 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1608 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1608 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1608 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1608 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1608 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1608 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1608 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1608 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1608 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1608 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1608 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1608 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1608 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1608 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1608 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1608 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1608 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1608 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1608 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1608 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1608 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1608 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1608 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1608 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1608 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1608 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1608 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1608 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1608 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1608 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1608 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1608 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1608 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1608 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1608 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1608 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1608 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1608 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1608 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1608 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1608 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1608 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 55, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1608 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9207) : outRef i%2≠0 → outRef i/2<1608 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9207 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9207 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9207 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9207 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9207 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9207 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9207 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9207 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9207 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9207 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9207 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9207 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9207 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9207 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9207 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9207 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9207 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9207 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9207 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9207 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9207 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9207 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9207 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9207 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9207 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 8, newAt (1600+i.val)<9207 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1608) : newAt i<9207 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
