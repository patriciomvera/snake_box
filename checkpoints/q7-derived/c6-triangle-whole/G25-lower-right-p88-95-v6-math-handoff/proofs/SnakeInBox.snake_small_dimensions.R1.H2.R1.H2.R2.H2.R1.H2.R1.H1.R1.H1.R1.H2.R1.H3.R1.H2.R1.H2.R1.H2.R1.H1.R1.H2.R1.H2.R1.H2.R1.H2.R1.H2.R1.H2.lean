import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8f8a3c7907a4038f18fb20ae0fb30adcfae3eac2b43eaa4028fd63e08f14e5a063c18e0630e5c062c584244856c16b85ad24a457316608fe8fd23df8f123de8f0c9cc0a9c2a627209c627142a38f089591eac1831ec41801eb47ac05fc22005b428b101034c0cdc27b08fc22b08a815c else (if page < 2 then 0x90d03f9596835a0d655bd0d615b956d82c30afd650593d5b256bd5ae569c19657915db57695c104755b190f2431901e3e58f28c7b3428c2830b11373094c2f44f8c264b7cc2a44d243b90c24062694f9426bc9d190152f31df87933cf45f917e0f48000505617bcf2a90ba41f90123f7 else 0x92a249e912e44190de4278ffe3ea4bf92fd4c11307927644a9102436909a40c8fa63cf45c517345d58c041fd08c5ad108b5accf773dd8f805910f753df2435909640b8ff63e88f38c4631157275c8d7f02c50b1e5aa8b1d2c717e05a9c979261497858f09822604619186970c58c96a0)) else (if page < 4 then 0x7d91cdf7379ec77e65ced73b1f52735de886eede5a7cadf297a19acd70b9c2c70a1bb56ec1bae6b7d84c61418f6554984d555985163dd85263e193692b64ac92aa4a0915644d910e43990a640f90063ec52be4ab92a649f910a43890a24008fad7f664fd402503540c5f954115fa18b6 else (if page < 5 then 0x89ce26e8ac9afa6be626c899227f57415ce54a952585edfeb7fb1599562159385f9fed56561d67fbe2197fc617c7ec614c8695faf7ee61517eae1a67ec214a87b9fb3853a1a44ee13c94ee61a74ac92c94acdd4774b20d274a9d3a8479d3974960be851dd3d749dd37845a14573fdeeb else 0x189043b0d78256894a253895a34e8952257896625589623508e0625b8dea20087fe36f8e2a1ac86ae31f8dde15d85722f4838a0e18abdfc38badf797e01f788b4df7e7dddf7d8cc22d18a9e2a68a95d567565d588b91d528a7dd5570856f25d4d7525d8575b5d4175e5d457605d7dbd0))) else (if page < 9 then (if page < 7 then 0x285c87220e46f01bb86eb1b986e01b0c6b91ac86731530549151454114e452d143c4ed13744ce12f449811f844e89815a465c1961656194064f5920646d90063518c762a985760317f75fa57d85f097ac5de96b659194b35171352486d17d423cf81376cd353178b20277c98a1f3c762 else (if page < 8 then 0x4e653954e4938e4e153714da935c4a552914a352894a1127849a9257492923e4451110442d10043d50b14281049411504040d902c40610013fc8fe73c48f0e3c10efd3ba4ee03b40ec33ad4e8e2fccbe82f44bb82e7cb8d2dfcb6c2d6cb472af0ab22ab8aa72a68a7729a4a5b28f4a2c else 0x57015bf1ba17b92c390762c1d3d72c290714f549712594f6925b0e271d74e2248c0e2048ace181d3866619582a80a0416103c80e70a6c16493a594364b1925643990c63a58e663898dd60e182f60a581f5b7d6cf5a656955a4568758996215865611541550153e94f453b54dd52fd39b)) else (if page < 10 then 0x58c238b8126048811e0468ccdf3e8cc628d7a6e31889e627889ddd988c6630b8c1d9c47dae21a7dc6125848a1ea8761f0683621a183521a0792de6a887e1d580d602780660187761b4a69c5a04646122f642590562d18b039d4e74388d5c4570d8b5626d8835f917e257a47cd1d795c2 else (if page < 11 then 0x62518795f757dc5e6969c00b18f562bd629640990354ed4d193aa4e3938a4e1937e4de93764dc936e4da93664d8935e4d64b9546b7ad93df0b285bc263dc1568ea2c0766c3a7765d5271dae29d6a3ccd875d8cd44ca547433594e94685554813a01a80d92c879f5e8073d604580f2249 else 0x1385d96517946e508132e671a27465d09ab89da0e35abc5b2269e4e76725ade68b89db705198265f607b4b891a224d1b616e4598641a1ef450d547c45e1b7d9394c49545897c18c118e00189a80115d116c69b0f8c5464018f92cf446504f3c6d5384f34c0361257855ed4ac723b988d)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x7f9e2f50749b7a6dd4972687dab16ac1b927d09ba3873e1cd7c9234188622157ac01fc7d1df486a0dc138bd9fea6b19a8b6a09b626a19fe17f9617385d21cc65ca22888a622b7001bfa7021aaf8a5a0ac82b59718b0e10e6e4e05b6611983845210d89421b6078ce0124d531680b9977 else (if page < 14 then 0x866a1e76c39b0a8cb61e46c2e1e368bd9bc8c19d166d7490225353d91c49bfe7f346f94c88b0b0a71be851dc1cc4ca97fd50fc2eb0f48cd737e831807d81f306881a451d43910e3c3960ea03cc46c176446dd1b40e383de06e41a185c02cd07386fc072c7170bc9a9073a1a9f7e11e7c else 0x5e2202981691ec59158a62f59439812cb1f2bf86f68c99eca01f42f844e49b106495260d84f223e592b105e975525ec91d41802fb1c5896d502d51303f82cb09bce4a3e8879c3e947a53e909b426f07a11c68c324b1e1e289d61317f9817674b4a4f73854065440f737f7432304fda2d)) else (if page < 16 then 0x7a8604a63e8f7e64cdd0947ac9838084236153904b55a93fd501419d55a433900d155b6e342ab45d8219085dc67553d21a44c0f494846022484188b5e0d0a42b208ef5a790513c757075e7153a4f3d2d1446c008605117b090c24008b41e61555978742990f8130c51653978179fa042 else (if page < 17 then 0x72c81ff39bce6e7654fbc25bcfd981655fe57fdb8b0729d7d45082ef0bb86fa0db42961bd191171d1f9e10420397e8e02480b202a5d21fcc80f835671ca026520d7210ed4c00016d94d5c65f6604e1aae7bb45312e9595d5d11f567d7ced30700072073e03a7c795f87e7c1a880de03d else 0x4e601d64c602b79d552b446193280e20445ea41ad12fc0613cdc63107502d61e443d10fb13da0710acc7200df34f8c29a0e7d2f01574af50eb82fd0fb43bc25accc4544839506dc1f725b93063cb53c860fd722258929260f203b5d15b7e06d119a0ac18bf1c381ac6dbdbec4bad4e1))) else (if page < 21 then (if page < 19 then 0xd988fd1ced05806f09930c0c3994191d7a33249457030964701d5582bb0c3133281882f7181d16285e350f419c0a511b2247125f4b5de5d7a9d40e1c713ff1c3d82d5ab0bec061d0bc3c19219313a01b7449c687199fa065ba2ee240d96f79b42006ac92f611a09f744594c93c5d713 else (if page < 20 then 0x50a1327813c3650da970e0c257ae2b5c17e0814fc48781cf80f39d190a5c1248c4a02f145e0280df201c76383241c853d8632c325330986d254571b3e54e783158c4f80cdc0d0db9d728a6057a75a83600da4373242c1c225501bf080c2950c6c1e80f8c98c0a1035f4b90cad1d94137 else 0x51b0f5846add0d62313b67f283e97a89f5546a8e7146b9cf60fb971257f546d630511e74391255cb9fcb017005a019584418e007f027d15d0275d0c8c5008b44cd8605c3c7a624581f0161881530682d34295fd95ebd2ef15d43bd622571518701b31c3012324c89014eedcf33366299)) else (if page < 22 then 0x1f985325a097d25f958d6f85c01702dba56f95f2073add131079d0f2ba4b8f1eb9f417355a874f79f4e80d1f957d3df5071ad7b373bdf547b95cd67f3a02574400b074200590e28ad273808fb71c4f2937b9f5e18dc04c048515c4f0dfa137b546946a4f138080f3a4c91186187537c else (if page < 23 then 0x80fda8571c040e5444a7e258d83d8101c733cc601f07ed8be631573d74556b5486171680b4fda3a3d21262e9ead7a7deaa23c545d3105bad59c151a3cad1380318f280320f41027805e3cc174a53897478135956742c0625d3174b183d5184eddeb5859860e7bbc60b2c5584e7d9e043 else 0x24f460cd9571c15955)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x92e24b869c24b892e24b83e424b892e098592e24b892e24b817364b831301c07fb1cfb259006905ec644543436492e005716f05660d9a4b80285ff70fe12fb062e4b802324b87c7436511e05c01835c4f0a964b801911f7096403b0ea008f92e24b892e113d0d143a9251200d1594000 else (if page < 2 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8193064d92e24b810064b892e24b892e24b892e24b892e24b826064b892e24b892e24b8739a4b892e24b892e24b892e24b892e24b892e24b8800e4b892e24b892e24b892e24b892e24b892e24b892e24b8 else 0x92e24b84b0e4b892e24b892e24b87a164b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b87a124b892e24b892e24b892e24b892e24b892e1761167a4b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8)) else (if page < 4 then 0x92e24b892e24b854964b892e24b892e24b892e24b85d424b892e097092e24b892e24b892e24b892e24b825be4b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else (if page < 5 then 0x92e038c92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e172b92e24b892e03ff92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e152492e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b84b7a4b892e24b892e24b892e24b892e038592e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b85c4a4b892e24b8))) else (if page < 9 then (if page < 7 then 0x7cee4b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b87a0a4b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else (if page < 8 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e091792e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8)) else (if page < 10 then 0x92e24b892e24b892e24b892e24b892e24b892e24b84b124b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else (if page < 11 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else (if page < 14 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b806fa4b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8)) else (if page < 16 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else (if page < 17 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8))) else (if page < 21 then (if page < 19 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else (if page < 20 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8)) else (if page < 22 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else (if page < 23 then 0x92e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b892e24b8 else 0x24b892e24b892e24b8)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x9784665e1119684a65a11f968447f01d80bc057ac05e02b005eb01d80bc057d80bc05600bd603b01680af580bc05a02bbc05a02b005f602f01680ae5211f94847652119948447101780a404f9c05e027003ee02f013801f7014809c00f9c05e029013de029013801f08084032011c202100e8066100e80640238404201f008c1010807c0238404201f00cc201f00c8046100f80740230807c03a0198f84763e1198f84463a1198e8446d80ec03e01bb601f00d802fb00f806c0176c07601d00ddb00f8074037d807c03a01bf807403600b8c8447081640420198403e01900bd700f805c00f5c06e01900bee01900b801eb807c032017dc03e01900bfc032017003c20110068026f00f803c00f7807c01e00bbc03e011007cd016807401b6807402200d9a011006802e480a4032009920190088026900c804401348044012007,0x9fc09e609d009ba09a4098e09610933090508d808aa087c084f0822080c07f607e007ca079d076f0742071506e706ba068c065e0631060305d505a7057a054d0520050a04f404de04c804b204840456042903fb03cd03a00374035e0330030302d502a7027a024c021f01f301c60199016c013f011100e400b60088005a002d0000) else (if page < 2 then (0xa784b69c06e02f014009e04a023003b3c0be04f025ed026811401b7409a045006ed02e813408b4409a045006dd028813408b7409a04b022eb027812c0173c09a04b005eb02781340976c09e04d025e902c812408ba40a2049022d9028812408ba4092047022d7027811c00f9c0ae04f023e7027812408f5c09e049023e281940aa045c5026811400b8a05502481168212fa084b68211fa0846682111a0020008203e01e00e0060020c10408104043fc07e02f00fff01f80dc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff01d80bc03ffc07e03b01bfe03b01b807ff01d80dc05f3b097cec25b3b08fce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d7b01d80ac0373708fff03b80fc06f3605b00f8070037019009802d3605b01d807c03801b80c802dc406202d014f101880bc0230406202f008f101880bc053880bc052011e203101780b7101780b4023880bc05a0299784b65e12997847e5e11d,0xba80b920b2e0aff0ad10aa30a750a470a1909eb09bd098f09610933090508d708a9087b084d081f07f107c30794076507360720070a06f406de06c806640635060705d905ab057e0550052204f504c7049a046d04570441042b03c7036302ff02d102bb028d022901c501970169013b010d00e000b2008500580042002c00160000) else (0x2f2171bc8586f2137bc84bef212dbc84a6f211dbc8467f81dc0ae037f207702b80dfc81dc0ce037fe07903b80dee2161b884dee212fb884b6e2129b8847ee2119b88447f81bc0ce02ffe06f03580bff81c40de02f8103e81c40dbc40da04d016fd03881b405bf40e206d026fd03681ac05bf40da06b026f90348124053c40d2049014f903881a4053e40e2069024e90338124053c40d2067014d8425b61094d8423f6108ed8423361088ff02f813c03f840be04f00fff030817c09f840be057027c081f40c205dfa05d0268077e81840ba01dfa06102e8137e81740b601dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c806708164092019f206102c8127c81640ae019c205902b80678814409a011c20510278047881840a204fe205102781278814409e04d,0x972095c09460930091a090408ee08d808c2089408660838080a07f407de07c807b2079c07860770075a072c06fe06d006a106730645061705e905bb058d055f0531050304d504a70491047b0465044f0439042303f503c70399036b033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xe1060828413bc20a104e82470414209d048e0828413a099e1060828413fc20a104f82470414209f048e0828413e09da104f82741234209f04d825f7413a095046ee8274136095db05d8274137b609f04e826f5c16e09904bd0824411a089d1067824411f9e0af048823f3c13e091047e682b412208dcd04e824411b5a09d048823724152091044c081f40e20618103e81e40c30207d03c81c6040fe071020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe13bbf84defe12fbf84b6fe129bf847efe11dbf8467f81ec0ee03fbe85e6fa171be8586fa12fbe84b6fa129be8476fa1198103e81ec0bb0207f03e81eff81ec0b603bfe07b03580efe81ec0d603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606b,0x9c4099509660937090808d908aa087b084c081d07ee07bf079007610732070306d406a506760647061805e905ba058b055c052d04fe04cf04a004710442041303e403b503860370035a0344032e0318030202ec02d602c002aa0294027e0250023a0224020e01f801e201cc01b601a001710142011400e600b8008a005c002e0000) else (if page < 5 then (0x76837419a0c5dd066832c18bb60cf066832fa41920c5044ec832418a089e906c832418bd20c906383175c19e0c9063ea833418a045d5064831408b0006082f81780b80500102000c105e02e01600a00204041820b9058e082e41620a1c105e82c41430106082fc083820bf05081070417e0b1020c041820bf058e082fc1620a1c105f82e40830106082fc173820bf05c8286020c105f82f70417e0bd050e082fc17a0b1ff05f82dc13ffe0bf05b82bffc17e0bb05bdf82ec16e09fff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82def81780bb05902a813403afa05f02f01760b205500ebe81780bb05902a813403aff07b82fc16f7c0b805b82c814c09601b7b02f81700b7059029806dec0b805b82c814c09601b788304162091f105882a4123e20c105882a7041620a9048f882c415a091f106082c415b820b10568246c415a0a9048e082c415a0a9f106082c415f820b10578246c415e0a9048d882bc15a091c105882bc15b820bf05882bf841820a1048f08304142099,0xcff0cd00ca10c720c430c140be50bb60b870b580b290ad20a7b0a4b0a1c09ed09bd098e095f092f090008d108a108720842081307e407b507860757072806f906ca069b066c063d060e05df05b00581055204fc04a60450042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2440231e00f8d006c48026020f10708306020f90708306020f90788306020f90788386020fd0708306020fd0788306020fd07c8306020ff0708306020ff0788306020ff0788386020ff07c83c6020ff07e8306020fd07a83b7fc1f60db05dfe83ec1b60bb8083e41ee0e98083e41ee0f5ff07b835c16ff20f706b82dffc1f20f706bc041e20ef076ff83bc19e0aff1077833c15ffe0f1077833fe41d20c9054f883a41920a9f907883a4193c20df067827ffc1c20df067fe837419a09dfd070837413bc20dd0668277f41c20dd066fe83741b609ddd06d833413bc20dd06d8277f41c20dd06df083741b60cdf90708364193f20d906b8327841b20d7064f0834419a091f1068833c123c20d10678247c41c20d1067e8833c192091f1068833c193a20cf0668247b81bc0d0067832818c08eee06f034019e0c6047013bbc19e08f027ef833c11e04fef06f833c09fde0cf063813f3c19608f027f7833c19604fd1067823c09fde0d1067813f7c1a20cf027ee833418a08d,0xbb60ba10b8c0b770b620b320b020ad20aa20a720a420a1209e209b209820952092208f208c3089408640834080507d607a707770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b10282022c01d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x2a014609c0140072d814609801b0062a01460980140063f814607e009fe028c0f8013f805181e0027e00a3038004f80146060009e0028c080013ba05180e80276c0a301b004e8c13801c009ff028c12007e0087e028c12007c0087c028c1200780085182400e6010f005182400e0010e005182400c0010c80518240090010ba0518240074010ae051824005c010ac0518240058010a80518240050010a304f024003c010a304e0240038010a3048004c021c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7a40d3c2061df02fee81776c0b7b2059d702bea8157440a39a04dc9024df80fef407b72039b1018d780beb405b52029a3011d080867c03f3a01d9b00dcc80665c02f2a015,0x8aa086e083207f607c707980769073a070b06dc06ad067e064f061305d7059b056c053004f404b8047c0440040403c8038c03500321030b02f502df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x1f80ba05181f0075f00ba05181e0075740a303980ebc01740a303800eb801740a303000eb301740a302600eb201740a302400eb001740a302000ebf816c0a303f00dbf016c0a303e00dbe016c0a303c00dad814607301b7802d814607001b7002d814606001b6702d814604e01b6402d814604801b6002d814604001b5d02d814603a01b7f02b814607e0177e02b814607c0177c02b81460780177802b81460700177002b81460600175d02b814603a0175b02b81460360177f02b014607e0167e02b014607c0167c02b01460780167802b01460700167002b01460600166602b014604c0166002b01460400165d02b014603a0165b02b01460360167e02a014607c0147c02a01460780147802a01460700147002a01460600146602a014604c0146402a01460480146002a01460400145d02a014603a0145b02a01460360145602a014602c0147f028c13c07e00f7c028c13c07800f70028c13c06000f66028c13c04c00f60028c13c04000f5d028c13c03a00f5b028c13c03600f57028c13c02e00f56028c13c02c00f54028c13c02800f7f028c13807e00e7c028c13807800e5182700e601cf005182700e001ce005182700c001cc8051827009001cc0051827008001cba051827007401cae051827005c01cac051827005801c,0xed90e9d0e610e320df60dba0d7e0d420d060cca0c8e0c520c230be70bab0b6f0b330af70abb0a7f0a430a0709cb098f0953091708db089f0863082707eb07af0773073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d301a40168012c00f000b40078003c0000) else (0x1740aa045b2055022f3009db02bfd01e8077e80f405be80b403bf407a03bf407601df407602d8203d01df901c806790148066080e4053c80dc033d404be8057d012f5019e6025ec06e033b4052025e806402bb009dc0275806c017580340173802400f1401a0058a009002cc0176007dd86d9fe07e028c0fc07cfe07c028c0fc078fc07c028c0f8078fe05181f80e7f80a303e01cff81e00a303f01c3f01e00a303e01c3e01e00a303c01c3c01460730387f038014607e0307e038014607c0307c03801460780307803801460700307f033814607e0277803381460700277f033014607e0267e033014607c0267c03301460780267803301460700267f032014607e0247c03201460780247803201460700247003201460600247f030014607e0207e030014607c0207c030014607802060028c0e6040f0060028c0e0040e0060028c0c0040c8060028c090040fe05d028c0fc03a,0xaa10a800a5f0a4b0a370a1609f509d509b40994097409530932091208f108d108bd08aa08970883087008500830081107ff07ed07cd07ad078d076c074b07390728071006d40698065c062d05fe05c20586054a051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d30197015b011f00f000b40078003c0000))) else (if page < 10 then (0x1c50268127f41f20f5f3051f5828f9c147ca0a3fb06f836f741b609bfb06e836fdc1ae0c7d906b825fdc1b20d7f506a8317741aa0c5d906a8317c81b40d606a024b6c1afb60d5d706af203501980c80628212f415a09dfd06082f70417a09dc105e82b6f41760adc105e82efe41820b9c105c8267041720a9f905c82dee416e0a9c105c82dfd01780b80590290129ea095f505ede82e6cc147560a3a7051d2828e8c1274608ba3043d18217e81e40ebcc067ec0e7dc0e7ec0de06bde06d035f7033809f7819c04f9408a025da065022e90328117981af9819f98197d817c0b7ec0ba05bee057023df02b805ea811402bd40aa045,0x79d077a07580743072e0719070406e206c0069e067c065a0638061605f405d205960581056c0557050e04ec04ca04a8048604640442042003fe03dc03ba03980376032d0318030302ee02d902c402af029a02850270025b02460225021101fd01e901c801a70186016501440123010200ee00da00c600a500840063004200210000) else (if page < 11 then (0x72c38b83980cdc58dda0e403270236c83680b5bb0d860da02d6d835783500a9ac0d0e0cc026580049022810c084009002800c004eac74107801c3ab1cb41d406ad1065d0640123b51d041e4072eae0f203971419c040e28138081c08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698aff7e04001fc0fa06e02f00ec06f7e04001fc0f407602780fb7018209d04d0266fc08003f81f40dc05e01f00ee2007102680bc040011007003280080038810407c03c01c00800237c08e01fc0fa06101d808003a01aee05d82c015e0a60477303581900c70434001f80e106f03681b00d40680333e41e40e106d03641250006102f01600a003e010007c03400eff079037c1a80cf0494001820be05e02dc140040b082000f207602c0080032016e28334193c20cd0580274122088b002000c205e02e0140041e40df06a033c13e092b001840bc05c02c01400417803c81d80e807102c00e2fc07f03d01d80dc05e01f5800f207103081780b005001078030011408604201c00817004001c40dc06c0278134061f00c105181e0083d00e2e0a3f8074836418a0a8051fc03dc1b20b6051ef835c1700b705180db5814609e04c025f5816c0a304c025e000e106f03701a80c50518280123f80f807a8350147aa0c505e02e0147c20de06e03601a00c1,0xf8b0f590f270ef50ec30e910e5f0dec0dba0d880d560d240cff0cdc0cb90ca10c890c710c590c410c290c110bf90be10bc90bb10b990b810b690b050aae0a720a0e09aa093908c8087f084307d20789070c06c3066c060805e5059c054504fc04a5044e03f70393033d02d9029d0278022f01f301aa016e013200c1008500490000) else (0x5b024006c010f2070837c1a80cf0494001fc0fa06e03601780b604d01f4001fc0f407103701b00d005e02800fb8a0bb01dde010007d03c81d80d0038fd07a83301900c50424001fe0e106a834019e0c5c805402601120860424e817407a01f00ec05401a8003841bc0d50680316000f107703b01a00a9e2819409b4003c81c408203b00f8046740ba01f00ec07202a00d702358f883901a80d10678314109c80d40660314152091044eb02781300970436602e814609e04e0130037dc0be05782a814c08ecc04e024011a08a04268033014009c04882381140880426782f81600af055029bf81f40f204f02680ec06f7004001fc0e206c02781340610007903b01840bc05001b807c033920b0050024411c08cbc05802b41540a40466803201600a8050026012208c0425c0100071037013c09a030016fe83541780b805902901337c04001f40e806c02e00f2fc08003f81cc0dc03eeac71707503980e206f017e082741340990466ec357eec361817c09e01f80030417c0bc05c02440817803e81e40e204900cff03c81c80e206e03401900bc05402800f8076030011004a000fa07a03a01c40dc06c03400f006130058022009004001a00a0030012000fe07a03b01b807c03c01d80a80350c02600b002000d0050013341820ad0518247a81b40cc065822b6817409e04d822bf81f00f7073035a2e07202d01580a80128681c80b405602a004b1b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040cbc63505d00eae8169c13c01ee046ed07001836d1abc1ac0d402b01536c1b0c1ac056b5057f04e0072d415fc130018e8071507503980d4066,0x12f712c8127f120f1192116f111810cf1078102f0fd80f8e0f440f210eca0e730e5b0e050daf0d730d1d0cd40c8b0c1b0bd20b7d0b190aa90a600a1709a7094308ed0896084c07f307b7079f0760070906bf06020585051604990442040603ca038e0352030802be028c025a022801f601c401920160012e00e200b0007e004c0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2000e106f03701a00a08003841bc0dc06c034230058010006402c008dc05e028013a0940465e028013a09a04a0233e01ec0a304b00e40335c09e048023c114086e805c02a414c0a40447402c01520a60520223b01600ad0550290119f80c005e82e815809cec06e034019a0ca0464001f20f607a03601710007c83d81d00d805c7d03781b80db065026a000ff07d03d81dc0de8003f41f40f407602f2000fd07d03d01b80bcf806c83581a80c804c4a00d00300148098011f80dd06d035019809cfc07003741a80cc04e6802c012208e0460223b81600af055029811d0007883b81d80e80684001c20de06e0360141d00d8068032418c088d0058028012208e04468028012208e0460223401600a00488238119a00b00500244118088e106f03701b00d00504001c20de06c03401410007883b01d00d00584001e20ee07403401610007c83d01d00d805c6402601200890430212000ff07b03b81bc0be8003fc1f40ee06f02fa000ff07d03d81bc0bede05f028013e0960476f028013e09a04b023b7817c0a004f826811d700b00548298148088f807803a41cc0e40647803a41cc0e406402a3e01d20e6072032015150098048022410c084fc07803b41d40e40667e03b41d40e406602b3b01780ad0550290119d80bc05802b41540a4cc056027011a08a0426602b012008d0450213f01e00ed0750390159e00ed07503901980acfd07d03e41b80c18003e41d00d506282e23006102b80dc0400190044001f40e806b01d80c005a024fe079030814006e01f00cf1416e037cf06082dc1600af051d7e049022810c084,0x124a120011b6116c112310da109110480fff0fb60f6d0f240edb0e910e470dfe0db40d6a0d200cd70c8d0c440bfb0bb20b690b1f0ad50a8c0a4309fa09b10968091f08d5088b084107f707ae0764071a06d00687063e05f505ac0563051a04d10488043f03f603ad0364031b02d202890240020401ba0163010000ab0088003f0000) else (if page < 14 then (0xf807b83981ac0b6fe07e03ec1d40bada05d027013608aba04f027013608afe07e03ec1d40dafe07d83a81b40bada04f027013608afc07d83a81b40bad605b026012e086d404e026012a084fc07c03d41c80d4f106782bc146091d006403141820a004c025c12208e0465d01e809e03b01b807c03a019b002000c205e0278124040019bf01fc0ec06e02d813c07c03b8c01a409204501c0080032014de06d028c14009f04e025811d0007f83841b00d4068028c1411802480e004001900b0052f008003c81d00be05701c5f010007d03a016c07601d8e017007802000e8050017a00c906082a41400910475f80fe07a03b01c40bc03e8c016007001900b00500117804001e40ec07402c00e2fc08003f81e80ec06e02f5f010007d03d01d00d803c8e017007801d00d00500192e03700f806002f013003ac008003081780b00500104b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240044400a0020008803801800888014006001100700300117e04001fc0ec06e02f00fa3c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01800bc0540260075c00e206e03601a00a0030b802000e206e03601a00a17004001c40dc06c03400c2e008003881b80d805001847807c02000f806802c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044001fa0f1077033c19a0b088014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e017007802000e80680291c02e00f004001d00a0032dc15e0a9052024411100070837819a09d048db828013a09904b0223f817e0ba05b02b813dec0de06c035c18c096,0x14a8146c143013f413b8137c1340130412c8128c1250121411d8115b10f8109410300fcc0f690f050eae0e570e000da90d530cfc0ca50c4e0bf70ba00b490af20a9b0a4409ed0996093f08e80891083a07e3078c073506de0687063005d90582052b04d4047d042603cf0378032102ca0273021c01c5016e012500db009200490000) else (0x1c08d5e0d702d0153f01e00bb05802b4147f80f007503901780b005682a81495c0ac0518240082031bf00b805182200f2069024df805c028c11007903881a7c01500a304f01e40d201ebe02000fa07a03c8170079d00dda0a3fc066028c0c205d00ef0028c13c090010807776004ff81f00f70730367d01820a304e8266c00248114086042013c03e01200780123803c01000740340190065f810007f03b017809e037017f1427407a01f00f007603700d4d816c07601f00e006e032003c001820be05802800811e01f00dc03e01a00c804401d2c02680f005e02d01500a6c20ba04001f40f405c01f00ec0557c0b805b828c12c0369401a00ce030014804400f0007083701b00cf050013ef008003c81d00e204900cfd03c818409204500e8066e0080038813c09a02f016c700b803c00f807403200c8e013407802000e80680297803f81e40e204901b8066f808003e81d00e206b01de082f81760a905002440812c01e00c005a02a008801620049018008002200e0064bc09402a00d003801800b9481d80dc068033811804d7103d01b80d806b02500aa5e07602f01600ae04600b5fc0f406e03601ac09402abf81d80bc05802b811802d7d03d01b80d806b02500aa3a07a02f01700b604a00d5840f405e02e016c09401ab081d80bc05802b811802d1c02e00ec04001f00e8052fc07f03e81c409e03b00fff03e017c0b805b828c06df60ea070837419a0baff07883841aa0cf062c001e20ee074034015bf20e106f03701a00a08c016003e019008801e000f10770324152091ba457f05b027006c01cec05782b414809d048df00fe07d03c8170077820be0548274122040bc01f40f206102480a6000e106d833c19a0a09600ec05e02d01480322c05601b006002e006b604f026012e086,0x1469142a13e11371132812cf1276122011c911a4115b111210fa10be108210020fab0f470ee30e7f0e350dd10d7a0d090cc00c690c120bbb0b660b0f0ab80a610a0a09b3095d090608af0858080107aa075306fc06a5064e05f705a0054904f2049b044503fc03b30369032002d6028c024001f701ad0164011a00d00086003c0000))) else (if page < 16 then (0x7a02f01700a304e0263880a3f8070028c10207d038f4005181c40d4069014f4107c028c0f1d00b7054828c1235c0a80518240082031e046af03c81680b2019f807802dc1600a9051fc02a014609803c0044013f00e0051824010207f0087c03801580a304081fc059fc0f8070028c102041e046af0be03f010007f03e81d00c205601ddf010007f03e81b00b803bf006002000e80680280110070030011fc0f0070028c102041d5c0fd051807402200dfc05181f00140060027c03c014608103f8107c41760ad0518232b00dc04f01f00f007603001780b404001d005f4038a828c0e206f017fc828c0320110050026c0028c0320120088028013f00c805c02a41460980487f03c01460810308107c01800ae054028c063800a805181c406202fac051824006202f014d702b01500a303880c7e01e00b805802a41475c0a805182400e2031d5c1c5032eec02d01580a98d816c0ae01b00bac08270039604130018d5c0cc0265f805600b2fc02a0051ab819c04ed840d402a65c06001032e02e80758d016c036c680ae017490240114086042004802000a00300138b03901c006403075638b828c0fe06f017df8054028c120019004e4028c12002900c80274303e41520a300c8044013bb023006102d00dc04001900458005182400215501140860427402e01520a3048eaf05181cf81828f57835014607f02f815003fd041f80a303e70235781680ac054d90518278130097e106d03641920a3,0x10cf1086107010270fdb0fa90f6d0f240ed80e8f0e390de30d8d0d440cb70c600be50b9c0b500b070abe0a8209eb099f095608fd08a7085e081507cc0783073a06f106a806830651061205ed05c805a3057e05590534050f04ea04c504a0047b03fe03bf0373032702de0285021f01ed01bb017f015a014200e900b70078003c0000) else (if page < 17 then (0x3f01c00da06a02f014009d04d02501237e8ba212805602a006e03001300231a02b8150037013e362e882b8150037013f903841ba0d6066824b1a02b815803b015de00fe07d03c818406e019c680c105880b80599a0bc05802b41540a4d6065d0e28130091ab838a04c02476038419e0cd06502741191801c00800320130044001f20f207083701a00cf050024afc08003f81f40dc05e01d80be3806102680f004001d00a0032000c205e028013407802000e80500190006102f01600a0038010006402c01488013c092030010006402200e88014009e030016808002200be046af009f0235781cff81f80f90518243c419e0c1057828c13f5c0a3027804401ffc0fc06082ec16e0a3fe07e03041760a304ffc83c41820a9051f883341820ad051fe03c01820b0056828fa01c5414607f037813e000e106c035019e0a30507f03f01820be05d828ef808003e81d009a04501e0037f01800a304876b07f83f01f00f107703841bc0d006682a41470007f83e41dc0d4060028c08003fe046af03f817c0a804f8f016c09e03e01d808003e00ecc064028c13c01edd811e05181780a803e010007c03a0120070013f01980c805181f3811abc0c205f02a013ff81f80be05d828c13b60014602b009003400de20b8054828c111e20c9054828c1334609003280428c13c04c024007ba083f814607ee800a303881bc09ffe0bb051827c13b00070837819e0c9051828013b500a302601200516002200a3028013c060020009004401160014604f009004401e004d5e118051816807002000c8050011fe0f905f02dc147fe0bc05d828c13e09afc05181f0098048ff06782bc14609f88013c0600200088030011ec0be05c02dc147fc0fc05f02f01760a3,0x13ce135112de129f1253120a11cb1174113510ec10ad107b10250fdb0f6a0f060ea20e250da80d440ce00cbb0c960c5a0c110bd50b8c0b430b070acb0a820a3609df099609320903086907f807ac0748070c0672063605ea05a10555051904dd04ae04720440040103c50361032502a5024c01d9019d0154011800dc008500490000) else (0x580051806c01a006fd07882b41520a3d506082f0146078fd07882c015a0a3f605f02dc146096cc0640300146040d5057028c05df00d505181e3641ae0b805b828f841a80d1067828fe014607802af002400c205e02c014009a045010006402c0110070022e20d0056028012208e03400f007003001680a80520109702b80e406e03200f806e03001780b402400e0025c41a00ac050024411c06c03400f007003001680a6fc0fe04001fc0fa06e03201780a803e01b80880256c0a803c813c07c03701800a404001f00d0064011740ae03d01b807c03b01800bc05a02a0070032d810007f03b01b80bc03e01c00dc0640168003881b80d805001f00c005e0260074001f40e807103580f8076030017803a000fe07d03b01b00b804f01f00eef016009e03e00f806402c0110047f03e813c07602f016808003e01dd4067830417c09f04b02481230007d03c819c06e0300148092fc08003f81f40ec06e01f00ee5c03e01d80c005e026008802e3c05702780f804001f00c803afc07f03c81c40dc05e01f00de3805b026808003a01a00a0046c008003e81840bc05801000763c05e01f00ec04001f00e803a000fa06102f014003a0190064b80e206b01f00ec06002f0074b80dc03701800bc05201f0077d03c81c40dc05002480c00336004001fc0c20580278124041820be05c02bc13a0910204780bc03b010007c02c00e88014005a02000880380112803c81240600290120022f008003e81e40ae03700cde010007f03c81d00d0037dc06c01d80dc05e02d014ed82f81780bb05902a8075f20f207083501a00cd060827c124060dd807f02f815009f28038812407003001680a4033fe0fc07c830414607c01b4001f20f2070837819a0c104902440c1fe0f906082dc147d58e2e0ea07301c40de04fdc05e028013a0990466e02800f806002f013008002200e0045c00e206e03601a009e0490187a03600f8076030016809003e00bfe06602b00fc07d03881b6000c205e02b814006e02000c8052800e006002000c80580280110070023c81c20d605d828013a0920465f02dc15e0aa054824411d7e03f81e80dc05702780f806fac01980c005601f40da040,0x18cf18901854181817dc17a017641735170616ca168e165f15ae14fc145713b2130d126911d2114810cb104e0fde0f6f0f000e9d0e3a0dd60d720d0e0caa0c460be20b7e0b1b0ab70a5309f1098d093708e00889083207db0784072f06d9065c061d05b9056304e504a904500407038b032702b8026201f20176011300bd00590000)))) else (if page < 21 then (if page < 19 then (0x5e02c00f806e02900f806402200ebc04901f00ec06e02000f80740337407d03700ec06e02f01680a4029e00cf03f81f40e204f01d80bc05b780b003e010007c0320160070022b80fe04f01800bc05402000f806a3e0ac01800b405402000e80680197007c03c01b807c03a01a00c803af812c04001f40d603b01800b7e41e20e106a033c1920a00495800fe07d030814009e04d0104001e40e204901800a4040019f206d833c1820be04f827411d00079033815c09e02f0148067c81a80cf05f028013e09a0477e83341820bc05682740f8041be047010007d02d80ec04001dfe07d03a01c40d804f01d807ec007f03e818409e04d0104a006e0300148090032007aaa0f2078027812407000f55507903c01c009203801825003701780b4052019008ca00e204901b80bc052011be01fc0fa07403881ac0791001780b404001100580223803b0100074032011005dc00fa07103701a00a00308e02700c205b01d80740338d8aaa0cc05b0248098036bc01fc0fa07902c00e006f0007c83a01b40b70518257fc1f20d605c02dc146098be02000fe07d03a01b00771c03e813405a02000e8052f808003e81d00c205b01dc600b005701b8080032014aaa0fc07002480f8060be01f40f40710308136aa83f013c09203e007a300570248080032007aaa0c0057024808002ebf45a707802a00e0028f006002b01500a3018f0235781840be05400ffc03c01820ad054828ff01e00c1056828c123e20c1054828c130090f905802a41460980487c835c17c0b7051827ff01f00e0060028c103fe0f107603a01c20cf8c016006e01f00e8067f81f80f8060028c103920c506082741320969400dc05e02d0148023e41920a905302901117803f81f40f204901bdd204c0240030010ba409e04e00780395541fc0ae03f00baaa833018004c02055507f02a00fc028a304801c40a204f,0x155f14f01481141113a1133212c2125111e2117e111b10b710540ff10f8e0f2b0ec80e640e020dab0d540cfb0ca20c4b0bf40b9d0b460aef0a980a4109e80991093a08e4088d083607df0788073c06f206a6065c061005c4057b052f04e6049d0454040b03c20379033002e6029d0254020a01c10177013800f900ba007b003c0000) else (if page < 20 then (0xbe02000fa07a03c813408a03cbc02000fa0790340160071920c505c02c01520a60525401c40d005002780e006e02900f806402200e8801c40a0029010006402200ed6065d0e281840a204f8e017004001d00d003358197438a0558003041780b8058008403e01d8c016007002000c805000f9c0b0050027812406002f01480232e02e815c0ac015c001fe0fc07c83a81bc0d705f02ebe41e20c105f02f01700a0048cb807c03b01800bc05a0260077203501980c506082c01520a605202465803b01780b4048011005eae0e2801758197438a0d5cf05f02c015e0a3ff07e03e41e40f007703901c20d4067830417c0ac04e024812004c0087e03c01820af056828e2007102680bc05a020008803bf01e00c105682a41470007f83e41e40ee06a033c1760af0494b00fa04d01e00c005a02900658410007d03a018409a04501e008003a0148003f81f40e806e02f013407c03be8071507802b814607f03801be5806c01e00c005a02900658010006102f015408a020fe057028c0fe0710378193811abc2c008003e81840a004f01000677601840be054027ce817407f03e80f807803b01900ab1a02d815c0a8013eec03f817c0a801fdd806102f815003ffc0fc07c83c01820be057828f641ae0be050027c11d10038812406002000c804401d0007903841bc0d806b030413a0928003fc1f80e106d03601a80cf06603278813407802d01480800320118003c81c20d4067832418209904944018209d04d026412c030010006002200e90037014007c03701780a4040019008803a400dc05001f00ec05e02d010007402200efe06102d80f807803b015008003a019a004f01c00dc06001f00c8050022008e046af0b001fc0fa06102f0140040019b00110051814005e02d0100048022008f004001f40e206e03400e005a0290045701b80a003e01800bc05a020008802e000e206e036014007803001680900190007903401840bc05001c00800320088003e81c40dc05001f00ec05e02d0077102e013407802d014808003a01aa003c018007c03a0140088038017f40a004d018008003a014008803a000fe07d03a01b80d805e01d80de000fa07403081780b605001d8083811abc23006102d00dc03a01900b58008e028c05a02000e804801a006,0x19d81974191d18c7183017cc17801736170416a0164915da159b152a14c7146313e6138f136a133812fc121711ce116a112110a3103f0fb40f440ede0e870e300dda0d5a0d1b0caa0c6b0c2c0bed0b8a0b410add0a6c09ee098c091b08900806077c07000684060405840507048a040d0390031302a4023501c6015600e600730000) else (0x7400bf028c10007f03e813c07d70056028c10007d03881b80da04f01800a75707142e00ac04001f40e206e02780c3e01e00c1054828c12397414606a0337d03041760a304d00ebf01f20e106a03301820b705182831a02d815c0ac05401a007603801800bc01dfe0fc07c83501820a3050027c13a098fc06082ec14609f04eeae0e285c010007103701b009e030bc02000fa079038819c070027d5e17005182000fa07903881b80c80500187f83e41c20cf0518280123d0014608003f81c40dc05002780f806002f0077e028c0f8071028813f5414604c02465d0bf03f814608003e813c07d7e014609d04881f40e206dfe07002e814608003e81c40dc06002780f806002ff907402a4146091b8038014608003881b80d804f01800bf8014607f02f813ffc1f20e1068033c1460a0b0011e051817807c02b013808003e0120070013761b0c23c0a302a013c07c02000f807402400e0026c308f03f014607c02a013c07c02000f807401c0048003e41c20d4067828c140060e8012e051813c07c03001780a402560014604f017804801e004b0012e05181b809e03e01800bc05401200274005181bc09e02fb0012e094028c0f206702780f806002f0148048009d00c1054828c123ab838a0d5b0014105180f007003001780b405201200880138a08003c81d00e206701f00ec070037017eaf05181a80cc064d5c1c5030814409f8d016c0ae05402000fe07902f013c02d0006102f014009a02d00e8066780ec06e03001780b405201f0045d204f0270042019008dd204f02701300900108062e90260120041010807ef017007c03c01d808003e01d00700331a030417e0360174001c20de06e032418a0a0d5c1c502ac001fc0f207603a01b80d005e01f00df57071422004f01780a403e019008e5c31a04b81820bf05601b807c03001780a403e00ed6065d0e2819758197438a071028813f58197438a051027804620050018007402200e0044600b00490148080032014d6065d0e28016d810007f03701840ae05001f00e006e01f00ceb032e87140bc03e01d80dc03e01d00cfd02f81760aa04d00eb841bc0dc06c033c13e091e046b032e87142c008003e81840bc0500104001fe0fc07d83841bc0d806a033c1980c9,0x198b1925189a181a17d1179f175616e6165915dc1593152014bc142f13d9133f12f612c7126112081164112810aa106e10180f7e0ed70e300dcc0d590d000c730c340b8d0b510b2c0a920a0709c80989090908a6083707eb0792074606ca068b0634060f0592051f0478044603fa03ae0357030002ce023701b7016e0118008b0000))) else (if page < 22 then (0x57028c12004f017804801e004fc070033015c0a8051827412208003e8186000fa079030817809e04d0168067f01e00e006a030415c0a8051827412208003e818409a019b002000c205e02e0140033f80a3020e8033416009f04e824411dbc0dd06d835019e0a3050027c13008ede06c835c1460a004f827011d0007083501a00cf051828012208e046c001c20d4068033c1980a3050024411df40bc05d828c135dc0d006783241600ad051828013e091f106682b4146091ae051813c03e00ff907882a4146091db05d02d815c0ac054028c13c09804801b809e03e018008003b6c0ae05602a014609e04c02400dc04f01f007b1a030415e0a300f806402ffc0fc06d03041760a304f0273f01e20bc05c02c01520a304e0247c41a00c10500244118088e820fe07e028c10007903701b00bc03e01dfe03c41c20d4064030414609e04eff83c41820af051c001c20dc06a03401460a004ff883841a80c1051828013e09d8003c41c20d4051828013e09df106082f015a0a304e02432e836c146056ff078835019e0c1051827c123fe0fc078835019e0c1058028c13e09d8003841bc0d406803041460a004cf142000fc07c83841a80c906082701230007f83e41c20d4068028c141dac1fe0fc07c03c41c20de068033c19a0a9051f883341600ad0518246fc04702300f106a02c014609102680f007002000f8074032004f106482c01520a3048eec361960023c0a302a013c07c02000f806402400e00247807c02000f804c01dab838a16004001f40c204f010007c03be20ad0518274123abc23c0ae05182700b404f02400f804001f00e0067f01f20b705182435784a014608003e81e409203c01c00c005e02d014eae0e284a016c04c01800bc0520248003841a80d006783341900c1051828013b60025c12c09403f81f80a302780f807803801800bc05a029009580097028c0dc04f01f00c005e02900900280094606a03300172e828c0de04f017ff836c17c0bb055027c075fe0d705f02dc14609f9401e40ce03801800bc052024bf03f81e00a304001f40e004f01f5c01f80f005182000f806e034013c061f80cc05c02c014607c0147c03c01820af054828e5008003e81e40e206701c00c005a029bc02000fa079034015c07100070835019e0ba056028c14008003f81f40f207103701a0070030d5c1c5028813c023abc1a80be05d828c13e07f03e81ec0a803a,0x1b531af01a6619f6193818e118bf186917ec1789170b168d165115d41598155c1520145513be136513021292123c11af113f1103109f103c0fd80f820f500eed0e700dff0d810d1d0c830c3a0b6c0b230a6f0a2509a5096908c2088607df076c06e106130579054a050b04b5046c04080397031902c3027a01fc01a500cc008d0000) else (if page < 23 then (0x3fc1f80f907a03841aa0c105e828f401820910470230111fe0fc07603841b80d406403041580a30487f8304146040008803e000c10548274122040fc07803701820ae05602a014609104001f40c204c00e7802000fa071037012405a02900cff83841bc0dc06a03401900c10518260122060ff07e03e41e20da06a0304147fe0f907883841b80cf06683041460909601f40d602f01680a7fc19e0c105782a4147f40e206e03401400600290130023f01e00c105182000fa07903881b7f01f00f006082a414607d036db02b81580a8051827810007d03881b80da04fff067830415e0a3048f802b014607d0368137f01e00c105702a0146090018f56078028c120051027f883b01820ad051df41f80f0060828c10007d03c81c40d80300167e03e01e00c1057828c058028fc07c03c01820be05181c4063780b803f01e00d5060828c10007d03c81b3e01c20de06d83501a00cd0640304131e80c105f828c14209c04c4001fe0f807703841bc0dc06a03401900c10588263f0146018cba0fe07e038014608002c012007dc08d5e05f02a013c03f900c105c028c13a091046eae05d028c13c09104682000fa0610278133c41c20c8060828c132040ba05b028c0fe07d037013c09203e01d80d805e02d014ff03f01820a301f80dc05f3609703f81f80c1057028c0dc03e01b80bc05a0290024a009203701800bc05a0299703fc1f20c005b82b81580a30370100060004c005181f40e204902000b4053d58e2e65d2c003f814608003f81f409e03e01800bc0520120025701fc0e406e032012406e02f01680a402400e0024041fe0f1060028c0fa04902000bc05a029f0057028c0de04ffe05182440de040ae05181fc0de04fe280a3fe078038014608103ef803241820a90518246b810007203881b80c805002680f806e02f016804801c004bf03f81e00ae051827810007f03e81c009fc541fc0f005181bc09ffe0cf06082b01500a30188046000c10580274132040ff06082ec14609a01d66831418209d04d0267fc1e20ec068033c1820b0ae05602a0146031008f8838419e0c9060828c1337e81580a803880c40237c04001f40e806c0268077f01f00a304081c40c30007e03841b00d4068033014609d8003f01e20ee07403401980a3,0x19c219521909187f183617ec173b16cb163415d11554150a14c1145213e2137f12e8129f125611f311a7116b10d31070100d0f820f050eaf0e0a0de80d750d290cd30c460bf00b3f0ae90a3709e0094808e50817077306e806ac06700634061c05d3058a04cc044103f50392034802ff02b60260021701c10175011e00d500640000) else (0xd5c5a82c015fc38a10007f83f01e20ee07003781820a805182400f2060028013c08002f01480640240110070023fc1f80f9070030414607d0307f83f01c00c105182440fb840bc05c02b814007002000f8064029fe0fc060828c10007d,0x2e8017e011b00c500490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1477 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9460 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000100000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000019002400140000002000001080001000002000001000180010000820002064100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9461 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9461 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9461 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9461 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9461 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9461 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9461 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9461 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9461 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9461 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9461 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9461 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9461 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9461 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9461 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9461 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9461 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9461 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9461 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9461 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9461 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9461 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9461 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 5, refAt (1472+i.val)<9461 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1477) : refAt i<9461 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9461, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1477) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9461, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1477
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ef014dc0a04053704e9014dc191c05370293014dc18d405370661014dc08dc0de101ed83fe807b615ea01ed82b3807b6057e01ed8198807b6168e01ed8182807b6069601ed827a807b6059201ed814f807b60e3601ed80f680a6e098e029b849080a6e104a029b838980a6e0bd2029b82ee80a6e04fe0b7080f6c1ff403db0af500f6c159c03db034b00f6c1c6c03db01ed014dc14140537029f014dc0b24053702bf014dc2d1c05370305014dc0a6c0763052901d8c2c040763051101d8c1b6c07630b0301d8c280407630b4b031940a6e03da029b83fe80a6e15ea029b82b380a6e0696029b838d80a6e053e029b816480a6e057e029b85a380a6e060a029b827b80a6e09ea029b825480a6e09b2029b831180a6e1232029b831d80a6e04fe0b4880f6c1ff403db0af500f6c159c03db034b00f6c1c6c03db029f00f6c0b2403db04f500f6c12a403db0a5100f6c04bc03db0b6f00f6c080c03db04d900f6c0ab416d9000585c080016068e000585a380016060a000583fe8001615ea000582b2800160ace000583c5800160bc2000582b0800160aba000582ac800160aaa000581a58001609ea0005825480016170a000583fd8001603a2000580e780016024a00058002807b60f2601ed8410807b606c601ed81af807b60a9601ed844c807b6159e01ed8164807b6124201ed82a6807b60bfe01ed81ab807b606a601ed82a7807b610f201ed82a9807b60aae01ed82ad807b613b601ed84fa807b60abe01ed82ef807b616de01ed8562807b6021601ed8097807b609b201ed82b6807b60f3201ed8423807b606aa01ed83e2807b610fa01ed84f5807b600f601ed85b5828d2025f07fd0097c14a4025f02c3058040016168e000583fe8001615ea000582b28001609f60005802880016000a012f8216804be085e012f82b4804be1132012f82b8804be07ce012f83b7804be087e012f82db804be0abe012f850f804be1476012f82ad804be0f56012f82ab804be0aa6012f8097807b60b0e01ed8085807b6024e01ed800f807b6026201ed833d807b60f2e079a8097c13ec025f04af0097c1ff4025f0af50097c159c025f042d0097c15a4025f05710097c1dbc025f05b70097c28ec025f052f0097c1594025f0a1f0097c26f4025f04cb0097c2de4025f01070097c2d1c025f00510097c0c14025f04b30097c12c4025f04ab0097c12a4025f02d10097c07b4025f05210097c04bc0537029b01d8c1994076302a901d8c104c0763063701d8c216c0763067101d8c0c5c07630845058b40a6e0ffa029b857a80a6e0aca029b827d80a6e085a029b82b480a6e0ae2029b83b780a6e0b6e029b850f80a6e137a029b808380a6e168e029b802880a6e060a029b827b80a6e09ea029b825980a6e0962029b825580a6e0952029b814d80ec6063e03b1842d80ec60c6e03b1831280ec6062e0628814dc13ec0537042d014dc15a405370571014dc1dbc053705b7014dc157c0537055b014dc155c05370553014dc0144053707fd014dc0d2c05370349014dc104c0537086b014dc09d405370273014dc0b1c05370681014dc1e6c053703030474407b605a201ed827d807b6095e01ed83fe807b615ea01ed82b3807b6085a01ed82b4807b60ae201ed83b7807b60b6e01ed851d807b60a5e01ed844c807b6099601ed85a3807b6060a01ed81a5807b609f201ed8255807b6065201ed8088807b60cce01ed8332807b6082601ed825d807b604e601ed8340807b60e0201ed8121807b604d601ed84f3807b603da080a8002c2bd4000b0b790002c1ff4000b05650002c041c000b0b470002c0144000b03050002c159c000b034b0002c13ec000b04f50002c12bc000b04ab0002c12a4000b0acf0002c0b24000b09210002c1884000b0005014dc1adc0537005f014dc01f40537012f014dc049c0537029b01d8c23c4076308eb01d8c1fdc0763037501d8c0f5c076303b901d8c14bc076305df01d8c1eac0763076f01d8c023c0763043f01d8c16dc076309bd01d8c291c0763058701d8c157c0763052101d8c0c740763055b01d8c0ca40763011101d8c18d40763055701d8c1054076304ed01d8c0b54076309b901d8c192c07630333032c40a6e168e029b802880a6e0ffa029b857a80a6e0aca029b808380a6e16f2029b856780a6e0ace029b816480a6e000a029b835b80a6e00be029b801380a6e0696029b83c580a6e0bc2029b826580a6e1132029b814d80ec608ce03b181d8818360c16060d84ed8183611f6060d8479818360c1a071982ab81c6609a20719826681c66011e0719819981c6614e207a68305c22640c1707fd0305c2bd40c1705670305c0b240c170acf0305c2d1c0c17034b0305c13d40c1704a90305c177c0c170b6f0305c2b140c1705570305c1e8c0c1707a50305c26e40c17008f0305c254c0c1706590305c1ec40c170333038c4049e020e012780288049e021601278093814820763089901d8c2d1c0763078b01d8c17840763056101d8c15740763055901d8c1ff40763055301d8c16640763055701d8c182c076309db01d8c2b1416dd029b844c80a6e168e029b83c580a6e0bc2029b83fe80a6e0f5e029b81d580a6e0aa6029b830580a6e0aae029b84ed80a6e158a0b6e8002c2d1c000b03050002c1ff4000b0af50002c159c000b0005014dc1fb405370003014dc2054053703b1014dc0c84053702c3014dc0a6c160106b7825a81ade096206b7835b82e1e0d360b87817d82e1e062e0b87858682e1e09a205c683fdc2e140ff70b8103fdc0d1c0ff70b4703fdc0c140ff707fd03fdc2bd40ff7056503fdc159c0ff704ad03fdc12ac0ff704a903fdc12bc0ff7060103fdc1e2c0ff704fb03fdc13d40ff7058b03fdc0dc40ff7035d03fdc16dc0ff70b7903fdc2a0c0ff7055f03fdc1ef40ff70a3b03fdc156c0ff7079f03fdc14bc0ff7055703fdc144c0ff7055303fdc153c0ff7054d03fdc152c0ff70b8703fdc1fdc0ff707fb05c4c109417130acf05c4c0b241713092105c4c0f4c1713079b05c4c2e240769) (ReplayFast.packedGroup 3 0x5dd850081776135605dd8278817760c6605dd81668177606ae05dd805d81776141205dd853a80d620763055701d8c1e2c076305e101d8c15840763055d01d8c1ff40763031d01d8c08dc07630a0902c740a6e0ffa029b857a80a6e0ace029b815f80a6e0aca029b81a580a6e0542029b810180a6e0be2029b828380a6e14ca029b842080a6e053603b1829480ec60f0203b1857580ec609de03b1814980ec60c6603b1833080ec6047a050e814dc07b4053707fd014dc2bd405370567014dc080c05370a65014dc29e40537034b014dc0a84053705f1014dc2104053702bf014dc141c05370b47014dc0c1405370565014dc13e4053704f5014dc12ac053704a9014dc136405370b4d014dc196c0537))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5dd814d817760f2605dd82a5817760a9a05dd82a7817760aa605dd844c817760bfe05dd8198817760ffa05dd857a817760ace05dd83c5817760bc205dd82ab8177613b605dd85248177603fe05dd81a78177603ee05dd81a8817760aca05dd84f8817760ab605dd82af81776168605dd81d88177611da05dd815f817760a5205dd8155817760cfa) (ReplayFast.packedGroup 0 0x1776168e))))
def a0 : List (Nat × Nat) := [(2,0x1fe0fc070030414607d), (147,0x5800c205c02b813c032011), (151,0x8003f01f20f107703401920a3), (246,0x4001fe0fc07883841820a3), (333,0x4001fe0fc0708304146091), (472,0xc6a0ff06082fc14605e01b807c03a019), (750,0x10007f83f01f20e10648304146010), (773,0x17e025010007f83f01f20f106a03041500a302b00a4022008), (859,0x2200c105702a0146050010004401c008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56101adc157406b7055901adc155406b7055101adc28ac06b7031d01adc0a1c06b7033701adc2de406b7046301adc0e5406b7035b0274c000c09d309a30274c267409d3045301c140dfe0ffa037f81a580dfe09ea037f825480dfe03fe037f840b80dfe154204d881adc0e5406b7023701adc0c7406b7000501adc1ff406b7034b01adc2bd406b7056701adc2e0406b7034701adc159406b7027b01adc0a1406b705f101adc0d5c06b70b7901adc0a6c06b701ed01adc2d1c06b7024d01adc0eb406b7019101bf40936168e024d818280936098e024d81ad809360a0a024d83e080936049a07fe81adc2d1c06b7030501adc1ff406b70af501adc159c06b70a5101adc0964123d01918238806460dca0191801580646032209708156c0f1c055b038d0156c268407f10287827d80a1e1202028785ac80a1e085a0568813ec1e2c04fb05e1013ec158404fb055d013ec156404fb0555013ec154404fb04ad013ec12ac04fb04a9013ec12bc04fb0601013ec0f9c04fb07b9013ec0f7404fb0711013ec0ef404fb090104d0409ee15ea027b81ab809ee16f2027b85c0809ee068e027b8002809ee0536027b80f6809ee0ffa027b82b3809ee057e027b85a3809ee060a027b82b2809ee0f16027b82f0809ee0ac2027b82ae809ee0ab2027b82aa809ee0aa2027b8256809ee0956027b8254809ee095e027b8300809ee06b6027b813d809f6063a027d8120809f6047a027d811b809f60486027d813e80a1e1652028783dc80a1e07ce028781cd80a1e07ba0287847680a1e1202028780e680a1e008a028781f580a1e14a2028780ff80a1e04b20287838880a1e108a028784d080ef204f7035b013dc1ff404f70af5013dc159c04f70005013dc0afc04f70b81013dc0d1c04f70b47013dc0c1404f70635013dc0a1c04f701f7013dc139c04f702ad013d4139e098204e7816a8139e0a1607508143c1ff4050f0af50143c159c050f00050143c0afc050f0b810143c0d1c050f06350143c18cc050f035b0143c2d1c050f03050143c13e4050f04ab0143c0a1c09cf04c10273c0b5409cf07510273c14b409cf04cd0273c1bc409cf04dd0273c13bc09cf05db0273c23b41599028781ad80a1e1702028781a380a1e000a028780f680a1e0ffa0287857a80a1e0aca028782b380a1e07ce0287813d80a1e039a028781438139e14a203ea81adc0d5c06b707fd01adc2bd406b7056701adc001406b702bf01adc0cc406b70b8101adc0d1c06b7056501adc0d2c06b704fb01adc13d406b704af01adc12a406b7060501adc139c06b7039501adc18cc06b7063501adc09ec06b7028701adc17c406b7035b0274c136409d302ad0274c228c09d301f70274c143c108102ad814d80ab6095a02ad825580ab6055a067281cac2bd4072b035701cac2de4072b0b8101cac0d1c072b000501cac0a6c072b01ed01cac1ff4072b056701cac0afc072b0b4701cac0c14072b056501cac12ac072b04ad01cac12a4072b079101cac13ec072b04af01cac0c74072b024101cac090c072b027d01cac2ca4072b039901cac255c072b08ed01cac2404072b01cd01cac0e94072b0a5101cac0c34072b025901cac268c072b091f01ca4139e0ffa04e783028139e053604e7857a8139e0ace04e7815f8139e168e04e781828139e09f604e7827c8139e095e04e782568139e095604e781858139e055a04e783398139e04f604e7811b8139e04fa04e784768139e09ce04e98270813a60de204e98330813a605a204e98274813b60a0a04ed819f81b6a09cf0b470273c0c1409cf07fd0273c2bd409cf05670273c0afc09cf06050273c12b409cf030b0273c12ac09cf029b0273c0ab409cf06730273c09ec09cf027d0273c08dc09cf031d0273c159409cf01ed0273c2ca409cf00450273c13d409cf04e70276c07fc09db02590276c0cfc09db08450276c1bac09db091f0276c2d6c09db0adf0276c0dfc09db03830276c0e0409db03850276c000c145904e784768139e057e04e784208139e157604e7833f8139e0a1e04e7827781982067f01ff05a5409f60ffa027d81a5809f609f6027d8257809f609b6027d8272809f609c6027d8273809f60c9a027d84d682d2a04f707fd013dc2bd404f70567013dc0afc04f7034b013dc13dc04f70635013dc09ec04fb04db013ec139c04fb06ff013ec0cfc04fb0b7f047d409ee0ffa027b857a809ee0ace027b815f809ee0c6a027b8319809ee0696027b827d809ee09ee027b827a809ee095e027b8255809ee0952027b8476809ee06b6027b826c809ee04fa027b8280809ee0a1e027b8274809ee0a66027b829b809ee04f60296813ec1ff404fb034b013ec13ec04fb04af013ec09f409db08770276c13b4052d02ad814d80ab603da02ad83fe80ab615ea02ad82b380ab6057e02ad82b280ab6069602ad827c80ab609ea02ad825a80ab6096602ad825680ab6095202ad812080ab60bae02ad84ea80ab60c6602ad831a80ab6050e02ad830980ab60be202ad81ad80ab609b202ad85bd80ab6057202ad838e80ab6055a05dd82fb817760de60b1281adc1ff406b70af501adc159c06b702bf01adc14a406b70a0101adc0aac0a1d035785c080d5e068e0357800280d5e0536035780f680d5e0662035785a380d5e0ffa0357857a80d5e0aca035782b380d5e0696035783c580d5e0bc20357827d80d5e09ea0357825780d5e0952035783c980d5e06be035782a580d5e039a035782a680d5e06c6035782a780d5e1132035782a980d5e0bfe035782ab80d5e08c6035782ad80d5e13b6035784f880d5e0abe0357852480d5e061a035780ff80d5e03ee035781a780d5e06a20357822980d5e16860357800c80d5e0762035782ee80d5e09b2035781ad80d5e06420357836c80d5e007a035781ab817a6059a05e984ea8275a06af078b01abc178406af07fd01abc1e4c06af054b01abc153406af054f01abc154c06af055701abc27c406af055b01abc157c06af0b4301abc283406af034d01abc0d5c0bd30aff02f4c02ec0d59) (ReplayFast.packedGroup 3 0x24d81a380936000a024d815f809360aca024d813d80936050a024d81a5809360be2024d81bf80936059a024d819b8093606ae024d85bc809360536024d80f680936168e024d83c5809360bc2024d82b0809360aba024d82ac809360aaa024d82a88093609f2024d827a80936096a024d825880936063a024d811e80936046e024d8121809361456024d812680d6e07ce035b813e80d6e039a035b826880d6e0ef6035b81f580d6e04b20a508126c2e04049b03470126c0014049b029b0126c1ff4049b0af50126c159c049b027b0126c0b34049b01ed0126c1594049b02850126c0d2c049b05f10126c0afc049b037f0126c093406b70b5b01adc090c06b70b4701adc0d5c06b7078b01adc178406b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x395857a80e560ace039585c080e56068e039582b280e5604f60395814280e560be20395814980e5603da0395815f80e56168e0395818280e5609f60395825b80e5609660395825780e5615760395833f80e5606b60395826080e56044a0395816a80e5609ce039585788138206b703e701adc073407d5024d83fe8093615ea024d82b3809361702) (ReplayFast.packedGroup 0 0x395812680e56000a039583fe80e560696))))
def a1 : List (Nat × Nat) := [(200,0x2e810207d02780f807603700f807403200e), (294,0x1fe0fc06082fc14607d), (317,0x1fe0fc077030414607d), (318,0x3c01740b605702b014609c04801b809e03e01b008002200e), (323,0xf005182400a204f), (342,0x1e00ba056028c13809003801b80a003e017808002200e), (415,0x3d01c20c105f828c142098), (427,0x1fe0fc060828c0fa010), (429,0x3e01e00b605182040fa036), (447,0x10007083781a80d0067830414609d), (458,0x3fc1f80c105182800fa036), (627,0xff07b830417c0b70518278130036)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf501adc159406b70b2301adc001406b70b1901adc2d9406b7035701adc173c06b7095d01d040d5e02d2035781ce80d5e075a0357809680d5e02820a1c8158c10bc056307f70158c0f24056303b90158c106c05630a7f0158c0534056300970158c06dc0b9901e7801c8079e0a0a01e783fe8079e15ea01e782b38079e11da01e7827d8079e095e01e782fe8079e168e01e782318079e000a01e781828079e0aca01e785918079e069601e7825b8079e096a01e782588079e095a01e782548079e0bee01e782668079e107e01e7818e8079e046601e780a88079e05ee01e7812d8079e04aa01e7858c8079e108a01e783e08079e097e01e783ff8079e03d201e782808079e065201e781588079e0a5201e7813b8079e0f0201e781538079e03ce0357844380d5e04560357830a80d5e06820357832480d5e05fa0357806980d5e057e0357821780d5e0fee035781eb80d5e0836035783e180d5e02020a62815fc05a4057f0943015fc06e40a8900d385918034e163200d383fe8034e069600d381a48034e095600d382568034e095200d383c88034e06f200d3821b8034e083e00d382198034e120e00d381e68034e0bce00d3806980afe02020b1c8158c2114056307fd0158c2bd4056305650158c2c8c056300050158c2c6405630b470158c118c056306050158c0c140563034b0158c13d4056304ab0158c12a4056304d90158c17bc056305270158c0a1c05630add0158c2d6c05630ae30158c09340563027b0158c105c056308b70219409ee02d2027b84a1809ee025a027b80dc81aca049b0b230126c2c64049b043b0126c10bc049b07f70126c298c07ad01e983fe807a60bee01e9827c807a6096e01e9825a807a6056201e980f4809360dee022a80a8c133402a307fd00a8c2bd402a3056700a8c23b402a304fb00a8c12bc02a305fd00a8c0dfc02a3067f00a8c2b6402a304ef00a8c13c415d1003983fe800e615ea003982b3800e611da0039827d800e6095e003982fe800e6000a003981a3800e606fe00398420800e60cfe00398194800e6065a0039801c80546099a0151856c8054609de0151827882ba200730b47001cc1ff400730af5001cc1594007300e5001cc00e402a301bd00a8c063c02a303a500a8c1b940721003981d3800e607260039848b800e608a600398020800e6007207228072c100401cb01bd01fe400160ffa0005857a800160aca000582b38001606960005827d8001609f20005825780016095a000585c080016068e0005800280396057e00e5813d80396052600e58142803960be200e581bf80396049a00e58072805460c0a015180a880d5e10820357855d80d5e0cfe0357828780d5e0c620357827780d5e09c20357837880d5e1362035782fb80d5e0de60b1280a8c039402a30b4700a8c0c1402a304a900a8c001402a307fd00a8c0d2c02a30af500a8c159c02a30b8100a8c0d1c02a3056500a8c09ec02a3028500a8c17c402a302bf00a8c0dfc02a306ed00a8c07b402a3029b00a8c0a1c02a302cd00a8c0cdc02a3035700a8c2de402a3030d00a8c07dc02a3015101adc141406b7035b01b4c0da4071b01cd01c6c0f5c071b03a501c6c0ee4071b00bb04d140da609560369825680da60952036983c880da609f60369825780da607aa036984ab80da6076e0369805d8268a06b704b701adc12c406b704c701adc1f0406b70263025f40546000a015180fb8054601ca015183fe8054615ea015182b3805461702015181a380546057e015182b28054604f601518142805460696015182f88054606fe015180f68054605360151814380546059a015181ab8054616f20151825580546095a01518254805460f220151827d80546095e015181c78054602a2035b81c680d6e12ae035b823b80d6a02a30b8100a8c0d1c02a3000500a8c07b402a3029b00a8c1ff402a30af500a8c159c02a3027b00a8c0b3402a3038f00a8c07dc02a3030d00a8c039402a302bf00a8c159402a3028500a8c0d2c02a305f100a8c0dfc02a3028700a8c0cdc02a3035700a8c2de402a3015101b4c0da4072b039501c140e3e168e038f818280e3e062e038f848f82d6a06d30b8101b4c054406d3000501b4c07dc06d3030d01b4c039406d307fd01b4c2bd406d3056701b4c0d1c06d302bf01b4c159406d3027b01b4c0a1406d3034b01b4c17c406d3037f01b4c07b406d3029b01b4c0a1c06d302cd01b4c0cdc06d3035701b4c2de406d30b4701b4c1e2c06d305e101b4c158406d3055d01b4c156406d3055501b4c154406d304ad01b4c12ac06d304a901b4c12bc06d3060101b4c025406d3039501b4c0da4071f038f0274c161409d309090274c153409d300190274c02ec09d3054f0274c268c09d305530274c164c09d305570274c274409d3055b0274c283409d30a170274c27c409d303810274c157c09d308e50274c2d0c09d30083035640e56168e0395823180e560ffa0395857a80e560aca039581a480e5608a60395823b80e561312039581ad80e56103e0395842d80e56004e039580ac80e560dbe06a681adc2d1c06b7045301adc118c06b707fd01adc2bd406b7056501adc262c06b707d104ce40396049a00e583fe8039615ea00e582b380396170200e581a380396000a00e5815f803960aca00e5813d80396050a00e581a5803960be200e581bf8039603da00e5814d80396050e00e5816680396066e00e581ab8039616f200e585a380396060a00e583c5803960bc200e582b0803960aba00e582ac803960aaa00e582a880396069200e5825680396095600e5825480396095e00e5830080396072a00e580fb8039609ce00e581f3803960b3200e583d28039606d600e583dc803960e2200e581ad80396073600e580a880396012a00e582a7803960aae00e582298039608ee00e584c5803960fa200e582a680396141a00e582a5803960ae600e5818680396131200e5834d8039610da00e580138039602b200e5800b80396112200e58072819ea09cf04b70273c12cc09cf04c10273c139c0449) (ReplayFast.packedGroup 3 0x38d816580e3605ee038d837480e360c76038d842080e361242051081b4c001406d307fd01b4c181406d3068301b4c0c7406d30b4701b4c2bd406d3056501b4c2c8c06d30b1901b4c2a2c06d309d501b4c0d6c06d3052901b4c0d5c06d3042f01b4c105406d303c901b4c2dcc0771035783fe80d5e15ea035782b280d5e16460357800280d5e16320357825380d5e02d2035781b480d5e16ca035781ab80e36127a038d80dd8232a06d30b4701b4c118c06d307fd01b4c2bd406d3056501b4c12ac06d304ad01b4c12a406d3079101b4c13ec06d304af01b4c255c06d3041301b4c045404f5035b83fe80d6e15ea035b82b280d6e0562035b81ad80da607f2036982e78106206b704a701adc1ff406b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22101c6c085c071b021d01c6c2c94071b036901c6c2b74071b0ae301c6c09ec071b012d01c6c0ee4071b097f01b140da616720369805f80e6204ff07fd013fc0d2c04ff0b01013fc09fc0c9d020580f3808160072020583fe8081615ea020582b38081611da0205830280816000a020585a380816060a020581a5808160d060205810280da606d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x20501c6c00e4071b0b4701c6c118c071b07fd01c6c1814071b000501c6c0c14071b0af501c6c1594071b056701c6c0bdc071b084101c6c1d64071b032901c6c083c071b) (ReplayFast.packedGroup 0 0x71b))))))
def a2 : List (Nat × Nat) := [(2,0xff07e030414607d), (28,0x3f01f00e106a03041460a004f02040fa037), (105,0x7f03c01980ae056028c10007e02780f806e00e), (114,0x3f81f00ba05182040fa03a), (168,0x2000fe07e03841a80c105d828c14009e), (243,0x3f01f00e106a03041760a305002780fa037), (244,0xfe07e03841ba0bc05d828c13a095), (258,0x7e03e01c20d406082fc1460a004f01fc0fa037), (294,0x7f03e01e00ae05182000f005002780f806000e), (317,0x2000fe07d03c81b80b004f01f00e006e01f), (319,0x8003f01e20ee07403741a00a3), (344,0x7c03c01980ac054028c10007f03e81e009e03e), (351,0x10007f03e81e80f205802780f8070037), (427,0x1f80f006403041740a8051827810007f03e81e407c037), (429,0x3f01f00f006603041740ac054028c13c08003f81f407c037), (436,0xfe07e030415c0a304f01fc07e037), (454,0x7e03e01e20e106a03041460a004f01fc0fa037), (627,0x7f830417c0b70518278130036)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d8522801b6146e006d8103801b60b02006d8481801b6012208d6802cc001400b3081d002cc1dbc00b305b7002cc157c00b3055b002cc155c00b30553002cc10cc00b3043b002cc1ff400b30af5002cc159400b30b23002cc2c6400b30b47002cc159c00b304ab002cc12b400b304a9002cc1e4400b304b5002cc12cc00b30a8b002cc275400b3023f002cc174400b30903002cc0f3400b3020d002cc050400b3079b04cb4015e000a0057840e8015e0ede005782db8015e0876005782198015e16ca005783fe8015e15ea005782b28015e16460057858c8015e168e005782318015e0956005782568015e0952005783c88015e09f20057827b8015e063a0057859c8015e16a2005781ed8015e14d6005785458015e13aa005780af8015e02c2005780cf8015e1206005781e68015e1512005784b781602003b07fd000ec2bd4003b0565000ec2c8c003b0005000ec2c64003b078b000ec1784003b0561000ec1574003b001d002bc0c7400af0b39002bc02cc00af03d1002bc1e9c00af058f002bc0ff400af03f9002bc2a2c00af055b002bc285c00af0a15002bc154c00af04a7002bc2d4400af07af002bc157c00af0a67002bc050400af017f045440076168e001d8231800760ffa001d857a800760aca001d809f800760abe001d82ad800760f4e001d80c280076003a005782e78015e057e0057808a821aa003b013f000ec157c003b055b000ec155c003b0553000ec153c003b054d000ec152c003b07a7000ec0614003b0457000ec11c4003b07fd000ec2774003b0b47000ec118c003b0605000ec2bd4003b0565000ec2c8c003b04f9000ec13dc003b04af000ec12b4003b04ab000ec12a4003b0375000ec1fdc003b0a7f000ec06c4003b01b3000ec26ec003b00a3000ec1134003b0573000ec007400af075b002bc026c00af049b002bc016400af00570036c160400db07a30036c01b416a5013f83fe804fe15ea013f82b2804fe1646013f8002804fe1632013f85a3804fe0f16013f827d804fe0b6e013f842a804fe0ede013f82b4804fe0fee013f82b8804fe094e013f80b4804fe16ca013f8102804fe106a013f850e804fe130e013f80f3804fe027e0325829480fca040b07fd0102c0d24040b078b0102c1784040b09f10102c11fc040b08d503d34079e094e01e782318079e0f1601e784628079e130e01e780dc8079e07ea01e784a18079e0bf607f0801cc0014007307fd001cc2bd400730565001cc159c00730b23001cc0d2c00730349001cc1e2c007304fb001cc00e403cf032500f3c09b403cf026f00f3c139403cf04e300f3c28ec03cf08f100f3c20c403cf074d00f3c16dc03cf085500f3c2d0c03cf034700f3c0bdc03cf076f00f3c15a403cf0b1900f3c207403cf057100f3c02fc03cf0b6500f3c231403cf01b700f3c06e4169d00398002800e6168e003983fe800e615ea003982b2800e60ace00398256800e6095600398254800e6095e00398300800e609f6003982fe800e611da0039801c8079e03ce0205810280d5e103a035781bc80d5e074e0357820080d5e0ede0357823880d5e0162035782db80d5e0abe035784ee80d5e0ab6035782ab80d5e0aa6035782a780d5e0a9a035782a580d5e0ec6035781ab80d6e05ee035b81bf80d6e0cfe035b82c280d6e065a035b8015825c206af04ab01abc12b406af04af01abc12a406af000501abc0e9c06af07fd01abc207406af076f01abc16dc06af09dd01abc2bd406af056501abc0de406af055f01abc156c06af055701abc154c06af054f01abc153406af054b01abc1d8c06af040101abc02c406af043b01abc129c06af0b2301abc1e4406af04f901abc13dc06af043301abc081c06af090301abc0d5c06b709d501adc0f3406b7045501adc025c06b708cd01adc18240b010357800280d5e074e0357820080d5e01620357825580d5e095a0357825780d5e0952035783fe80d5e103a035783b780d5e0b6e035784ee80d5e15ea035782b280d5e06f2035782af80d5e0ab6035782ab80d5e0aa6035782a780d5e0a9a035782a580d5e0ec60357810380d5e08660357821d80d5e094e035785a380d5e08c60357830280d5e1646035783c880d5e09f20357827b80d5e0d06035781db80d5e120e0357846b80d5e146e05808103c2d1c040f03050103c1ff4040f0af50103c1594040f04c70103c2a2c040f0a790103c2744040f07cd0103c14a401a5020580f38081600720205800280816168e02058182808160ffa0205857a808160aca020582b380816095602058256808160952020583c88081609f60205825780816040a020781c68081e040e0357826380d5e15160357853c80d5e13a2035785b180d5e0f82035783e680d5e06d20357814380d5e062e0357829480d5e06ae035b81cc80d6e12ae035b81ce80d6e12f2039681abc2c8c06af0b1901abc2b8c06af012d01abc093406af04a701abc05a406af098701abc1acc06af03f901abc0efc06af03f501abc0f4406af01b703a34081e0ffa0207857a8081e0aca020785918081e000a0207858c8081e168e020782b38081e096a020782598081e071e020782e88081e040e0357818b80d5e072a0357805f80d5e06b60357829480d5e06ae03ad821780eb6082a03ad81e480eb616e603b881c7c0014071f036901c7c0eb4071f03b701c7c0e3c072903b7818b80ede16a203b7842280ede07aa03b781db80f5e011203c681d6c1ff4075b0af501d6c1594075b028701d6c248c075b035b01d6c14a4075b035701d6c10bc075b0103020a40e560ffa0395857a80e560aca0395859180e56000a0395858c80e5609560395825680e560952039583c880e5609f60395825780e5612ae039581d280e56073a039583b980e5616ca0395825380e5608e2039580c2816b2071f07fd01c7c2bd4071f056501c7c2c8c071f0b1901c7c2d1c071f046301c7c1814071f078b01c7c1784071f056101c7c1574071f001901c7c2b8c071f012d01c7c0934071f0a3101c7c05a4071f058f01c7c115c11b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9185648024600da009182888024604fe009181498024615de009185788138200db02f70036c1ff400db0af50036c159c00db02c10036c0d2c00db029f0036c17ac00db0b470036c0c1400db09210036c087400db01db0036c2bb40c89005780028015e00ae0059802c801b6037e006d80de810ba00b3043b002cc07340865005780028015e1096005785a38015e08c6005783fe8015e15ea005782b28015e1646005782558015e095a005782548015e0f220057827c8015e09ee0057800e8015e103a005781bc8015e0876005782008015e0866005783b78015e094e005782db8015e0abe005784ee8015e0ab6005782ab8015e0aa6005782a78015e0a9a005782a58015e00ae0059802c801b6120e) (ReplayFast.packedGroup 2 0x1230b470048c0c14012307fd0048c2bd4012305670048c13ec012304af0048c2bbc01230af10270400e6168e00398182800e60ffa0039857a800e60aca003982b3800e606960039827d800e6095e0039801c8024605820091802b80246053e0091817b802460bd60091831f802460cfe))))
def a3 : List (Nat × Nat) := [(14,0x1f80f807803041740a304001fc0fa037), (28,0x7e03e01c20c105182800fa037), (43,0x7e03e01e00c1051827c0fa037), (44,0x1fc0f8078028c10207d), (54,0x7e03c41c20c1054828c14009f), (72,0x1f80de06e83641a80a3050027c13808e), (259,0x7f03f01f00f006082a414608003f00f806e00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x565002cc2c8c00b30005002cc2c6400b301b9002cc05fc00b30a5d002cc1a8400b3031d05a8400e6000a003985a3800e6060a003983fe800e615ea003982b2800e60ace003981a5800e60f16003982f0800e609ee0039801c8016600da0059802c806c609b601b184ed806c603ce01b182cf806c60aae01b1810e806c6040a07a4802cc01b400b30039002cc001400b30b47002cc0c1400b307fd002cc2bd400b30565002cc159c00b3078b002cc178400b304fb002cc12dc00b304b1002cc12bc00b305fd002cc23b400b30505002cc06c400b3021d002cc095400b30641002cc0cb400b30267002cc0fbc00b303e7002cc1e9400b303eb002cc155c00b3055b002cc27c400b30a15002cc157c00b305b7002cc20d400b3076f002cc016403d303dd00f4c133403d304bf00f4c07a40ffd005980028016600b2027585b2809d60ffa0275857a809d60aca02758591809d6163202758386809d615a6027580cf809d6063a027585a881a8204cf032d0133c087404cf00050133c016404cf0b470133c0c1404cf07fd0133c2bd404cf05650133c213404cf071f0133c0c7404cf02390133c094404cf025b0133c1ffc04cf07ef0133c211404cf02b90133c09d404cf0267013fc0fe404ff0433013fc2a4404ff01bb03864099e0f860266813ac016404eb02b1021d4099e0ffa0267857a8099e0aca026785918099e000a0267858c8099e094e026785b28099e04ce02758351809d60a2e027580a080eca04cf01b70133c067c04cf0a5d0133c16fc04cf047103d340956000a025585a380956060a0255827b809560ece0255812a8099e11de0204812ac2d1c04ab0305012ac04fc04ab0329012ac001404ab0059012ac1ff404ab0af5012ac159404ab0b23012ac2c6404ab078b012ac178404ab03e7012ac1e9404ab03eb012ac0eac04ab0b65012ac155c04ab0469012ac050404ab0a15012ac1a9404ab017f04fe40876000a021d83fe8087615ea021d82b2808760ace021d83c5808760bc2021d82b0808760aba021d82ac808760982021d81338087604aa021d81f78087607ce021d84ec80876108a021d841f808760f72021d81de8087612f203dc80d8c1ff403630af500d8c159c036308ed00d8c13ec036304af00d8c17f40363000500d8c01b40363005900d8c00e403630b4700d8c0c140363078b00d8c17840363056100d8c15740363055900d8c15540363055100d8c12b4036304ab00d8c12a40363060100d8c0dfc0363084100d8c19fc0363032900d8c0cb40363013f00d8c06c4043b0319010ec1304043b03e7010ec1c44043b03eb010ec0eac043b0b65010ec11dc043b04a7010ec0504043b05bf010ec068413f901b18002806c609ee01b183fe806c615ea01b182b3806c6108201b183b3806c609f601b18257806c60bfa01b18476806c606fe01b18282806c60aca01b18591806c600da01b1858c806c6007201b185a3806c6060a01b183ff806c6099a01b1810e806c604ea01b18294806c6054e01b18575806c6040a01b180ed806c204eb021d013ac2d1c04eb0305013ac1ff404eb0af5013ac159c04eb04fb013ac12bc04eb05fd013ac23b404eb037f013ac141404eb07ff013ac133404eb04d1013ac01b404eb0841013ac04fc04eb0005013ac13dc04eb0767013ac19fc04eb0059013ac159404eb0b23013ac2c6404eb0039013ac1e2c04eb05e1013ac158404eb055d013ac156404eb034b013ac13d404eb04ab013ac12a404eb04d9013ac196c04eb05ef013ac0a0404eb04eb013ac026c04eb05c5013ac19d404eb03ef013ac0f9c04eb0599013ac0fac04eb0317013ac1dd41509021d85a380876060a021d83fe8087615ea021d82b38087609f6021d8257808760bfa021d84768087606fe021d8282808760ffe021d82668087609a2021d818d8087600da021d842080876027e021d80028087609ee021d83b38087600b2021d82b2808761646021d858c808760072021d83c5808760bc2021d82b0808760aba021d82ac808760aaa021d8255808760952021d831080876043a0275832d809d609d60275804d809d60cea027581f7809d60bfe027581f3809d60b32027581f5809d61612027583ba82a12043b0305010ec1e2c043b05e1010ec1584043b055d010ec1564043b0555010ec1544043b04ad010ec12ac043b04a9010ec12bc043b0601010ec1e44043b07fd010ec14a4043b02a7010ec0814043b05ff010ec0f9c043b0711010ec0eac043b0945010ec0ef4043b004d04d440816096e02058259808160956020581128081604460205811d8176a027f07fd009fc0d2c027f04b3009fc12c4027f04c7009fc29e4027f07cd009fc09d4027f02770338401b60072006d8002801b6168e006d8182801b60ffa006d857a801b60aca006d82b3801b60696006d827b801b6096e006d8259801b605ee006d80f3801b61082006d809f801b60ece006d8263801b61242006d810e801b600da02058374808160eb2020583c18081602a20205811181a0a03cf04e500f3c138c0e99013f817b804fe0ffa013f857a804fe0ace013f814f804fe0072013f8002804fe168e013f8182804fe0aca013f81a5804fe09f6013f827b804fe096e013f8259804fe095e013f82fe804fe06fe013f8420804fe0cfe013f83b3804fe0a22013f813f804fe066e013f8149804fe0596013f8048804fe0f06013f80a8804fe027e01e783838079e036201e782608088a0363078b00d8c17840363056100d8c15740363055900d8c12ac036304ad00d8c12a40363079100d8c12bc036303ef00d8c0fac036303dd00d8c0e6c0363094500d8c02e4036304a700d8c06f40363012d04e4404fe0ffa013f857a804fe0ace013f817b804fe09f6013f8257804fe0bfa013f814f804fe06fe013f8002804fe0aca013f83c5804fe0bc2013f82b0804fe0aba013f82ac804fe09c2013f83c0804fe0cae013f8423804fe0136013f81f7804fe0f72013f81d5804fe07ba013f81cd804fe07c2013f81de804fe01720b3a804dc130411dd) (ReplayFast.packedGroup 3 0x7a300d1c2a2c0f5d01298350804a60d4a0129818b804a60282012983d7804a6098e07c0802cc001400b30b21002cc2d1c00b307fd002cc2bd400b30565002cc1e2c00b305e1002cc13ec00b3055b002cc157c00b305b7002cc215400b3076f002cc162c00b30569002cc1fdc00b3081d002cc27d400b30571002cc21cc00b30b65002c401b6000a006d8590801b6168e006d83fe801b615ea006d82b2801b60f16006d82f0801b607ca006d81f7801b60f4a006d81f5801b607ce006d8094801b60aae006d8253801b608d2006d8089801b6020a006d85b2801b600b2006d83a5801b60a3e006d8436801b6168a006d80d1801b615f6006d818e801b61266006d85a882d5200b307fd002cc2bd400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x54f00d8c163403630b4700d8c118c0363000500d8c2c84036301b700d8c05fc036301b100f4c1ebc03d3014100f4c22a403d309fd00f4c044c085501b183fe806c615ea01b182b2806c6164601b1858c806c6151601b183d1806c615c601b1859c806c6040e01b18529823120347055300d1c0c5c0347084500d1c1ec40347008d00d1c025c0347) (ReplayFast.packedGroup 1 0xd8c129c0363005700d8c12b4036304ab00d8c12a4036304af00d8c18040363054900d8c01640363055700d8c154c0363))))
def a4 : List (Nat × Nat) := [(28,0x3f01f00e1060828c14007d), (44,0x65d07e03e01e00e0060828c0fa037), (54,0xfc07c03c01c00c105b028c0fa036), (77,0xd906b830416e0a3), (148,0x2fc05c01f00f0060828c10007903881b80d8050), (159,0x3e01e00d906082a4146098), (209,0x31a03f01f00f0060828c0e2031), (216,0x5c41f80f807803801820a303e81e40e2037), (243,0x4001c20d5067831414004f), (258,0x7b03581820b805b828c130036)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d0103c06a40d5901bd83fe806f615ea01bd82b2806f6164a01bd83c5806f60bc201bd82b0806f60aba01bd82ac806f60aaa01bd82a8806f6030a01bd80de8081e0732020781a88081e1212020781cb8081e0116020784278081e00160207803382372037b018500dec1ff4037b0af500dec1594037b0b2500dec2d1c037b001900dec2b8c037b012d00dec1b94037b08b100dec0e44037b038300dec06a4037b01bd0431407a60f1601e982f0807a60ac201e982ae807a60ab201e982aa807a60aa201e98256807a6095601e98254807a6095e01e98300807a607de01e98388807a6073601e981ee807a6077a01e9846881ee2039f0b4700e7c0c14039f07fd00e7c0d2c039f04f500e7c094c039f024f00e7c0cfc039f050303754015e168e005781828015e0ffa0057827a8015e0c0a005782608015e0e3e005780b78015e067e0057826d81baa003b0005000ec2d1c003b0305000ec1ff4003b0af5000ec1594003b001d002bc181400af04c1002bc213400af071f002bc0c7400af0239002bc08ec00af005700e7c129c039f016f00e7c0c9c039f01e900e7c2074039f042b00e7c1004039f03a700e7c1dbc039f01cf0103c011c040f012b0103c16dc040f0a1f0103c28cc040f098503dd407a6168e01e98234807a6094e01e98182807a60ffa01e9857a807a60aca01e98255807a6095201e98529807a6037a01e98592807a6036201e980dc807a602f601e982af807a60ab601e982ab807a60f4e01e982a9807a6139201e98435807a6063e01e9808a807a613fa01e98199807a6028a01e983bb807a60f5e01e983c7818da02f707fd00bdc2bd402f7056500bdc294c02f7078b00bdc16dc02f7017b02c5406c614ba01b182a081e9a02f70b4700bdc1ff402f70af500bdc159402f7078b00bdc178402f701b500bdc06ec02f707e500bdc1e9c02f7039d00bdc27d402f700470501405be0982016f83fe805be0c0a016f827b805be0b3e0204802bc2d1c00af07fd002bc2bd400af0565002bc10ec00af0427002bc1fdc00af03a5002bc294c00af01c1002bc1dbc00af0a7f002bc011c00af05b7002bc06d400af095b002bc1b8c10d5001d800280076168e001d83fe8007615ea001d82b280076003a0057802b805be0876016f8213805be07d6016f8475805be0fee016f8529805be0382016f83b7805be0b6e016f82af805be1466016f82ad805be02da016f853f805be036a016f857b805be0232016f808f805be0f76016f8435805be02de017b8085805ee003e017b806b81cb202db031d00b6c02cc02db083f03d34015e000a0057802b805b6037a016d80e7810aa00af0005002bc1ff400af0af5002bc159c00af005700b6c0fbc02db016d00bdc0c7402f7083f00bdc0f7402f700b900bdc02dc02f7039b00bdc2144079d016d83d2805b60aae016d85a3805b607ca016d8089805b6000a016d81f7805b608d2016d83fe805b615ea016d82b2805b614ba016d85a2805b6036a016d80dc805b6116a016d8384805b613fa016d8028805b60756016d8199805b60bfe016d826381e3a00af04a7002bc001400af0b47002bc0c1400af07fd002bc2bd400af0565002bc12b400af04ab002bc12a400af04af002bc180400af0549002bc1e2c00af005700b6c10ac02db058b00b6c294c02db016900b6c16dc02db055f00b6c156c02db055700b6c154c02db054f00b6c016402db006d00b6c0fdc02db083f00b6c08d402db023300b6c163402db0b2500b6c006402db0a1d00b6c28c402db033300b6c131c02db078f0490401b608d2006d80c2801b60b9e006d815f801b6022a086a802cc10ac00b3031d002cc02cc00b3083f01fb4015e000a005785a38015e0ffa0057857a8015e0aca005783c58015e0bc2005782b08015e0aba0057802b801660aae005982ad801660abe005982db801660ede0059840e8016610e6005980dc8016614ba0059818e8016601660059841f8163a00af0b47002bc044c00af0469002bc129c00af0005002bc1ff400af0af5002bc159400af0567002bc015c00b3081d002cc1dbc00b305b7002cc287c00b30a33002cc26f400b300590036c0e9c00db084b0036c214400db04010036c1e8c00db04570036c2ce400db006d00b6c1b2c02db017b00b6c068402db009900b6c24e402db001f03dd401b60ffa006d83b7801b60b6e006d850f801b61646006d827c801b609ee006d80b5801b602da006d82c0801b60f76006d80c4801b600e2006d808c801b60ea60af6802cc1ff400b3076f002cc16dc00b30a1f002cc044c00b30469002cc2c8c00b304f9002cc13dc00b30019002cc011c00b305cb002cc217400b306c1002cc05ac00b3016d002cc117c00b3019d002cc160400b307bb002cc046400b3018703b84015e0aa6005782a78015e0a9a005782a58015e168e005780898015e060a005783fe8015e15ea005782b28015e0ace005782568015e0956005782548015e095e005783008015e0a92005785298015e02d2005784398015e0372005783af8015e0f46005781078015e0dd2005784288015e13b2005784908015e0f36005783c98015e0b1a0057818e8015e003208d2800ec0014003b0b47000ec1ff4003b0af5000ec1594003b0b23000ec12b4003b04ab000ec12a4003b04af000ec1804003b0549000ec2c64003b0b21000ec01b4003b0463000ec015c003b0059000ec155c003b0553000ec153c003b058d000ec00740363042500d8c10cc0363042f00d8c044c036300bf013d4007600ae001d8256800760956001d825480076095e001d8300800760a92001d802c800760aae001d82a9800760a9e001d82c680076000a001d8590800760ffa001d857a800760aca001d80d1800760362001d821d80076084e001d805f80076003a01e98082807a6107e01e98119807a615c6024c80d8c01640363055700d8c068c0363000500d8c2c84036307fd00d8c2bd40363056500d8c2c8c03630b1900d8c1e2c03630b6500d8c06c403d306a100f4c29ac03d3010500f4c162c0b6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x34b0107c140c041f050503ff4081e000a0207800e8081e0072020780e78081e107e0207802b8081e03ee020780ff8081e0406020781868081e168e020783fe8081e15ea020782b28081e0ace020782688081e04c6020784ec8081e03d2020781038083e0802020f81ed8083e074e020f81b38083e0726020f81e68083e1672020f85718083e0116020f80158083e0016020f80338083e12e607568103c1ff4040f0af50103c1594040f00050103c0074040f00390103c0c34040f01ff0103c07dc040f00570103c073c040f083f0103c1344040f05670103c098c040f09d90103c07a4040f02030103c2d1c040f03690103c06f4040f07a70103c0394040f039d0103c2974040f00190103c2b8c040f) (ReplayFast.packedGroup 2 0x4a704f90129c13d404a704b50129c12c404a70ac703bd40876168e021d83fe8087615ea021d82b2808760956021d8256808760952021d83c8808760876021d82008087607b6021d81d38087606ce021d81c9808761206021d859c808760056021d804780876000608de8107c2d1c041f03050107c1ff4041f))))
def a5 : List (Nat × Nat) := [(14,0x1f80f8070030414607d), (43,0x7f03f01f00e106082dc1460a1), (44,0x7f03f01c00c1051818007e037), (54,0x1ab838a08003f81f40f204f01f00ec06e019), (182,0x32e03f81f80c105181fc07e037), (183,0x3f81f00d606082dc146098), (189,0x35785fc1f80e005d028c13c08003f81f40e8056), (216,0x5f81fc0ba05182000fe07d037017809e03e), (222,0x3f01f00ba05702b014609e04e02400fe07d01f00ec06e020), (231,0x3f01f00e106082fc1460a1), (244,0x7f02e816c0ae056028c13c09c03e813c06c020), (259,0x1f80f806082f414607d), (263,0x1f80f805e02e014609c), (270,0x3f81f80f806082e816c0ae054028c13c09c04801f806e020), (297,0x7e03041780b0056828c138090)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2510129c061404a700b70129c218c04a705a90129c069c04a708750129c1d8404a704d10129c248c04a702170129c0bec0b8d025183fe8094606920251840e809460856025183b78094613860251846080946021607ba8127c11c4049f01330127c06d4049f068d0127c218c049f012102154036e0ffa00db857a8036e0ace00db80028036e003a00db84298036e03b600db80f98036e164e00db85a38036e060a00db82b28036e0f1600db82f08036e0ac600db827d8036e095e00db82ad8036e13b600db84f88036e0abe00db82918036e09c200db82db8036e0b1200db85788036e0ede00db840e8036e106a00db80518036e043a00db82c58036e13ea00db80858036e133600db80da8036e0e4a00db83648036e01b6024f80c0829da043b04fb010ec12bc043b02f5010ec0a8410c9020783fe8081e15ea020782b38081e03b6020780f98081e168e020781828081e0f16020782f08081e09f6020782578081e095a020783d28081e0aae020784ed8081e119e020784b18081e0a120207826f81bea03ff07fd00ffc2bd403ff056700ffc001403ff001d00ffc214c03ff003900ffc076c03ff01f300ffc212c03ff0b4700ffc0c1403ff056500ffc1e2c03ff05e100ffc158403ff055d00ffc156403ff055500ffc154403ff04ad00ffc12ac03ff04a900ffc12bc03ff060100ffc1e4403ff04fb00ffc0c7403ff023b00ffc0fbc03ff07a500ffc1c4403ff03dd00ffc155c03ff045300ffc11dc03ff055b00ffc276c03ff09f100ffc157c03ff052300ffc16dc03ff083500ffc028c03ff0a5d00ffc069c03ff01b500ffc06ec03ff095f00ffc1dfc03ff06ef00ffc18b403ff030700ffc1d0c03ff053b00ffc251403ff00e500ffc0a94114500a383c58028e068e00a380e08028e03ee058a801cc00140073001d001cc214c00730b47001cc1ff400730af5001cc15940073078b001cc07a4007300390051c20fc0147084d0051c2b64014702330051c0c74014703ef0051c1e940147039b0051c155c01470ae30051c156c01470ac50051c157c014708c70051c16dc014701a90051c2974014703470051c07040147058b0051c080c03ed0039800e800e603d200398002800e610a6003983fe800e615ea003982b2800e60ace003983c5800e60bc2003982b0800e60aba003982ac800e60aaa003982a8800e6095a00398255800e6095200398257800e60c020039827c800e60dfa0039837c800e6037a0039801c8028e0dd200a381068028e136600a383018028e063a00a381f78028e0e2200a381cd8028e07ba00a381de8028e07ce00a3823b8028e005600a380c28028e0e4200a380a68028e036600a384ae8028e08b600a280f4c2d1c03d30af500f4c0c3403d301e100f4c0bd403ed01e183c5807860bc201e182b0807860aba01e182ac807860aaa01e182a880786039e01e181c580786008203a280e7c011c039f004f0484406f6099601bd83fe806f615ea01bd82b2806f60ace01bd81a5806f609f601bd827a806f6096a01bd8258806f6095e01bd8254806f609a201bd8491806f615ca01bd810b806f60b8e01bd8281806f605e601bd82ef806f609b201bd8134806f6058601bd8097806f6157a01bd80f0806f6051e01bd8144806f6051a01bd832a806f60cc601bd8325806f6055204e0801cc2bd400730005001cc007400730853001cc2c9c007304cb001cc2d1c00730305001cc1ff400730565001cc07a40073017b001cc0c74007301cf001cc00e4037b025100dec07dc037b012b00dec294c037b005700dec06f403ff01c100ffc06c403ff01a900ffc06d403ff095b00ffc1b8c03ff086b00ffc207c03ff0ae300ffc20cc03ff08bf0554407de0ffa01f782b2807de0ace01f781a5807de066201f780f382922007301cf001cc1ff400730af5001cc159400730005001cc07a40073001d001cc214c007304cb001cc159c0073034b001cc13ec007304af001cc140c0073003900fbc17f403ef033100fbc0bd403ef089b05394073e168e01cf81828073e003a01cf82658073e0ffa01cf857a8073e0aca01cf80028073e03d201cf80bd8073e10a601cf81018073e049e003880bdc12dc02f704b300bdc12ac02f7022500bdc089c02f702d302ed400e60ffa0039857a800e60aca00398002800e603d20039800e800e610a600398593800e60996003985a3800e6060a003983ff800e606760039801c805ee063a017b8095805ee14a6017b802b805ee037a017b80e0805ee02f601cf80d88073e139201cf823c8073e021601cf80d48073e036a01cf845a8073e118201cf84358073e1552081e80dec0e2c037b03a300dec0f4c037b08d101e2405ee0ffa017b857a805ee0aca017b8002805ee00ae017b8529805ee003a017b8429805ee164e017b85a3805ee0382017b80d8805ee1392017b80bd806f6036a01bd8371821aa02570b470095c1ff402570af50095c15940257042b0095c1004025703a70095c0e4c0257012b00dec2b8c037b045300dec0484037b08bf00dec00fc0e4500e585a3803960ffa00e5857a803960aca00e583c5803960bc200e582ad8039610da00e582af803960dc600e582c5816da00af0a53002bc1e2c00af05e1002bc1ff400af03f7002bc1e9c00af01c1002bc27d400af0a5d002bc06d4140500398265800e6096e00398259800e6044a0039816b816ca003b0005000ec1ff4003b0af5000ec1594003b0567000ec007400730039002bc0c3400af0203002bc07fc00af01f7002bc015c01cb01cf0072c20fc01cb02070072c083c01cb02650072c276401cb02530072c07a401cb001d0072c00e401cb02030072c07fc01cb02070072c083c01cb02650072c094c01cb01cf0072c1ff401cb0af50072c159c01cb09d90072c131c01cb00050072c20fc01cb00570072c07dc01cb030d0072c2d1c01cb03050072c159401cb078b0072c178401cb05610072c157401cb021d0072c2c9401cb03690072c2b7401cb01bd0072c006401cb012d0072c163c01cb03fd0072c03941461) (ReplayFast.packedGroup 3 0x21d0127c0954049f02630127c093c04cb06e904d94098e068e026385908098e04420758812ac1ff404ab0a53012ac207404ab042b012ac1dbc04ab05b7012ac287c1379025383fe8094e15ea025382b38094e03b6025380f98094e168e025381828094e0aca025381a58094e0692025382568094e09520253826e8094e04da025381378094e0a060253837d8094e09a2025383158094e0c2e0253814181b9a049f07a30127c2d1c049f04530127c11c4049f07fd0127c2bd4049f05670127c0014049f001d0127c214c049f01db0127c07cc049f0b270127c0c14049f04fb0127c12d4049f04b10127c12bc049f05230127c258c049f04e10127c0c1c049f032b0127c2bc4049f021d0127c093c04a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f3006dc212c01b704cb006dc2d1c01b70305006dc159401b704ad006dc12ac01b704a9006dc12bc01b70601006dc13ec01b704b7006dc12cc01b701ff006dc081c01b7091d006dc089401b70227006dc0cf401b70303006dc036c049f05570127c1e9c049f05530127c153c049f054d0127c1614049f02530127c148c049f04e10127c2bc4049f) (ReplayFast.packedGroup 1 0x1b707fd006dc2bd401b70567006dc001401b7001d006dc214c01b70039006dc076c01b7))))
def a6 : List (Nat × Nat) := [(14,0xfc07c030414607d), (28,0x3f01820a304f02700fa036), (43,0x1fc0e005d028c0fe07d02780f8074020), (81,0x37683e41460a004081fc0fa040), (109,0x3f01820a304e01f406c020), (114,0x65d0b003f01c00a30400178098020), (149,0x7f03f01c00ba057028c13c09c03f01f407c020), (189,0x7c82f81700b70518278130036), (222,0xfc07d03e41820ad0518270134091), (231,0xba409e04e0184042019), (240,0x1c00a304f0270042019), (244,0x3f01f20c10518278138021), (251,0x2000f9070828c140040), (270,0x7c83841b80cf060828c140091), (296,0xb003f81c00a304001f80fa05e02d008003a019), (297,0x3f01aa0c105f02e81700a304f827012e091), (298,0xfe070028c0be04f), (305,0x1fc0e006082f81460a004882040fa040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5783008015e0a920057827d8015e09f2005782fb8015e08ae005780c28015e0dfa005783728015e0b1a005780f98015e03b60057802b802ce036200b380d9802ce0eba00b384dd802ce060e00b380de802ce12c600b3811f827a200af07fd002bc17dc00af078b002bc162c00af05b7002bc157c00af055b002bc155c00af0553002bc2c9c00af04cb002bc159c00af0347002bc2c8400af0849002bc088400af06e9002bc1ebc00af0269002bc1e8c00af04d1002bc25ec0789003983fe800e615ea003982b2800e6000a0039812a800e6004a0039800e800e610a600398593800e6168e0039801c8015e00ae00b382fb802ce08e200b38059802fe01ae00bf80f4802fe017e00db80c28036e0a8200db80d98036e036a00db83ae8036e0dc600db84ad8036e0bb200db840f8036e0a5200db801580e2201af0005006bc007401af0025006bc015c01af00b3006bc13e401af07fd006bc17dc01af06fd006bc115c01af0471006bc00e401af0af5006bc159401af0255006bc214c01af0b27006bc2d1c01af0567006bc1e2c01af05e1006bc158401af055d006bc156401af04ad006bc12ac01af04a9006bc12bc01af0601006bc13ec01af01f3006bc076c01af00d7006dc013c01b70393006dc161401b70185006dc150401b7054d006dc06cc01b7054f006dc1d7401b709bb006dc154c01b70307006dc155c01b701bd006dc276c01b70381006dc258c01b70067006dc08fc0b2d00d783fe8035e15ea00d782b38035e000a00d7800e8035e10a600d780ed8035e03e600d780128035e00ae00d780598035e09f200d782fb8035e0dfa00d7822b8035e08e200d7801c8035e0aca00d7812a8035e164e00d785a38035e09f600d7805f8035e030a00d782a08035e036600d780da8035e0eba00d784dd8035e0dc600d784ad8035e060e00d7852f8035e01ca00d784b18035e037a00d7811f827a2017f0b47005fc1ff4017f0af5005fc1594017f081d005fc0e4c017f076f005fc114c017f0121005fc16dc017f0a1f005fc28cc017f0525005fc222c017f0133005fc0674017f095f03dd402ce095600b38256802ce095200b383c8802ce063a00b3859c802ce016600bf80ff8241a00af0025002bc007400af0005002bc2d1c00af07fd002bc2bd400af0565002bc1e2c00af05e1002bc158400af055d002bc02fc00af084b002bc100400af058f002bc035c00af0057006dc0c7401b70b39006dc07fc0f4500bf8012802fe003a00bf8002802fe0ffa00bf857a802fe0aca00bf80f4802fe01b600bf8200802fe00ae00bf805f80e7201b7001d006dc07a401b70039006dc1ff401b70af5006dc159401b70005006dc095401b70025006dc2d1c01b7078b006dc178401b70561006dc157401b70559006dc155401b70551006dc12b401b704ab006dc12a401b704af006dc180401b7083f006dc2b6401b70233006dc0c7401b7032b006dc036c0257012b0103c1614040f09090103c1534040f00190103c2b8c040f054f0103c1ab4040f05530103c04d4040f05570103c256c01c9012b8195804ae168e012b83fe804ae15ea012b82b2804ae095a012b8255804ae0952012b8257804ae0c02012b82a4804ae0f16012b82f0804ae08a6012b80958081e0b1a020782a78081e0aa6020782ab8081e13ea0207844582b1202570b470095c1ff402570af50095c15940257078b0095c006402570ae30095c1ab40257003d0095c04d40257098305564036e0ffa00db857a8036e0aca00db812a8036e168e00db81c98036e04a200db81d38036e026a00db800c8036e15c606ac801cc1ff400730af5001cc159400730005001cc095400730b47001cc009400730463001cc007400730853001cc159c007304ab001cc12b4007304a9001cc1e4400730347001cc2c84007301c1001cc049400730849001cc0884007306e9001cc207400730393001cc240c0073076f001cc114c0073004f001cc16dc00730a1f001cc28cc00730039006dc100401b7083f006dc08d401b70ad9006dc0e9c01b7032b006dc2e0c0f7500398002800e6103a003983b7800e60b6e003982af800e60ab6003982ab800e60aa6003985a3800e6072600398229800e6004a003981ed800e616720039857a800e6003a00398429800e6164e00398265800e60ffa003982fb800e612f600398095800e60f62003980f9800e609a202688012c0014004b001d0012c214c004b0b470012c1ff4004b0af50012c1594004b00390012c212c004b01f30012c036c004b021d0012c035c004b02550012c0094040f02630103c08ec040f03ef0103c070407c900d781c28035e009e03f68012c2bd4004b001d0012c0014004b08530012c00e4004b01f30012c0874004b00db0012c212c004b0b270012c132c004b0b470012c1ff4004b05650012c1e2c004b05e10012c1584004b055d0012c1564004b05550012c1544004b04ad0012c12ac004b04a90012c12bc004b06010012c13ec004b04b70012c12cc004b02070012c009401af004f006bc0e4c01af0711006bc161401af0185006bc08ec01af091d006bc089401af0227006bc153401af01ff006bc0cf401af0303006bc094c01af054f006bc0e0c01af06c9006bc138401af0553006bc02dc01af0557006bc2d1401af0ac5006bc035c0e590207857a8081e003a020780028081e10a60207801c8081e03e60207810e8081e0f16020781038093e0b16024f82ab8093e0b6e024f82af8156a043b02f500fb4081e08e2020783fe8081e15ea020782b38081e000a0207800e8081e10a60207801c8081e03b6020780f98081e1096020785938081e0996020785a38081e060a0207827d8081e096e020782598081e095e020783d28081e04760207848e8081e044a020781138081e067a020781298081e0a46020784b18081e09c2020781838081e15e20207810e8081e0856020780c28081e03fe020783d18081e016e020782d48081e10ea020782688081e13ca092280ffc214c03ff07fd00ffc2bd403ff056700ffc1ba41365) (ReplayFast.packedGroup 3 0x5001cc007400730853001cc2c9c007307fd001cc15940073078b001cc0c3c00730255001cc00e400af038b002bc10ac00af058b002bc0dc400af0059002bc16dc00af07bd002bc277400af0a1f002bc015c016703f70059c20fc016702350059c2b64016702330059c07a4016703a30059c0cac01670ae30059c1eec0167082f0059c06a4016708e10059c063c1105005783c58015e0072005782c58015e0b6e005782af8015e0ab6005782ab8015e0aa6005782a78015e0ffa0057851d8015e07160057823b8015e168e005782298015e000a005780128015e00b2005782158015e15ea005782b28015e04aa0057800e8015e10a6005785938015e0ace005782568015e0956005782548015e095e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x269002bc088400af0b21002bc085400af020d002bc0c5c00af05b3002bc0c7400af0b77002bc2c9c00af07fd002bc159400af078b002bc162c00af03b5002bc109400af03d3002bc0f1400af05b7002bc053400af0a55002bc296400af09dd002bc058c00af0165002bc213400af0b3701f2400e605ea00398101807da004b0025001cc2bd40073) (ReplayFast.packedGroup 1 0x2bc2bd400af001d002bc001400af0853002bc00e400af04cb002bc009400af04d3002bc07ec00af))))
def a7 : List (Nat × Nat) := [(18,0x1f80e0060828c13807d), (28,0x1f20e1060828c122040), (43,0x2000fc060828c0fa060), (270,0x1f20e1060828c140040)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5710059c1dbc016705b70059c28cc016700b3006bc2c7c01af021b006bc1c2c01af04d9006bc2d0401af031d006bc0a6401af0a91006bc191401af01b5006bc0a2c01af0af7006bc0cb40cd100b3802c802ce003a00b3802b802ce05e600b3827d802ce085a00b382b4802ce0ae200b383b7802ce0b6e00b382af802ce0ab600b382ab802ce0aa600b381b9802ce000a00b38219802ce068e00b38429802ce15ea00b3801c802ce004a00b380fd802ce168e00b38182802ce0ffa00b382b2802ce0ace00b38255802ce095200b383d7802ce016600d784358035e0f6600d7818f8035e03ae00d7814c8035e0bde00d782e28035e0c8e00d7818b8035e04b600d781068035e03b600d7841f8035e0f4600d7858d8035e0f4e00d7805b8035e035e0a468059c1ff401670af50059c15940167001d0059c015c016702f30059c12ac016704ad0059c12a4016707910059c12bc016704fb0059c0014016708530059c00e4016700590059c25540167042d0059c15a4016705710059c1dbc016705b70059c28cc016704330059c0d1c016704cb0059c0d2c016700250059c134c016705030059c095401670b270059c2d1c0167011f0059c2be401670af70059c22cc016702330059c06d40167031d00d84016609f20059800e8016600ae005981798016609ea005980028016610a600598491801660c26005981a38016615ea0059801c80166004a005983fe801660aca0059812a80166164e0059826580166168e005981a4801660f160059802c802ce085600b382c5802ce06e200b381e2802ce0b6e00b3823a802ce029a00b382af802ce0ab600b382ab802ce0aa600b382a7802ce0a9a00b382a5802ce016600d781da8035e08aa00d785b98035e012e00d784358035e14f600d780808035e02be00d780b08035e033e00d784c98035e0d7e00d7807b8035e104e00d783f18035e12b200d781fb8035e109a03e48059c1ff40167034b0059c134c016705030059c1e2c0167058b0059c16dc01670a1f0059c1eac016701fb0059c1594016705670059c13d4016704a90059c1e3c01670b1f0059c086c0167070b0059c0ccc016704d90059c104401670b410059c0c74016702990059c040c016706450059c17e40167028b0059c060c016706690059c0acc0af10059827c80166003a0059802b8016605e60059827a80166000a005984298016612460059830980166068e00598265801660ffa005981a58016615ea0059801c80166004a00598269801660a06005980fd801660612005982b28016604aa005985a3801660ace005981a4801660952005980828016600b200b3857b802ce065a00b3823f802ce023e00b3808c802ce016600d785ba8035e163e00d7810d8035e09b200d785a08035e053200d783348035e051606448059c015c016703470059c00140167001d0059c214c01670af50059c00e4016700250059c07ec01670b270059c132c01670b470059c1ff4016705650059c159c0167078b0059c1784016705610059c1574016705590059c12ac016704ad0059c12a4016707910059c12d4016704b30059c12bc016701dd0059c22cc016702330059c08340167023f0059c19440167031d0059c08e4016702850059c1914016701d70059c2cfc016709450059c107c016703a10059c1e14016704630505401660ffa0059857a801660aca0059808280166000a0059800e8016610a60059802b8016605e60059849180166068e0059801c80166004a00598593801660996005982b38016602ce005980598016600b200d7806b8036e0d4200db818b8036e0c0607c2806bc001401af001d006bc214c01af0057006bc0bcc01af0923006bc0d1c01af0af5006bc00e401af0025006bc07ec01af0b27006bc2d1c01af0305006bc1ff401af0565006bc159c01af04a9006bc2d7401af014d006bc0ea401af03c3006bc29f401af0529006bc075c01af0299006bc0c5c0b8900b380b3802ce036a00b38593802ce0ffa00b382b2802ce0f1e00b38385802ce066600b3818e802ce0d4a00b3852e802ce14b600b382ab8154a00b30167002cc06d400b307fd002cc2bd400b30565002cc041400b30005002cc007400b30853002cc015c00b302f3002cc248c00b30347002cc00e400b30025002cc095400b30b27002cc132c00b304ab002cc12b400b304a9002cc1e4400b300590059c14a401670afd0059c22cc016702330059c0c74016701b10059c240c016703cd0059c223401670097035040166000a0059800e8016610a60059802b8016605e60059849180166068e00598265801660ffa005981a58016615ea0059801c80166004a00598269801660a06005980fd80166164e005985a380166060a005982b2801660ace0059827a801660956005982548016609b2005982f78016616820059814c801660c860059832380166062e005981068016603b6005985b081a8200af001d002bc132c00af07fd002bc0d2c00af0af5002bc001400af0853002bc00e400af0025002bc134c00af0503002bc07ec00af0309002bc159400af0255002bc2c9c00af0b47002bc0c1400af0567002bc13dc00af04f5002bc12ac00af04a9002bc2ddc00af05b3002bc09a400af031d002bc0c5c00af0221002bc083400af0215002bc2c8400af0057002cc2be400b30afd002cc2dd400b30529002cc075c00b30299002cc0cb400b302b3002cc17bc00b30625002cc191c00b302fd002cc076c00b300b3002cc016401af00d7006dc041401b70b61006dc2bdc01b7016703504035e0f1600d782f08035e0ac200d782ae8035e0ab200d782aa8035e095a00d782558035e095200d782578035e0c0200d782a48035e0f2200d7827d8035e152200d781ea8035e12ae00d780d78035e1172092a805fc11d4017f0105005fc0534017f0af7005fc06740b7d00b38265802ce0ffa00b381a5802ce09a600b38281802ce10a600b380fd802ce15ea00b3801c802ce095a00b38426802ce128200b382d0821fa00b303e7002cc0eac00b303bd002cc2dcc07c1) (ReplayFast.packedGroup 3 0x1d827a800760ab6001d82af800760b6e001d82be8007609ee001d82b28007609f2001d827d800760812001d82b480076112e001d850a800761076001d85a3800760966001d825880076036e001d80dc800760d4a001d8350800760666001d818b8007614ae001d83fa800760cde001d82058007607be001d80e9800760e8204028002c2d1c000b07fd0002c2bd4000b05650002c159c000b034b0002c12ac000b04ad0002c12a4000b07910002c13ec000b04f90002c13d4000b04af0002c0014003b001d0012c132c004b08530012c00e4004b02550012c009400af04d3002bc07ec00af0503002bc015c00b30347002cc0bcc00b30923002cc184c00b300590059c25540167042d0059c15a40167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x561000ec1574003b0591000ec154c003b083b000ec296c003b09f1000ec159c003b04ab000ec12b4003b04a9000ec1e44003b04b5000ec12bc003b040f000ec20d4003b001d0012c2974004b031d0012c20a4004b03f10012c218c004b05470012c24b4004b03df0012c07741109001d83c5800760bc2001d83fe8007615ea001d83d480076142e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xaf5000ec0014003b07a9000ec285c003b04f5000ec156c003b055f000ec16dc003b057d000ec13dc003b0565000ec13e4003b04fb000ec1024003b0569000ec225c003b) (ReplayFast.packedGroup 0 0xec1e2c003b05e1000ec1ff4003b))))))
def a8 : List (Nat × Nat) := [(2,0x7e030414607d), (14,0x7f03f01520a304e82000fa071), (95,0x10007d03a01c40c205e02e013c05a019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a1002bc17f400af01db002bc035c00af0aef002bc100c00af08f5002bc190400af05b1002bc0a0400af0519002bc087c0c890025857a80096000a0025820580096168e0025823180096003a002581c38009608a6002583fe800960f16002582f0800960f52002584ed80096107600258182800960ace0025827d80096095e002580b88009602fa0025805880096080a00258150800960bfa002580128015e061a005780208015e073e005780ed8015e01ae005782018015e11ea0057808a8015e00ae00db81938036e0cb600db843b8190201af07fd006bc12b401af04a9006bc14a401af01d302e9402c615ea00b18002802c60f5200b182ad802c60abe00b185a3802c60ffa00b182b2802c60f1600b182f0802c613ea00b18027826fa00af055b002bc157c00af078b002bc178400af07fd002bc27c400af09db002bc0d2c00af0563002bc2b1400af0589002bc1b7400af0aef002bc0c0c00af0641002bc1b3400af0281002bc0be40c8d0025827d800960ffa0025857a800960ace002583c5800960bc200258002800960f52002584ed80096095e002582fe8009602e20025825380096168e0025823180096070e00258229800961076002581a480096004a005784368015e022a0057836c8015e122e0057849b8015e0606005781cf8015e158a005780ed8015e03ea06dc8012c0684004b01730012c11dc004b01230012c20f40d15001d857a80076000a001d82048007609f6001d83d4800760ab6001d82af800760b6e001d83b7800760ad6001d83c5800760bc2001d83fe8007613e2001d84ed800760ac2001d82ae800760b22001d841d80076168e001d82b2800760ace001d825780076003a00258570800960546002583748009615560025810f800960816002583d1800960782002585598009608060025847a80096022a002580eb80096004a0057802b802c60a5e00b1855c802c6080a00b184fa802c6105600b180588035e02fa00d784df8035e061a00d780238035e0c8a00d780ed80e7a016304750058c11a4016304a70058c156c0163055f0058c1e2c016305e10058c1ff4016309f10058c22ac016306cb0058c1e140163016b0058c046401630a770058c2bdc016301490058c061c0163019d03634015e0ffa005782b28015e0f520057854c8015e0ab6005782af8015e0f16005782f08015e13e20057850b8015e06de005781878015e081e0057841a8015e017a005784868015e037208e08012c2bd4004b00050012c20ec004b001d0012c2b84004b040b0012c2d1c004b021f0012c2acc004b04030012c0454004b04690012c1ea4004b07fd0012c1594004b03df0012c130c004b07f50012c0ccc004b09fd0012c06e4004b0025002bc1c7c00af031d052e4009615ea002580028009610760025800e8009615c20025820580096168e0025810f8009615660025820180096022a00258234800960fea002581998009613fa002580be8009611ea002583fe800960ace002581518009608120025827d800960f52002582ad800960abe002582db800960ede002582b5800960f16002582f08009613b6002582b280096095e0025829780096004a0057855c8015e0496005782028015e073e005784fa8015e008e09be800ec1e2c003b05e1000ec1ff4003b0af5000ec0014003b07a9000ec285c003b04f5000ec156c003b055f000ec16dc003b057d000ec1584003b055d000ec1644003b0553000ec153c003b054d000ec152c003b04fb000ec1024003b0569000ec27c4003b0a0d000ec0dbc003b083b000ec2d1c003b0305000ec1594003b0567000ec13e4003b04f7000ec12dc003b04b3000ec12ac003b0407000ec2854003b0a5b000ec225c003b001d002bc015c016300b30058c1e8c01630a450058c02c401af03df006bc130c01af07f5006bc009401af0333006bc092c01af0229006bc091c01af06a5006bc0e7c01af0223006bc0fc401af015d006bc2d0c01af0303006bc176c01af06b1006bc00d40efd00b3825a802ce096600b38166802ce03ba00b381058194201630af50058c00140163078b0058c1784016305610058c1574016305910058c154c0163083b0058c101c01630a5b0058c0074016300570058c02cc016303f10058c1ff4016307a90058c285c016304f50058c156c0163055f0058c16dc0163057d0058c13dc016305650058c13e4016304fb0058c1024016305690058c225c01630a150058c12d4016304b10058c1e8c016300b1006bc263c01af03c1006bc135c0ef500b383c5802ce0bc200b383fe802ce15ea00b383d4802ce142e00b3827a802ce0ab600b382af802ce0b6e00b382be802ce09ee00b382b2802ce09f200b3827d802ce081200b382b4802ce080e00b3844b802ce142a00b38506802ce06de00b382b0802ce0aba00b382c8802ce107600b382b3802ce096600b3802c802ce0f4600b38058802ce0efa00b381e0802ce011a00b38472802ce02c606a08058c1e2c016305e10058c15840163055d0058c1644016307a30058c1ff4016307a90058c285c016304f50058c156c0163055f0058c16dc0163057d0058c13dc016305650058c13e4016304fb0058c1024016305690058c225c01630a150058c28340163036f0058c0c5c016302130058c1a84016303c10058c058c11c9005981668016603ba00598105814e200af083b002bc1ff400af0af5002bc159c00af04ab002bc12b400af04a9002bc1e4400af04b3002bc12bc00af031d002bc009400af03df002bc00e400af039f002bc02c400af00bb002bc0fc400af092d002bc0b3400af01dd002bc082c0a71003983c5800e60bc2003982b0800e60aba003982c8800e60ffa003982b3800e6100e0039840c800e60f460039805780fc2004b07fd0012c1e2c004b05e10012c2bd4004b07a90012c276c004b083b0012c2d1c004b03050012c159c004b04fb0012c12dc004b04b30012c12bc004b06050012c130c004b02250012c089c004b02d50012c142c004b04e10012c07bc004b01db0012c079412c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x529006dc074c01b70781006dc09c401b70657006dc192c01b70a05006dc0ccc01b70701006dc17d401b7033d03404035e09f600d783fe8035e15ea00d782b38035e0f1600d782f08035e000a00d783d48035e13b600d782578035e0bfa00d7841d8035e054200d782058035e081200d782ad8035e0abe00d782db8035e0ede00d782b58035e168e00d782568035e095600d782548035e063e00d782d88035e121a00d7847a8035e0a3200d7855c8103a00af0005002bc2bd400af0387002bc1ff400af078b002bc178400af07a9002bc276c00af083b002bc2d1c00af0567002bc0d2c00af04fb002bc12bc00af04ad002bc12ac00af04a9002bc0c3400af004f002bc010400af0405002bc0e7c00af) (ReplayFast.packedGroup 2 0x6bc1ff401af078b006bc178401af0af5006bc001401af07a9006bc276c01af09f1006bc158c01af055b006bc157c01af0b47006bc102c01af0025006bc22ac01af0589006bc2b1401af0463006bc181401af001d006bc20ec01af0305006bc159c01af0561006bc13ec01af04af006bc12ac01af02a1006bc17f401af00d7006dc15b401b7))))
def a9 : List (Nat × Nat) := [(14,0x1f80a9051827410007d), (18,0xbc83f01f00a905182000fa037), (28,0x7f830014609f04e810007e037), (43,0x17807e035c1520a304e01f40f2021), (44,0x3fc19e0bb05782a414c091), (88,0x5801f80a304001f40c201d), (89,0x1fe0cf05782a4146091), (107,0x7e03e01c20a905182000fa037)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55b0012c157c004b05b70012c15f4004b04fb0012c1024004b05690012c20ec004b03050012c1594004b05670012c13e4004b04f70012c12ac004b04a90012c100c004b08f50012c17bc004b00070012c0a64004b0025002bc101c00af0a15002bc225c00af0143002bc036c00af0b31002bc057c00af017f002bc067c00af03c1002bc16c400af01d9002bc102c00af007b002bc1f2400af0b67002bc1aec00af045d002bc118400ad007b80ee801ee04120652802bc0ebc00af07a9002bc1e2c00af05e1002bc158400af055d002bc164400af07a3002bc26e400af0055002bc29dc00af073f002bc253c00af03f1002bc103c00af024704064009615ea0025800280096003a002581d780096168e0025820180096000e0025847a8009608ce002583c5800960bc2002582b0800960aba002582c8800960aa6002582a7800960a9a002582a5800960f52002582ad800960abe002583fe80096142e002585068009613b6002581b78009608120025841d800960aca002582b3800960dd200258572800960f46002581e080096148a00258044800961532002580128015e08160057802b801ee166a007b8596801ee10f6007b8042801ee081e007b8361801ee1656007b8164820da00af03c1002bc115400af07fd002bc159400af07a9002bc1e2c00af05e1002bc158400af055d002bc164400af07a3002bc2a6400af0089002bc0dbc00af0a0d002bc154c00af054f002bc153400af054b002bc291400af055b002bc157c00af09f1002bc0d2400af04af002bc12b400af04ab002bc12a400af03df002bc015c00f700e3003dc04f400f700df003dc29dc00f70b6b003dc01ec013b0087004ec03fc013b06b9004ec2ccc013b0053004ec103c013b0573004ec20d4013b00ed007e4015e07be005782628015e07820057822a8015e0ffa005782b28015e0f52005783c58015e0bc2005782b08015e0aba005782c88015e0f460057854c8015e0112005782ad8015e0abe0057850b8015e141a0057825b8015e09660057835d8015e03560057803d8015e010a005785b58015e16660057851a8015e14ba0057806c8015e00aa0057818e8015e0e6a0057819e80892004b04750012c0224004b04670012c0454004b0aa50012c0514004b017504fe40076000a001d841d80076168e001d857a80076095a001d8255800760952001d800e80096070e002580128015e07be005783fa8015e06660057806b8015e08060057802b80276013a00e5828c8039602e200e5857080396081600e5823480396022a09fc806bc1fd401af0333006bc130c01af0477006bc1ea401af07fd006bc159401af034b006bc1e2c01af05e1006bc12cc01af04b1006bc0c7c01af02c7006bc074c01af09fb006bc0b1401af086d006bc102c01af0689006bc0c5c01af0407006bc048c01af014b006bc129c01af0b29006bc1a8c01af019f02df40276000a009d857a80276004a009d81ef802760986009d85a380276003a009d81c38027608a6009d841d80276095a009d8255802760952009d82018027611ea009d802b802760a32009d857080276043e009d855b80276104a009d856b802760816009d817c802760cd6009d823480276022a009d8349802760d9a009d8020802760606009d81cf80276048a0750802bc1ff400af0af5002bc159c00af0005002bc20ec00af08f5002bc0a6400af0025002bc0f7c00af07f5002bc0ccc00af04c3002bc007400af0387002bc1e2c00af05e1002bc158400af055d002bc164400af0553002bc153c00af054d002bc152c00af07a9002bc156c00af055f002bc27c400af0a0d002bc0dbc00af0b47002bc0c1400af0565002bc13dc00af04f5002bc12bc00af04ad002bc12ac00af04a9002bc0ce400af00db002bc189c00af015d002bc06dc00af0167002bc02c400af0405002bc015c013b030d004ec07d4013b039f004ec05ec013b0763004ec2d0c013b031d004ec2974013b08bf004ec091c07e1005783fe8015e0aca005782b38015e14a2005780fb8015e14ba0057816c8015e063a08028012c2d1c004b00050012c2bd4004b001d0012c0e1c004b04530012c1e2c004b05e10012c1ff4004b07a90012c285c004b04f50012c156c004b055f0012c16dc004b057d0012c13ec004b04090012c15a4004b09f10012c276c004b083b0012c1594004b05670012c13e4004b04f70012c12bc004b04630012c009400af0ae1002bc295c00af02c7002bc101c00af0333002bc100c00af08f5002bc285400af0897002bc0a6400af0057004ec1014013b05fd004ec035c013b00db004ec056c013b01b7004ec1b64013b030d004ec2944013b0717004ec103c013b0a5d004ec21dc013b0835004ec027401cb077f0072c060c0d9100db83c58036e0bc200db83fe8036e0f5200db850b8036e09ea00db82ad8036e0abe00db82db8036e0afa00db827b8036e0aca00db827c8036e09f600db82048036e0ad200db844b8036e142a00db825a8036e096200db83528036e129200db819a8036e029a00db818b8036e078200db80ec819b201af04fb006bc1ff401af0af5006bc159c01af078b006bc178401af07a9006bc276c01af04af006bc17f401af083b006bc2d1c01af0303006bc006401af001f006bc0e7c01af0ac5006bc076c01af01f5036e4015e08ee005785a38015e08a6005783c58015e0bc2005782b08015e0aba0057857a8015e000a005782c88015e0aa6005782a78015e0a9a005782a58015e0f52005782ad8015e0abe005783fe8015e13e2005782b28015e1056005780278015e0242005784df8015e117a005780888015e0266005780988015e0d1a005784f6823fa004b00050012c2bd4004b001d0012c0e1c004b04770012c2d1c004b04530012c1ea4004b055b0012c157c004b078b0012c1784004b07fd0012c27c4004b09db0012c1594004b03490012c158c004b040b0012c129c004b0025002bc22ac00af0589002bc015c01af00d7006dc101401b709f5006dc1d2401b709bf006dc272c10d9) (ReplayFast.packedGroup 3 0x5782548015e00ba005784dc8015e10f6005780298015e00aa005782628015e0ae60057853b8015e01d6005780398015e028e0057802b8035e0a2e00d7828c8035e013a00d782078035e165e00d7841a8035e030200d7818e8035e0e5e00d781128035e067a06c8804ec1ff4013b0af5004ec159c013b02c9004ec0b8c025d005783fe8015e0aca005783d48015e1532005783c58015e0bc2005782b08015e0aba005782c88015e0aa6005782a78015e0a9a005782a58015e141a005781b78015e02c6005783998015e1486005780c08015e063a005784068103a004b0b470012c2bd4004b00050012c0074004b03af0012c119c004b078b0012c1784004b07fd0012c1ea4004b0a170012c13d4004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5782c88015e0f460057854c8015e004a0057818f8015e10da0057841d8015e0ace0057814e8015e003a005781d78015e142e0057827a8015e0ab6005782af8015e0b6e005782be8015e0aa6005782a78015e0a9a005782a58015e09f6005782048015e0ad2005784f88015e141a005781b78015e096e005782598015e095e005782568015e0956) (ReplayFast.packedGroup 1 0x15e0ffa0057857a8015e0aca005780028015e0f52005783c58015e0bc2005782b08015e0aba))))
def a10 : List (Nat × Nat) := [(14,0xfc054828c10007d), (18,0xfc064028c10007d), (43,0x3f01f20ae05182000fa027), (61,0x34019e0af0568244118088), (78,0x3fc1f80f907883401920a3)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe58267803960f0a00e581f880396005e00e5836a80396032a06c4806fc12ac01bf0005006fc2bd401bf04a9006fc12b401bf07fd006fc159401bf07a9006fc0dbc01bf078b006fc178401bf0561006fc157401bf0591006fc154c01bf054f006fc153401bf054b006fc007401bf03af006fc2d1c01bf0467006fc009401bf031f006fc21b401bf005d006fc1e8c01bf0057006fc102c01bf00bd006fc146401bf04a7006fc20ec01bf0567006fc0a7401bf0529006fc276c01bf034b006fc037c01cb03170072c022401cb03c10072c2aac01cb03870072c2c1c01cb01bb0072c067401cb01a10072c297401cb00b10072c0b2401cb04050072c0b9401cb063b0072c0ccc01cb05110072c2a1c01cb0ac504d54037e0ffa00df82b28037e0f5200df854c8037e0f1600df82f08037e0ac200df82ae8037e0b2200df82a98037e0a9e00df82a68037e0a9600df85068037e06de00df806f8039601b60a42806fc1ff401bf0349006fc021c01bf019b006fc2c1c01bf0387006fc2aac01bf03c1006fc11d401bf083d04e24036e153200db83c58036e0bc200db83fe8036e141a00db85228036e0d8600db854e8036e00aa00db8039829da01b30a99006cc1e2c01b305e1006cc1ff401b30a0d006cc057c01b30163006cc290c01b30a9d006cc28fc01b30073053b402f6153200bd83c5802f60bc200bd83fe802f6141a00bd8522802f60ab600bd82af802f6142e00bd850a802f6029600bd83e3802f614ce00bd846c802f602c600bd80bf802f614d200bd8521802f6153a00bd8039829da00bb07fd002ec1e2c00bb05e1002ec2bd400bb0005002ec1ea400bb0025002ec0c7c00bb086d002ec14a400bb083b002ec159400bb0567002ec13e400bb04f5002ec12d400bb04b3002ec12c400bb06e9002ec077400bb0407002ec187c00bb014b002ec0174017b031d005ec02f401b30209006cc1c3c01b30651006cc1df401b30387006cc0b3401b303f1006cc048c01b3040f006cc297401b301bb03f1402f600ba00bd818e802f60ffa00bd83c5802f60bc200bd857a802f6000a00bd83d4802f6004a00bd818f802f610da00bd82b3802f6107600bd8374802f6080e00bd80a5802f6142e00bd827a802f60ab600bd82af802f60b6e00bd82be802f609ee00bd82b2802f609f200bd827d802f6081200bd82b4802f6112e00bd850a802f6003a00bd81d7802f60ac200bd82ae802f60b2200bd82a9802f60a9e00bd82a6802f60a9600bd81b7802f6168e00bd8494802f6078200bd828b802f608ea00bd822a802f6132600bd80db802f602be00bd80b0802f60d7e00bd8413802f614ba00bd84ac802f6049203de802ec1ff400bb078b002ec178400bb0af5002ec001400bb07a9002ec009400bb031f002ec21b400bb0567002ec20ec00bb06e9002ec101c00bb014b002ec285c00bb04f5002ec156c00bb055f002ec16dc00bb057d002ec13dc00bb0565002ec13e400bb04fb002ec102400bb0569002ec225c00bb0a15002ec077400bb001d002ec0ebc00bb0349002ec12d400bb04b3002ec174400bb05d7002ec0c5c00bb0209002ec0b3400bb0517002ec0f0400bb040f002ec067c00bb0475002ec115400bb0993002ec03dc00bb000d002ec1f8c00bb0387002ec20a407e1005783fe8015e0f16005782f08015e15ea005780028015e0f52005780128015e063e005784368015e0a520057800e8015e075e005782b08015e0aba005782c88015e0aa6005782a78015e0a9a005782a58015e141a005784ed8015e06de0057841d8015e0aca005782b38015e09f60057825a8015e095e005783d18015e148a0057854c8015e00ae005d805e80176080e005d83e480176142a005d80a5801760a2e005d802e8036611b200d980b18036602ce00d9829780366063a00d9835480366101a00d9803a8036607be00d981f880366117200d981cf80366103200d9854b80366070e00d98270803660cae00d9805880366055200d9850281012017b0005005ec20ec017b07fd005ec2bd4017b0567005ec0094017b029d005ec0074017b03af005ec1ea4017b0565005ec0274017b040f005ec0174017b0317005ec0224017b03c1005ec2aac017b0387005ec036c017b0a5d005ec0c74017b00bd006cc036407bd00db823b8036e0ffa00db83c58036e0bc200db857a8036e000a00db83d48036e004a00db818f8036e10da00db85a38036e003a00db81d78036e08ce00db85068036e13b600db82b08036e0aba00db82c88036e0aa600db841d8036e0ace00db82578036e034e00db80d28036e036a00db80588036e080a00db84b68036e061a00db80fa8036e156a039e806cc131401b307fd006cc181401b3078b006cc178401b30af5006cc001401b307a9006cc009401b3031f006cc21b401b3083b006cc007401b303af006cc159c01b3029d006cc027401b3005d006cc022401b303c1006cc2aac01b30387006cc048c01b30317006cc159401b3055b006cc157c01b309f1006cc103c01b30835006cc0b0c01b30a99006cc276c01b304fb006cc12dc01b304b3006cc12bc01b30225006cc0cf401b302d3006cc138401b300d7006cc218c01b300b7006cc235401b301b5006cc0cd401b300b1006cc18f401b302f102024035e096e00d7825a8035e07e200d782678229200bb07fd002ec2bd400bb0565002ec001400bb07a9002ec156c00bb055f002ec1e2c00bb05e1002ec27c400bb040f002ec20d400bb0a99002ec009400bb031f002ec21b400bb0529002ec007400bb03af002ec285c00bb04f5002ec16dc00bb057d002ec158400bb055d002ec164400bb0553002ec153c00bb054d002ec152c00bb04fb002ec102400bb0569002ec283400bb09db002ec0dbc00bb04b7002ec12cc00bb0b2f002ec0c7400bb00bd002ec030400bb00b7002ec0f7c00bb039f002ec0fc400bb04c5002ec089400bb0a81002ec200400bb0829002ec0cf400bb031b002ec133c00bb0387002ec1b2400bb03c1002ec220400bb01ad002ec00341389) (ReplayFast.packedGroup 3 0x3870017c1864005f04530017c11dc005f04cf0017c0fc4005f06d50017c00bc01bf01950362402f615ea00bd8002802f600ba00bd802b802f6081600bd8253802f60f1600bd82f0802f60ac200bd82ae802f60b2200bd83d1802f60ffa00bd83d4802f6004a00bd818f802f610da00bd8294802f6168e00bd800e802f6075e00bd8233802f60aa600bd82a7802f60a9a00bd82a5802f60ab600bd82af802f613e200bd850b802f606de00bd841d802f60aca00bd81a4802f6096a00bd8258802f6095a00bd8255802f6095200bd805e8037e0a3200df806f80396066a00e584408039601ea00e5807c80396028e00e5855580396043200e5851a80396070e00e5830c8039612ca00e582298039608ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a90017c0094005f031f0017c21b4005f05290017c0074005f03af0017c156c005f055f0017c27c4005f0a170017c20ec005f0b470017c1594005f03490017c12d4005f04b10017c12b4005f04ab0017c12a4005f03350017c2204005f00f50017c03e4005f01470017c052c005f0a350017c1464005f09650017c2aac005f02190017c1e14005f) (ReplayFast.packedGroup 1 0x17c2bd4005f00050017c0174005f00570017c102c005f04a70017c1e2c005f05e10017c1584005f055d0017c1644005f07a30017c1ff4005f))))
def a11 : List (Nat × Nat) := [(23,0xfc05182000fa06d), (43,0x1f80f9057028c10007d), (46,0xfc057828c10007d), (94,0xfc05182000fa03e), (107,0x36c1800be056828c08003a), (108,0x1974b0017105181e409e03e01800bc052012), (109,0x1974b0012e051813c07c03001780ac052012)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x519002ec2aac00bb0387002ec1ea400bb055b002ec1e2c00bb05e1002ec2b9400bb0575002ec13d400bb09db002ec0d2c00bb04d9002ec086400bb02a3002ec007400bb0347002ec2d1c00bb0565002ec2b9c00bb0aed002ec0b2400bb0405002ec103c00bb09f5002ec013c12d5002580028009615ea0025841d8009609560025825480096095a0025800c800960a320025855580096070e0025823b80096168e00258229800960f52002582ad800960f16002582f08009615ca002582ba800960246002583fe800960ace0025815180096003a002581a38009613b60025801280176073e005d80ed8017600ae005d817d801760d16005d818680176009e005d85768101200af07fd002bc2bd400af0567002bc001400af083b002bc076c00af04a9002bc13d400af078b002bc178400af07a9002bc276c00af034b002bc12ac00af04ad002bc006400af0519002bc2b9400af04d9002bc086400af02a3002bc007400af0347002bc12d400af04b1002bc172400af05c7002bc194c00af01f5002bc12e400af04bb002bc09e400af0277002bc18e41235002585a38009615ea0025841d800961556002581c38009608a600258020800960e8a002583918009605f6002583eb80fc200330313000cc007400330347000cc2bd400330005000cc1ea40033055b000cc157c0033078b000cc1784003307fd000cc27c400330a0d000cc276c0033083b000cc0bfc0033036f000cc102400330b47000cc0c1400330567000cc0c3c003304fb000cc12bc003301cd000cc06fc003301d1000cc102c0033040f000cc1014003301f7000cc14bc003302a1000cc0c34003301fd000cc07d400330387000cc0e7c00330453000cc11dc00330025000cc100c003304ff000cc006400af003f002bc00f400af0057002ec0cb400bb011d002ec19f400bb077f002ec1e1400bb0329002ec006c00bb0917002ec1a4400bb03df002ec0c64127d005782298015e0e8a005783468015e0da6005782d38015e0b56005780168015e125e059a800cc1e2c003307fd000cc2bd400330565000cc1ea40033055b000cc157c003305e1000cc27c400330b43000cc12ac003304ad000cc12bc003304a9000cc15840033055d000cc164400330553000cc153c0033054d000cc152c0033036f000cc283400330763000cc276c00330577000cc2d1c003304fb000cc00bc003304e1000cc15ec003302d1000cc00b4003306af000cc1aac00330303000cc006400af031d002bc23dc07bd002f83c5800be0ffa002f857a800be0aca002f83d4800be0ab6002f82af800be0bc2002f84f8800be1686002f8255800be095a002f8257800be0952002f82b0800be0aba002f82c8800be0aa6002f82a7800be0a9a002f82a5800be06de002f8506800be0ec6002f85a3800be158a002f800d800be118e002f8458800be063a00d68012c1e2c004b07fd0012c2bd4004b05650012c0014004b07a90012c156c004b055f0012c1784004b09f10012c20ec004b001d0012c0744004b04050012c0d1c004b01cd0012c102c004b01f70012c07d4004b039f0012c2d0c004b04ab0012c12b4004b04af0012c12a4004b05610012c1574004b05910012c154c004b054f0012c1534004b054b0012c0dbc004b0a0d0012c1d8c004b0b470012c07f4004b03870012c114c004b030d0012c159c004b02a10012c13ec004b09db0012c06fc004b040f0012c14bc004b031f0012c14a4004b02ab0012c21b4004b05350012c19f4004b0a010012c048c004b0ac50012c13c4004b001b0012c0094005f08b10017c00fc0e450025825b80096096a002581f880096099e022a800ec2bd4003b0005000ec1ea4003b078b000ec1784003b0561000ec1574003b0591000ec20ec003b07fd000ec1594003b001d0012c0094005f031f0017c14a4005f086d0017c0174005f07a30017c015c005f0a990017c102c005f04a70017c00bc00eb00b1003ac0f0400eb00bd003ac0e1c00eb0075006fc2c1c01bf0407006fc1f2401bf019f028b402f609f200bd827a802f6096a00bd8258802f6155600bd826b802f603aa00bd830f8186a0163002f0058c2bd4016300050058c0174016300570058c102c016304a70058c1ff4016305650058c1ea40163078b0058c1784016305610058c1574016305910058c1e8c01630a990058c0dbc01630a0d0058c154c0163054f0058c15340163054b0058c2914016300250058c0c7c0163086d0058c2d1c0163001d0058c0ebc016304670058c156c0163055f0058c27c4016303490058c11d4016300890058c02c4017b05bf005ec27fc017b083d005ec03c4017b00ef005ec1224017b09cd005ec1e14017b07f1005ec03fc017b0177005ec1b5c017b06cb005ec121c01f900b18044802c608aa00b180cb802c6033200b18549802c616d60a76803ac00bc00eb0af5003ac001400eb005d003ac015c00eb040b003ac129c00eb078b003ac178400eb0561003ac157400eb0591003ac1e8c00eb07fd003ac1ea400eb0025003ac0c7c00eb086d003ac007400eb03af003ac0e1c00eb0477003ac2c1c00eb0199003ac01d4016303c10058c02240163000d04e2401d6000a0075857a801d6070e0075802e801d600ae00758205801d6094e00758017801d60ffa007583c5801d60bc2007583d4801d6004a0075818f801d610da00758583801d6033a00758058801d6080a007580c9801d6032a0075823b801d6017a0075818e801d60aca007582b0801d60aba007582c8801d60f460075854c801d6168e0075800e801d6075e00758233801d610760075810c801d601be00758562801d601ae007584b2801d600ea00e5853b8039601d200e580c481caa01bf04fb006fc1ff401bf0af5006fc159c01bf078b006fc178401bf07a9006fc276c01bf04af006fc17f401bf0387006fc0c7c01bf086d006fc20ec01bf029d006fc14a401bf0a0d006fc158401bf055d006fc164401bf0553006fc2d1c01bf0657006fc1e0401bf0641006fc281401bf030d006fc2ad4073d) (ReplayFast.packedGroup 3 0x250017c00fc005f00570017c0e7c005f00410017c2d0c005f002f002ec15ec00bb06f3002ec039c00bb002d002ec1aac00bb0729002ec0c7400bb00b5002ec0d0400bb0a0701f84015e004a005780998015e15ea005780028015e0f52005782ad8015e0f16005782f08015e1076005782558015e0952005782568015e00320057828c8015e15ca005782ba8015e09ea005783fe8015e13b6005781a58015e09b2005782b38015e05460057800e8015e0aca0057802b80176061a005d80fa80176080a005d848d8017613ea005d84b580176013a040e802bc015c00bb07fd002ec2bd400bb0567002ec001400bb083b002ec076c00bb0025002ec04cc00bb04ab002ec12a400bb04ad002ec006400bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x591000cc154c0033054f000cc15340033054b000cc1ff4003307a9000cc27c4003309db000cc156c0033055f000cc15dc00330a0d000cc0dbc0033083b000cc2d1c00330565000cc159c003304b5000cc12b4003304ab000cc12a4003300190012c1464004b06e90012c2b94004b0aab0012c1e8c004b05750012c0e1c004b0a450012c048c004b) (ReplayFast.packedGroup 0 0x33078b000cc178400330561000cc157400330af5000cc00140033))))
def a12 : List (Nat × Nat) := [(12,0x7e02b414607d), (14,0x7e028c10007d), (94,0x1f80cc056828c13a091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x523000cc20ec003301db000cc007400330347000cc2d1c0033034b000cc0c340033000d000cc0e1c0033004f000cc1014003302a1000cc141c00330091031f400360ffa000d83c5800360bc2000d857a80036000a000d83d48003613b6000d82578003609f6000d82b380036000e000d81cf800360a46000d841d8003603b6000d800e80036068e000d85a380036060a000d8256800360956000d82548003600ae000d800680066080a0019848d8006603a20019828c8006605460019804e8006615c20019847a800660bde001980eb8191a001b02a10006c1a1c15d50007800e8001e068e000783fe8001e0f16000782f08001e15ea000780028001e0f52000784ed8001e1076000785a38001e0ace0007827d8001e095e0007800380036061a000d802080036008e000d81c380036080a000d82fe80036102e000d8343823d2000f04ab0003c12b4000f04af0003c12a4000f078b0003c1784000f05610003c1574000f0af50003c0014000f05910003c154c000f054f0003c1534000f054b0003c0dbc000f07fd0003c1594000f07a90003c2834000f07630003c0074000f03470003c276c000f083b0003c2d1c000f05670003c1e44000f04fb0003c12d4000f04b30003c001c001b04070006c0734001b01bf0006c0744001b040b0006c103c001b04050006c2994001b01fd0006c0e1c001b000d000cc24b4003301dd000cc0b34003305d7000cc273c00330837000cc0924003303f1000cc064407bd000d80028003615ea000d800e80036000e000d82038003603a2000d8202800361076000d83fe800360ace000d80df80036081e000d80e6800360816000d85328003603fa000d81c3800360f16000d82f0800360f52000d850b8003609ea000d82ad800360abe000d82db800360afa000d827b800360aca000d827c8003609f6000d8204800360ad2000d844b80036142a000d800c800360782000d850680036062a000d804680036001a002f8436800be1662002f81d7800be14ae002f8199800be1292002f80ae800be02c6002f8017801761666005d805d80f7a000f0af50003c0014000f00190003c0f04000f04750003c0074000f078b0003c1784000f05610003c1574000f05910003c154c000f054f0003c1534000f054b0003c0dbc000f083b0003c2d1c000f07fd0003c1594000f05670003c1ba4000f07a30003c001c00bb040f002ec245400bb00c1002ec2b8400bb002f002ec0ebc00bb0065002ec01e400bb0083002ec119c00bb0089054f4001e168e000780028001e15ea0007803a8001e070e000782298001e0ffa000783c58001e0bc2000783d48001e00ba000784368001e0956000782568001e0952000783c88001e120a000782b08001e0aba000782c88001e0ace0007841d8001e0dd2000783d18001e05460007800c8001e07820007800e8001e08120007827d8001e0ab6000782af8001e0b6e000783b78001e0ad6000784ed8001e095e000782978001e0592000780518001e08160007848d8001e10720007808a8001e075e000785078001e000e00b1822a802c6011200b18030822b2014707fd0051c2bd4014705670051c0b2401470b470051c0014014700750051c0e1c014704530051c1e2c014705e10051c1ea40147005d0051c21b4014705610051c1574014705910051c20ec014706e90051c1e8c014700190051c0f040147001d0051c0d1c014709db0051c0d2401470ae10051c20dc014703af0051c00bc014704670051c001c014704550051c02240147003d0051c0194014706df035d401d60ffa007583c5801d60bc20075857a801d6000a007583d4801d600ba00758436801d6095600758256801d60952007583c8801d6120a007582b2801d60ab6007582af801d613e2007585a1801d6003a007581a3801d613b60075841d801d6168e007582b3801d609f600758257801d600ae00758297801d6059200758343801d6080a0075848d801d613ea00758088801d6024a0075841b801d60a420075809a800ba00bb078b002ec178400bb0561002ec157400bb0af5002ec001400bb0591002ec1ff400bb0567002ec20ec00bb06e9002ec1e8c00bb02a3002ec007400bb0347002ec1ea400bb09db002ec0d2c00bb04fb002ec13d400bb04af002ec12a400bb0321002ec136400bb000d002ec0e1c00bb0057002ec14bc00bb009d002ec246c00bb01fd040b4015e003a0057857a8015e000a005783d48015e0ab6005782af8015e0b6e0057841d8015e081e0057848a8015e0146005780e08015e03fa04048017c1e2c005f07fd0017c2bd4005f05650017c1ea4005f055b0017c157c005f05e10017c27c4005f0b430017c12ac005f04ad0017c12bc005f04a90017c1584005f055d0017c1644005f05530017c153c005f054d0017c152c005f036f0017c2834005f07630017c2d1c005f06ad0017c231c005f06ab0017c005c005f07850017c00cc0ae50025805a80096118e0025841981e12001b078b0006c1ff4001b0af50006c1594001b00050006c1ea4001b055b0006c157c001b05e10006c27c4001b0b430006c12ac001b04ad0006c12bc001b04a90006c1584001b055d0006c1644001b05530006c153c001b054d0006c152c001b036f0006c2834001b07630006c0064001b03c10006c11d4001b0b470006c114c001b000d0012c048c004b093b0012c0094005f00b5051240096007e002583c5800960ffa0025857a800960aca002583d4800960ab6002582af800960bc2002584f88009616860025825580096095a00258257800960952002582b0800960aba002582c8800960aa6002582a7800960a9a002582a58009606de00258506800960ec6002584ed800960aee002585a380096096a002581f880096004a002f83c2800be0af6002f800d800be118e002f8357800be063a002f8060800be060e002f8503800be05ba040e8012c00fc004b03090012c0c2c004b04b50012c12b4004b032b0012c039c004b002d0012c1bcc004b06ab0012c1ca4004b031d0012c0d04140d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7fd0017c27c4005f083b0017c2d1c005f05650017c159c005f04ad0017c12ac005f04a90017c0c24005f04530017c00bc00af0405002bc246c00af09f5002bc20ac00af0121002bc070400af01d1002bc103c00af0519002bc0a8c00af009d002bc2b8400af0403002bc0ebc00af0111002bc283c00af01310290400be0ffa002f83c5800be0bc2002f857a800be000a002f83d4800be13b6002f8257800be09f6002f82b3800be000e002f81cf800be0a46002f841d800be03b6002f800e800be068e002f81a5800be0542002f80fa800be0a0e002f8048818fa003307fd000cc1e2c003305e1000cc2bd400330005000cc1ea4003309db000cc12bc003304fb000cc159c00330007000cc0e7c0033) (ReplayFast.packedGroup 2 0xf0af50003c0014000f040d0003c2d1c000f03050003c12ac000f04a90003c20b4000f05ef0003c075c16f90005857a80016000a0007841d8001e000e000d81cf800360032000d81c38003603de000c800cc0064003b001d0017c2bd4005f00050017c1ea4005f055b0017c157c005f078b0017c1784005f))))
def a13 : List (Nat × Nat) := [(2,0x3f014607d), (3,0x7e03401900a8051827412208e), (18,0x1c08d5e11e02a013c07602f010007c03200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8257800360952000d82af800360ab6000d82ab800360aa6000d82a7800360a9a000d82a58003606ee000d84ee800360ec6000d85a380036008e000d837180036026a0ab08003c2bd4000f00050003c1034000f01fb0003c1ff4000f05670003c0034000f08090003c1074000f031f0003c0a64000f01d70003c001c003b021b0322400360ffa000d857a800360aca000d8002800360f0e000d83b7800360b6e000d8257800360956000d8256800360952000d83c880036005e000d849a800361466000d85a3800360abe000d82ad800360aae000d82a9800360a9e000d8300800360a92000d800c800360b1a000d8023800361476000d850f800360f56000d82da80036081a000d80fd800360ace000d81a58003609ea000d81908003609b2000d805e80036053a000d8368800360f62000d83d78003600ba000d800680076003a00568006c0014001b04af0006c12ac001b04ad0006c12a4001b07910006c00bc001b09350006c0174001b07870006c1dbc001b05b70006c157c001b055b0006c155c001b05530006c2bd4001b040d0006c1ff4001b05670006c13d4001b0a3b0006c0d2c001b03210006c1364001b029d0006c07ec001b06d10006c1ebc001b00bd0006c1ec4001b04f90006c1874001b04d30006c0d1c001b000d0032c192400cb02690032c09e400cb04cb0032c18f400cb0b050218401760ffa005d857a801760ace005d82548017609ea005d8002801760f0e005d83b7801760b6e005d851d801760696005d81908017609b2005d814e80176017a005d827c801760c3a005d82b2801761466005d85a3801760abe005d82ad801760aae005d82a9801760a9e005d8256801760956005d8257801760c02005d82a4801760032005d82c680176008e005d850f801760f56005d82da80176081a005d82698017607fe005d802e8019600ae00658032801d6098200758265801d607da0075821c801d6160a00758303801d608620075821e801d604420b0e8032c0d1c00cb0af50032c001400cb040d0032c07ec00cb04d30032c09ac00cb02690032c08dc00cb02210032c10f400cb01c9021840176000a005d81ff80176168e005d8023801760ffa005d83c3801760ede005d82db801761476005d850f801760f56005d857a801760aca005d82da801760956005d825680176095e005d8254801760abe005d82ad801760aae005d82a9801760a9e005d82a6801760a96005d81bb8017613ba005d83b180176096e005d825a80176026a005d855880176063a005d845280176045e005d8116801760af2005d8183801760682005d807380176022e0726802bc2bdc00af06c1002bc045c00af010b03dd400be15ea002f8002800be081a002f80fd800be0f0e002f83b7800be0b6e002f82af800be0ab6002f82ab800be0aa6002f83fe800be1476002f85a3800be0aca002f82b3800be09f6002f8257800be0542002f82fe800be043a002f81bf800be0872002f81a3800be05ee002f8174800be08d2002f853c800be1246002f8218800be164e002f83d7800be000e002f83d8800be0282002f804b800be063e002f822a800be151e002f8435800be02be002f80a7800be0d76002f8471800be05f2002f8236800be0c92002f81ff800be04b6083e800cc2bd400330005000cc1034003301fb000cc1e1c0033076f000cc16dc0033055f000cc156c00330557000cc154c003307fd000cc28ec00330a1f000cc1eac0033043f000cc2d1c00330565000cc159c0033034b000cc13ec003304f9000cc13d4003304af000cc12b4003304a9000cc29b4003301db000cc148c003303ff000cc015c00330479000cc0cac00330587000cc00bc00330321000cc006400bb04d9002ec02f400bb05a3002ec10a400bb029d002ec1b4400bb0271002ec1ec400bb0297002ec087400bb0acb002ec0dfc00bb07af002ec11b400bb0337002ec10e400bb0431002ec0d1c00bb0467002ec298400bb014f002ec050400bb0097002ec238c0251002f83fe800be15ea002f82b3800be03b6002f8002800be1012002f820e800be063e002f814c800be005e0006800cc1ff400330af5000cc159400330005000cc1e1c0033076f000cc16dc00330a1f000cc26f400330a33000cc1034003301fb000cc159c003301db000cc015c00330a6d000cc0ffc0033055f000cc156c00330557000cc154c00330a3b000cc2d1c0033034b000cc13d4003304a9000cc0c8400330117000cc1364003300bd000cc0a74003306d1000cc1ec400330019002ec1ebc00bb001d057b4015e0ffa005780028015e0f0e005783b78015e0b6e0057851d8015e095e0057827d8015e15ea005782b38015e0a460057850f8015e0f56005782068015e168e005781828015e0f76005782bc8015e064e005780f28015e12ce005783168015e047605088017c1ff4005f0af50017c159c005f01db0017c0014005f040d0017c0c44005f04c70017c086c005f0af30546400760ffa001d8002800760f0e001d83b7800760b6e001d818f8007610d6001d857a800760aca001d80b3800760272001d800e800be0862002f840d800be012e05c2800ec0014003b0787000ec1dbc003b05b7000ec157c003b055b000ec155c003b0af5000ec1034003b07fd000ec159c003b0221000ec1ba4003b05c9000ec1e8c003b02fb038240066000a0019857a80066081a001985368006607fe001983fe800660ace001980ed8006603f600198269800660f0e001983b7800660b6e001982af800660ab6001982ab800660aa6001981a58006609f20019827a80066068e001985bb800660f5e0019800380066063e001982948006610d60019805e800660c3a001983d880066001a001983248006604d20019813c8006609960019831e80066160a04308006c0014001b07870006c1dbc001b05b70006c157c001b055b0006c155c001b0af50006c1034001b07fd0006c1594001b02210006c0834001b0b290006c10c4001b07a30006c0724001b0b050006c053c001b08a70006c22740879) (ReplayFast.packedGroup 3 0xd80eb800360f62000d8006800760f5e001d82f78007608ce001d80448007615aa001d8309800760862001d8434800760cd2001d853080076113e001d849a80076065a001d809b80076008e001d808881482001b031f0006c0014001b07870006c1dbc001b05b70006c157c001b055b0006c155c001b05530006c153c001b04ad0006c12ac001b04a90006c12bc001b06010006c1524001b00190006c1634001b0af50006c1034001b01fb0006c1ff4001b0a3b0006c2ddc001b070b0006c0d1c001b031d0006c0034003b0429000ec0874003b0ad1053c400360ffa000d8002800360f0e000d83b7800360b6e000d851d80036143e000d83d58003615ea000d82b2800360b6a000d825580036095a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd82b380036000e000d80ee800360f46000d82b2800360516000d80ef800361476000d850f800360f56000d82a9800360a9e000d8256800360956000d825480036095e000d8300800360a92000d800c800360b1a000d82da80036081a000d80fd80036168e000d8182800360f22000d827c8003609ea000d840480036083a000d818f800360b4a) (ReplayFast.packedGroup 1 0x36000a000d83c3800360ede000d82db800360abe000d82ad800360aae000d83fe8003615ea))))
def a14 : List (Nat × Nat) := [(3,0xfc051827412208e), (6,0xfc051827412204c), (12,0xfc051827c13a091), (43,0xdd816004001840bc0540280134040019), (46,0x3f014609d048818409a03a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5650020c290400830a1f0020c26f40083004f0020c152c008309dd0020c0ddc008307d50020c290c008307db0020c03740e61001d8002800760f0e001d83b7800760b6e001d82af800760ab6001d82ab800760aa6001d857a80076081a001d8491800760f62001d800c800760f46001d821880076011a001d81bb800760ffa001d84ee800760aca001d82a7800760a9a001d82a580076148a001d852080076143e001d8257800760956001d8256800760952001d83c880076001a001d849a80076137a001d85a3800760c02001d8003800760b0a001d8027800760a92001d82c680076003a004180178010607fe004184f480106016a0041845f8010601060a428017c1ff4005f04b70017c12d4005f04ad0017c17dc005f04cd0017c2294005f06f3011740076000a001d83c3800760ede001d82db800760abe001d82ad800760aae001d82a98007615ea001d8206800761246001d83d8800760032001d83d1800760862001d80468007606ee001d83fe8007613ba001d82b2800760a9e001d82a6800760a96001d8522800761482001d850f80076095e001d825580076095a001d8254800760f22001d800680076126a001d84de80076168e001d830080076000e001d82c280076009e001d83de80076086a001d818e80076105e001d8041800761486001d84728007613d2001d811880fb2003307fd000cc2bd400330565000cc001400330787000cc1dbc003305b7000cc287c003304af000cc12ac003304ad000cc12a400330791000cc003400330935000cc26f400330a33000cc2d1c00330601000cc157c0033055b000cc155c00330553000cc153c0033054d000cc001c00330585000cc013c0033040d000cc159c00330549000cc12d4003304b3000cc2d7c003306e9000cc27540033020d000cc180c0033043d000cc10c4003307b1000cc1744003303ed000cc07240033031d000cc08cc0033023f000cc28bc003303ff000cc16340033097d04044003615ea000d800280036081a000d83fe800360ace000d825580036095a000d8254800360f22000d825a800360966000d825780036001a0019849880066003a0019817b800660032002f81ec800be041a002f811f81742003b07fd000ec2bd4003b0567000ec12ac003b04ad000ec12a4003b0791000ec12bc003b0005000ec0034003b0931000ec076c003b04fb000ec1e1c003b076f000ec16dc003b0a3b000ec17f4003b040d000ec080c003b02a1000ec001c003b034b000ec141c003b0091031f40066000a001982188006615ea001982068006604060019810e800660872001983c3800660ede001982db800660abe001982ad800660aae001982a98006614f2001983d7800660282001982568006609560019825480066095e00198300800660a9e001982a680066000e001982c2800661246001983d88006608e6001980d1800660ffa001982b28006614820019818a800660ace001983c880066001a001984988006603b6001985a38006608d2001981508006605fe001981a38006605d200198547800661096001984f48239a001b04ad0006c12ac001b04a90006c12bc001b06010006c0014001b07870006c1dbc001b05b70006c157c001b055b0006c155c001b05530006c153c001b054d0006c001c001b05850006c2bd4001b040d0006c2d1c001b07fd0006c1594001b00410006c0074001b07a30006c0064001b000d0017c0bdc005f0a61021840076000a001d857a80076081a001d810180076043a001d821c800760ffa001d82b3800760542001d8003800760f0e001d83b7800760b6e001d82af800760ab6001d82ab800760aa6001d85a380076095a001d82548007616be001d8374800761516001d84ea8007603ba001d810680076087a001d8218800760f5e001d8322800760386001d80d18007612d2001d830b800760642086a8006c2bd4001b00050006c1034001b02030006c0874001b00190006c0d1c0019001982568006609560019825480066095e0019830080066000a001983c3800660ede001982db800660abe001982ad800660aae001982a9800660a9e001982a680066000e001982c280066168e00198020800660a96001981bb800660ffa0019857a800660aca001984ee800660ec6001981858006609f6001982b3800661476001982fe80066081a001981018006608a60019850f800660f56001981a5800660536001982838006602a20019821e80066065a001981ff8006601820019839180066007e0a4c8006c0014001b07870006c1ff4001b0af50006c1594001b0a410006c12ac001b04ad0006c12bc001b04a90006c1dbc001b05b70006c157c001b055b0006c155c001b05530006c153c001b054d0006c152c001b03770006c2774001b07630006c1034001b02f70006c0ba4001b04310006c10f4001b01a30006c030414c5000780028001e0f0e000783b78001e0b6e000782af8001e0ab6000782ab8001e0aa6000782a78001e0a9a000782a58001e0ffa0007851d8001e13ba0007857a8001e081a000781bb8001e0aca000782b38001e095a000782558001e0952000782578001e0c02000782a48001e03f60007800c8001e0b1a000783b18001e000e000d80ef8003603ba000d8148800360f46000d852080036001a001d821480076043a001d81bf8007605ee001d817480076068e001d821880076087a001d8530800760346001d80608298a001b00050006c1e1c001b076f0006c16dc001b055f0006c156c001b05570006c154c001b000d000ec0c84003b00bd000ec1ec4003b07fd000ec2bd4003b0567000ec001c003b01dd000ec1e8c003b0a3b000ec287c003b07ab000ec1594003b054f000ec12b4003b04ab000ec12a4003b04af000ec1804003b0549000ec0064003b058d000ec16d4003b054d000ec152c003b0377000ec2774003b0763000ec1034003b0b47000ec011c003b0a33000ec0174003b046d000ec21d4003b00b5000ec2ac4003b0079000ec04d4003b0755000ec015c003b03bb000ec0d1c16ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41849a80106137a0041851980106168e00418300801060aa6004182a7801060a9a00418003801060b0a0041802780106060a004181ff8010613d20041837d8010606560041826f801060f7600418377801060216004183028010609820041810280106067a0041802080176016e005d821e801761132005d821c80176160a005d82958146a008300050020c12bc008304ab0020c12b4008304a90020c1e440083000d0020c24d400830b470020c042c008306010020c1e1c0083076f0020c16dc0083055f0020c156c008305570020c154c0083054f0020c1534008300070020c161400830af50020c1034008309230020c1ec4008304730020c0064008307a30020c10c40083008d0020c1ff40083) (ReplayFast.packedGroup 2 0x41800e801060ffa00418002801060f0e004183b7801060b6e0041851d80106095e0041827d8010615ea004182b3801060a46004180ed80106081a004180f9801060c5e004181818010612c600418218801061246004182af801060ab6004182ab801060032004183d1801060aca0041850f80106095600418256801060952004183c880106001a))))
def a15 : List (Nat × Nat) := [(3,0x7e028c13a091), (6,0x7e0384146091), (12,0x7e02bc146091), (14,0xfc078028c13c091), (23,0x1820be05d828c13c09c), (32,0x1f80f005f02e8146091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d82ab801760aa6005d82a7801760a9a005d8003801760b0a005d83fe801761476005d857a80176081a005d85a380176060a005d82b2801760ace005d82a48017609f6005d8561801760a5e005d8173801760592005d82c680176005e005d83198017607fe005d81a0801760dca005d827380fb200830af50020c00140083040d0020c0074008302210020c0ddc008307fd0020c1e1c0083076f0020c16dc008309dd0020c15940083055f0020c156c008305570020c154c0083054f0020c15340083054b0020c0064008307a30020c291400830a1f0020c12bc008304ab0020c12b4008304a90020c1e440083000d0020c24d4008309bd0020c2d1c008306010020c001c008305850020c013c00830a3b0020c159c008305490020c0c7400830041002ec10f400bb0ac3002ec08f400bb0237002ec163400bb03ed002ec0ffc00bb082f002ec118c00bb097d002ec11bc00bb003f002ec00f400bb0ab5043540106003a00418002801060f0e004183b7801060b6e004182af801060ab6004182ab801060032004183d1801060ffa0041857a801060aca0041850f80106095e0041825580106095a00418254801060f220041800680106126a004184de801061466004185a3801060c02004182a9801060a9e004182a680106000e004182c280106009e00418206801060082005d802e8018e0f62006380448018e0776006382638018e147a006384248018e104a006381998018e08720063817c8018e08d2006380e28264200bb031d002ec2bd400bb0005002ec103400bb001d002ec088400bb0377002ec1ff400bb0787002ec1dbc00bb05b7002ec277400bb0565002ec157c00bb055b002ec155c00bb0553002ec153c00bb054d002ec152c00bb0019002ec1e8c00bb0a45002ec287c00bb04af002ec12ac00bb04ad002ec12a400bb0791002ec003400bb0935002ec26f400bb0a33002ec2d1c00bb0601002ec001c00bb0585002ec013c00bb0453002ec28ec00bb0549002ec0d2c00bb04f5002ec12d400bb04b3002ec12c400bb04d1002ec169400bb05c7002ec1db400bb09e1002ec0bec00bb07af002ec119c00bb005d0031c163400c7082f0031c2e0c00c7003f0031c1eec00c7002d04f9401760962005d825a8017615ea005d800280176081a005d800e801760442005d8268801760b8e005d817d801760f0e005d83b7801760b6e005d82d2801760f66005d82548017609ea005d83fe801761476005d81a58017609b2005d85ab801760ace005d8151801760aca005d850f80176095e005d825580176095a005d83c880176001a005d849a80176137a005d851980176168e005d8300801760abe005d82ad801760aae005d82a9801760a9e005d82a680176000e005d82c280176009e005d82298017603e6005d811a8017615ce005d81ff80176059e005d82378017604d2005d842f801760996005d80e2810e20083031d0020c2bd4008300050020c10340083001d0020c0884008303770020c1ff4008307870020c1dbc008305b70020c2774008305650020c157c0083055b0020c155c008305530020c153c0083054d0020c152c008300190020c1e8c00830a450020c2d1c008304ad0020c12ac008304a90020c12bc008306010020c001c008305850020c1e440083000d0020c24d40083004f0020c114c00830a3b0020c287c008307ab0020c0d2c008304f50020c12d4008304b30020c12c400830041002ec0f2c00bb04d1002ec169400bb05c7002ec1ecc00bb09e1002ec0bec00bb07af002ec291c00bb0081002ec020c00bb0861002ec292c00bb046f002ec24c400bb023501ff40106063a004180028010606ee004183fe801060f0e004183b7801060b6e004184ee8010615ea004182b2801060abe004182ad801060aae004182a9801060a9e004182a6801060a960041800c801060f46004185228010614820041850f80106095e0041825580106095a00418254801060f220041800680106126a004184de80106168e0041830080106000e004182c280106009e004183de80106086a00418206801060a9200418189801060082005d82c680176105e005d8041801761486005d84728017613d2005d811880fb2008304ad0020c12ac008304a90020c12bc008306010020c0014008307870020c1dbc008305b70020c157c0083055b0020c155c008305530020c153c0083054d0020c001c008305850020c11cc008303130020c0c7400830af50020c10340083001d0020c0884008307fd0020c159c008302a30020c0ddc008309dd0020c15940083054b0020c0064008307a30020c291400830a410020c2d1c008307910020c0034008309350020c013c008307bd0020c10d4008301f30020c076c0083023b0020c08d4008306490020c0fb4008303ff0020c27a4008302f90020c23940083099f0020c01fc0f29001d80028007606ee001d83fe800760f0e001d83b7800760b6e001d84ee8007615ea001d82b2800760abe001d82ad800760aae001d82a9800760a9e001d82a6800760a96001d800c800760f46001d8522800761482001d8257800760956001d8256800760952001d83c880076001a001d849a800761466001d8206800761246001d8218800760f62001d804680076003a0041802080176063a005d812180176087a005d80e48298a008307fd0020c2bd4008305670020c0074008301db0020c00140083040d0020c07cc008304ad0020c12ac008304a90020c12bc008306010020c1e1c0083076f0020c16dc0083055f0020c156c008305570020c154c0083054f0020c1534008300070020c1614008309230020c1ec4008304730020c0064008307a30020c10c40083008d0020c2d1c008307910020c0034008309350020c013c008304530020c28ec00830a1f0020c1eac008304fb0020c12dc008304b50020c258c008303070020c010400bb05f7002ec133400bb084b002ec229400bb073d002ec138400bb0579002ec1ebc00bb0a95002ec046c00bb0455002ec263400bb068d002ec018c1545) (ReplayFast.packedGroup 3 0x55b0006c155c001b00190006c1e8c001b005d0006c10f4001b0af50006c1034001b00410006c20fc001b03ff0006c02dc001b04ad0006c12ac001b04a90006c12bc001b06010006c154c001b054f0006c1534001b00070006c1614001b046f0006c0ddc001b07fd0006c2774001b05650006c152c001b0a450006c287c001b07910006c0034009f09350027c26f4009f0b470027c013c00c704530031c00ac00c7082f0031c00fc00c7003d0031c1a3400c707610031c1d0c00c709470031c1db400c708090031c1eec00c705a50031c24bc00c7098103d8401760082005d800e80176095a005d8255801760952005d8257801760c02005d8002801760f0e005d83b7801760b6e005d82af801760ab6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x781828001e0ace000782558001e095a000782548001e0f220007827d8001e095e0007800380036003a000d8110800360082000d802e80036107e000d8006800661262001980f98006603b6001982918006612c600198317800660eb20019837d8006605e60019826f8006602de06ee8006c0014001b07870006c1dbc001b05b70006c157c001b) (ReplayFast.packedGroup 1 0x1e0ffa000780028001e0f0e000783b78001e0b6e0007851d8001e15ea000782068001e168e))))
def a16 : List (Nat × Nat) := [(3,0x3f0146091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x807000ec08fc0039000d80028003615ea000d820680036003e000d85368003607fe000d81bb800360ffa000d82b2800360f0e000d83b7800360b6e000d82af800360ab6000d82ab800360aa6000d82a7800360a9a000d82a58003613ba000d80038003606ca000d8408800361506000d851d80036168e000d8182800360ace000d818a800360082000d849080036001a004d83d7801360f36004d821e801360d6e004d8560801360486004d802f80136042e004d80268013e122207b08020c001400830af50020c10340083001f0020c29b4008303ff0020c001c008303650020c10c4008300950020c00dc0083004d0020c02bc0081004d800280136003e004d85a380136060a004d83fe801360f0e004d83b7801360b6e004d851d8013615ea004d82068013603e2004d800e8013614de004d821c8013609a6004d82b280136000e004d81b2801361506004d850f801360f56004d821f801360956004d8256801360952004d83c880136095e004d81f6801360982004d854a801360ea2004d8401801360a5a004d82c3801360606004d819e80136068e004d817480136021a004d829580136126a004d84de81b020083001f0020c2d1c008303050020c1ff4008300050020c1e1c0083076f0020c16dc00830a3b0020c2bd40083040d0020c07c4008300070020c0d94008304310020c0254008300370020c007400830a6f0020c159400830a410020c0c54008304d30020c0ddc0083055f0020c156c008305570020c154c0083054f0020c15340083054b0020c2774008308110020c2a0c008307bd0020c10d4008309a30020c0eec008304c70020c2744008307cd0020c09ac008307b10020c0c7c008303470020c2c7410d500378002800de15ea00378206800de003e00378536800de07fe00378003800de063a00378121800de087a0037842980062003f0005000fc001c003f0365000fc1e1c003f076f000fc16dc003f055f000fc156c003f0557000fc154c003f054f000fc1534003f0af5000fc1034003f0b47000fc12b4003f04ab000fc12a4003f04af000fc1804003f0585000fc0134003f001f001bc08fc006f0243001bc08ec006f0235001bc1e8c006f043d001bc0fb4006f03ff001bc0034009d001f85a38007e000a001f80038007e06ca001f82568007e0956001f82548007e095e001f83008007e0f0e001f83b78007e0b6e001f82af8007e0ab6001f82ab8007e0aa6001f82a78007e0a9a001f82c28007e009a001f82298007e06ee001f83fe8007e15ea001f82b28007e0a96001f84ee8007e1022001f85418007e1476001f82068007e060a001f82b38007e0f22001f800e8007e100e001f83d18007e006e001f84908007e05ce001f83d78007e0f36001f80f68007e08ce001f80478007e0d6e001f84448007e126a001f80208007e004e001f802f8007e003e005d8349801760c16005d8089810e2006f0005001bc1e1c006f076f001bc16dc006f055f001bc156c006f0557001bc1ff4006f0af5001bc159c006f0b47001bc001c006f0365001bc12b4006f04ab001bc12a4006f04af001bc1804006f0553001bc153c006f054d001bc1614006f004d001bc0074006f0807001bc1e8c006f0453001bc0ddc006f0565001bc152c006f09dd001bc2044006f0a83001bc28ec006f0a1f001bc1eac006f040d001bc12d4006f0431001bc0254006f0041001bc013c006f03ff001bc2a5c006f0b13001bc1334006f0579001bc0c1c006f005d001bc1ebc006f09f7001bc00dc00c7005f0031c230c00c70951040440176168e005d800280176000e005d81b280176095a005d8255801760952005d8257801760c02005d83c3801760ede005d82db801760abe005d82ad801760aae005d82a9801760a9e005d82a6801760b0a005d80268017608a6005d81bb801760ffa005d857a801760aca005d82a58017613ba005d840880176081a005d82638017613a2005d8107801760f62005d83cb8017608e6005d800581f82009f00050027c1e1c009f07fd0027c2bd4009f05650027c2904009f0b470027c001c009f03650027c0134009f03770027c1dbc009f05b70027c157c009f055b0027c155c009f05530027c153c009f054d0027c152c009f09dd0027c2044009f0a830027c1034009f00af0027c268c009f09a10027c0eec009f09d101e540106168e0041800280106000e004181b280106095a0041825580106095200418257801060c02004183c3801060ede004182db801060abe004182ad801060aae004182a9801060a9e004182a6801060b0a0041802680106003a004182298010606ee004183fe8010615ea004182b2801060a96004184ee801061022004185418010614760041850f801060f560041821f80106081a004181f680106113a0041826080106152a004183a880106087200418107801060b0e004181818010608d20041826880106021a00418444801060f6200418348801060f9e0041801382162003b0007000ec0014003b0787000ec1dbc003b05b7000ec157c003b055b000ec2bd4003b040d000ec10f4003b083f000ec214c003b03ff000ec0034003b0431000ec2d44003b0019000ec05b4003b03ed000ec13040e3d0019800280066087200198218800660386001983fe800660f0e001983b7800660b6e0019850f8006615ea001982b280066114200198591800661086001981bb800660abe001982ad800660aae001982a9800660a9e001982a6800660a96001984ee80066000e001981b280066102200198541800660f7a0019821a80066081a001981878006614c6001982d78006607b2001980a080066151603ba8006c0014001b03770006c1ff4001b0af50006c1594001b07870006c1dbc001b05b70006c157c001b055b0006c155c001b05530006c153c001b054d0006c152c001b09dd0006c001c001b03650006c2044001b0a830006c1034001b0b470006c0c14001b05670006c2484001b08510006c1ebc001b079b0006c1e8c001b008f0006c1adc001b00b70006c01f4148d) (ReplayFast.packedGroup 3 0x55f000cc156c00330557000cc154c0033054f000cc12b4003304ab000cc12a4003304af000cc180400330549000cc00340033058d000cc02e400330af5000cc103400330431000cc068c0031000d800280036000e000d81b2800360f0e000d83b7800360b6e000d82af800360ab6000d82ab800360ffa000d851d8003615ea000d820680036168e000d82b38003609f6000d8257800360a46000d800f8003603e2000d85368003607fe000d80068007600a2001d82148007611da001d810e8007606fe001d85658007605d2001d821880076087a001d80d1800760032001d801b8007602da001d81f6800760982071e8006c2bd4001b00050006c1034001b07fd0006c159c001b000d000ec0f64003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d82b2800760a9a001d82a58007613ba001d8408800761506001d851d80076143e001d83d580076081a001d8182800760ace001d821e80076107e001d84298007607fe001d805c800761562001d801d800760032001d8490800760f5e001d83cd800761436001d8457800760d6e001d84388276200330005000cc1e1c0033076f000cc16dc0033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d82ad800760aae001d82a9800760a9e001d8256800760956001d825480076095e001d8300800760a92001d8006800760b1a001d80228007606ee001d83fe8007615ea) (ReplayFast.packedGroup 0 0x1d85a380076000a001d80038007606ca001d83c3800760ede001d82db800760abe))))))
def a17 : List (Nat × Nat) := [(6,0x3f014609f), (12,0x1f80f8078028c0fe03b), (14,0x7f03f017c0a3)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d000fc097c003f046b000fc0074003f0961000fc23e4003f05c7000fc1364003f02fb000fc07ac003f0699000fc1974003f00c7000fc1bd4003f04f3000fc0314003f0a2103ef40076011e001d80018007608ce001d8022800760aa6001d82a7800760a9a001d82a580076062a001d825780076095a001d8255800760952001d83d88007610ea001d822a80076003a001f80138007e00ee001f84338007e0d1e001f839d8007e13be001f800b815ca003b0455000ec023c003b0003000ec119c003b0045000ec003c003b07fd000ec0d24003b04af000ec12b4003b04ab000ec12a4003b0699000ec2534003b0447000ec0064003b003d000ec0184003b0aaf000ec1ae4003b005302b940066095e00198256800660956001982548006610ce0019834780066002e05728006c023c001b00030006c119c001b00050006c13f4001b02eb0006c0114001b000f0006c0c14001b03150006c0c74001b04d50006c1ff4001b078b0006c13e4001b012d0006c2c94001b000d000cc286c0033069b000cc16dc00330323000cc041c0033058b000cc0aec0033033f000cc197400330717000cc13cc0de9000d83fe80036004e000d801d8003600fa000d8433800361066000d8361800360d3a000d84078003613ba0a4e8003c154c000f054f0003c1534000f054b0003c1e4c000f00450003c003c000f00050003c1354000f07fd0003c0d2c000f07a50003c1304000f05030003c08c4000f03050003c0c2c000f03150003c0c74000f04f90003c12b4000f016f0003c137c000f050d0003c1684000f06f50003c001c001b07af0006c1e6c001b04670006c023c001b000d000cc0064003b0567000ec1594003b012d000ec2c94003b001d000fc009c003f003b000fc01f4003f06c3000fc1a74003f0055000fc01c4003f0a9b000fc219c149d001d827a800760952001d83fe800760696001d82ef80076000a001d8176800760a9e001d82a6800760a96001d83c980076011e001d802280076001e001d826a80076095a001d825580076095e001d8300800760f16001d850d800760d36001d8402800760b6e001d8083800760b16001d81bf800760b0a001d856380076001607b0800cc023c00330467000cc154c0033054f000cc15340033054b000cc0c540033031d000cc0014003304af000cc12b4003304ab000cc12a40033025d000cc11ac00330515000cc071c003308f9000cc0314003307b1000cc21d4003300c7000cc0324003300cd000cc033c0033094d000cc278c0033073b000cc219c0033005302b9400360a9e000d82a6800360a96000d83c9800360f5e000d80478003608ce000d83cd80036008a000d800780036063a000d80028003609aa000d83fe800360692000d825a800360962000d8006800660aca0019812e8006608d6001983ec80066018a001980638006601920019834c8006610ce0019817d80066088e001982e380066147207b08006c1e4c001b008f0006c119c001b00450006c003c001b03150006c04b4001b0b250006c0a1c001b08930006c1adc001b00550006c009c001b003b0006c01f4001b08670006c1a74001b0a4f0006c01c41535000782a98001e0a9e000782a68001e09820007818a8001e000a0007826a8001e095a000782558001e0952000782578001e0c02000783fe8001e09f20007827a8001e1242000783f78001e124a000783e68001e062e0007812e8001e04b20007812d8001e10ea000782948001e0aca000784ba8001e0c2a000783088001e00560007832f8001e0b0a0007825e819da000b04ad0002c12ac000b04a90002c12bc000b06010002c1524000b07fd0002c2bd4000b05650002c2d1c000b03050002c0014000f03770003c1034000f07870003c1dbc000f05b70003c157c000f09dd0003c287c000f0a3b0003c156c000f07ab0003c155c000f05530003c153c000f054d0003c152c000f00070006c0d94001b08110006c00340033058d000cc01140033001d000cc0c7400330ab1000cc00ec0033001f000cc00dc00330a1b000cc0fb4003303bb000cc08f400330aa7000cc213400330921000cc10f40033001901ff4007e000a001f83c38007e0ede001f81bb8007e0ffa001f857a8007e0aca001f82db8007e0abe001f82ad8007e0aae001f82a98007e0a9e001f82a68007e0a96001f84ee8007e000e001f81b28007e1022001f850f8007e095a001f82558007e0952001f82578007e0c02001f82a48007e001a001f82c68007e168e001f80228007e1476001f83d58007e003a001f818e8007e1562001f804f8007e081a001f81ec8007e1446001f81198007e15b6001f81208007e0472001f82318007e07fe001f821e8007e10a6001f822b8007e0872001f80b480262003b0b47000ec0014003b0007000ec0d94003b0787000ec1dbc003b05b7000ec157c003b055b000ec155c003b0553000ec153c003b04ad000ec12ac003b04a9000ec12bc003b0601000ec1524003b000d000ec1634003b0045000ec0ddc003b07fd000ec2bd4003b0565000ec1534003b054b000ec2774003b0811000ec2a0c003b040d000ec159c003b001d000fc007c008304630020c00dc008303d90020c2b3c008309d90020c2da4008304310020c0c5c008308710020c1ebc0083079b0020c2674008309f90020c117c008301430020c26a410d5003785a3800de000a00378003800de06ca003783c3800de0ede003782db800de0abe003782ad800de0aae003782a9800de0a9e00378256800de095600378254800de095e00378300800de0a9200378006800de0b1a00378022800de06ee003783fe800de15ea003782b2800de0a9a003782a5800de13ba00378408800de15060037851d800de143e003783d5800de0f7a0037821a800de081a00378182800de062a00378520800de017600378558800de134600378041800de077600378490800de13a200378218800de0f620037804a82392003f001d000fc0034003f0af5000fc0014003f040d000fc2d1c003f0305000fc139c07d9) (ReplayFast.packedGroup 3 0x783c98001e008a000780078001e000a0007826a8001e0ffa000781a58001e0f4a000782608001e0a06000781188001e060a0007818a8001e063a0007825b8001e0962000780038003609fa000d825f800360ffe000d80068007e0f5e001f84908007e123e001f818b8007e04ba001f81088007e0aca001f83d88007e10ea001f85928007e050e001f84ba8007e0d3a001f84ca8007e08a2001f803e8007e0fa209988006c0c04001b00050006c13f4001b02eb0006c0114001b000f0006c154c001b054f0006c1534001b054b0006c0c74001b04d50006c0d0c001b07fd0006c0d2c001b04f90006c13d4001b04b50006c12c4001b04a90006c119c001b00030006c023c001b000d000fc1594003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8254800361242000d821980036012a000d83e980036001a001f803e8007e0d3a001f845d8007e0d86001f80378007e0b02001f802d815ca001b00950006c2074001b076f0006c16dc001b07fd0006c0d2c001b04b30006c12c4001b09af0006c105c001b086b0006c27ec001b09d30006c08440f61000782a98001e0a9e000782a68001e0a96) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd840e800360ede000d82db8003613ba000d81bc800360a9e000d82a6800360a96000d83c980036060a000d85918003609f2000d827b80036095e000d8256800360956) (ReplayFast.packedGroup 0 0x360ffa))))))
def a18 : List (Nat × Nat) := [(2,0x1f80a3), (3,0x31a03f81820bf05182400fe03b01b00bc03e019), (6,0xbf00fe06082e01520a304801f807c03b017808003200e), (12,0x16002300a301c008003e01900a0028010004), (14,0x31a02b014603e01e00ec05e02900f8064028011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782c78005e002e003f8041800fe007e0047818b8011e0082004781a98011e0f7e004783e28011e11f205708020c24840083091f03f7400fe09f6003f83c5800fe10aa003f82b4800fe0b6e003f83b7800fe10ae003f8257800fe095a003f8255800fe0952003f8019800fe0ae2003f8490800fe06a6003f801b800fe0f42003f8037800fe0022069c801bc004c006f005303614005e0f160017842b8005e0b6e001781828005e0bc2001782b08005e0aba001782ac8005e0aaa001782a88005e095e001782568005e0956001782548005e0046001783d08005e002e00378009800de0d6200378458800de006a00378186800de144e00378023800de0efe003782c5800de043a016e8011c00c4004700110011c1aac004700230358400ce0f160033842b800ce095e00338256800ce095600338254800ce0066003783d0800de00de0037800881a72006700130019c1b0c006708bb0019c016c1469001f83c58007e0bc2001f83fe8007e000e001f82ab8007e13e2001f82ad8007e0abe001f84ed8007e0b6e001f83b78007e103a001f83c48007e09f6001f842a8007e0ad2001f850b8007e09ea001f82be8007e0f3a001f82bb8007e060a001f818e8007e0ac2001f82ae8007e0ab2001f82aa8007e001e001f80228007e0012001f801f8007e007a001f801d8007e0106001f80548007e003a001f82cc8007e0462001f82c78007e003e00338013800ce0a96003382a6800ce00660037834e800de0d8600378033800de00e2003782ca800de146a0037802a800de0b2600378490800de04220037848f82492006704fb0019c1e2c006708550019c15a4006705b70019c1dbc006705e10019c15840067055d0019c1564006705550019c023c006700950019c164c0067092102b84007e001e001f827d8007e0f16001f842a8007e0ad2001f82db8007e0ede001f80028007e0bc2001f82b08007e0aba001f82ac8007e0aaa001f80378007e003e0033834e800ce0a9a00338047800ce012a00338045800ce0b2a003382c9800ce11fa05708013c0114004f000f0013c13ec004f078b0013c156c004f055f0013c2154004f05690013c16dc004f076f0013c215c004f03050013c0c54004f05e10013c1ff4004f07cf0013c006c004f00930013c0254004f05650013c15c4004f0a130013c24840d6d001f80228007e0b6e001f83b78007e103a001f81828007e000a001f82568007e0956001f82548007e095e001f83008007e0f16001f84a58007e0062001f80378007e0b0a001f82f68007e0682001f80c68007e0efe001f82bd8007e02de001f815a8183a003b0045000ec003c003b04fb000ec1e2c003b055b000ec157c003b0855000ec15a4003b05b7000ec1dbc003b0305000ec0014003b05e1000ec1584003b04b3000ec12c4003b054f000ec0034003b054d000ec1a74003b054b000ec006c003b044b000ec01a4003b0699000ec1ce4003b07b1000ec0be4003b079b000ec15b4003b08fd000ec243c1249001b80228006e0f16001b82ad8006e0abe001b842b8006e0bc2001b83fe8006e141a001b81a48006e095e001b82568006e0956001b82548006e0ae6001b83e78006e0e2a001b834d8006e0d32001b80708006e01e6086c8004c1e2c001305570004c156c0013055f0004c215c001305e10004c1ff4001309f10004c28340013031d0004c15840013055d0004c1564001304af0004c12b4001304ab0004c12a4001306ab0004c1ab40013001b0004c005c001307850004c00d4001300330004c163c001305730004c08c40013054b0004c16640013054f02a64001e060a0007818e8001e000a0007826a8001e0ffa000781a58001e0f16000782f08001e09f60007827a8001e0aa6000783d28001e0a9e000782608001e0462000782a68001e0a06000782a58001e0f26000780078001e008a00078003800260f4e000982008002607f6000981b6800260ab60009850680026142e000984f8800260ad2000982af800260f12000982db800260ede000982be800260f3a00098006800260012001d801d8007600fa001d834e80076149e06c28006c153c001b054d0006c152c001b07930006c023c001b00950006c1ebc001b092102b8400260a9e000982a6800260a96000983c980026008a0009800780026063a000983c5800260bc2000983fe80026001a0009812e800260aca0009842d800261426000984368002610260009834a80026001207ce8006c153c001b054d0006c152c001b07930006c0c14001b00030006c1ebc001b09210006c247c0fdd000383c58000e0bc2000383fe8000e141a000380228000e001e000382a78000e0a9a000382a58000e062a000380028000e09aa000381a48000e096a000382588000e095e000382568000e0956000382548000e062200038001800360d6e000d834c8003605f6000d8079800360b8e000d8436800360f62000d807080036129a000d84bb80036002e05728003c154c000f054f0003c1534000f054b0003c1e4c000f00450003c003c000f00050003c1354000f07fd0003c0d2c000f07a50003c1304000f05030003c0c54000f031d0003c0d24000f04b50003c12c4000f00070006c2074001b076f0006c16dc001b000d000ec1ebc003b079b000ec023c003b001f000ec286c003b06b7000ec1a64003b0565000ec0bec003b00f3000ec1f74003b025d000ec097c003b046b000ec171c003b041f000ec0e4c003b001d0013c0af4004f0301033c4007e011e001f82338007e0ffa001f840e8007e0ede001f82db8007e143e001f83d58007e0abe001f82ad8007e13ba001f81bc8007e008a001f80078007e0aa6001f82a78007e0a9a001f82a58007e062a001f818e8007e000a001f80638007e0076001f803b8007e00fa001f85588007e0aca001f82118007e04ba001f812f8007e04c2001f82358007e018a001f800f8009e11f2002783d88009e10ea0027850c8009e0eaa0027819b8009e0d2e041e800fc10cc003f07df000fc1f2c003f05e5000fc29240a29) (ReplayFast.packedGroup 3 0x1f82f68007e093e0a34800bc1e94002f0557000bc156c002f055f000bc1e2c002f05e1000bc1ff4002f09f1000bc276c002f0305000bc0014002f04d5000bc0d2c002f04a9000bc0024002f0025000bc0cbc002f0927000bc1594002f03e3000bc0f94002f025f000bc095c002f08ed000bc2104002f037f000bc19fc002f07ff000bc0abc002f02b7000bc1e040be5000781828001e062a0007818e8001e000a000783c58001e0bc2000782b08001e0aba000783fe8001e09f60007827a8001e000e001782ab8005e0ab6001784ed8005e141a0017850b8005e13e2001782af8005e0b6e0017842a8005e0ede001782be8005e0ad20017840e8005e0f3a001783c48005e003e001782ff8005e0462))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d817080076047a001d811b800760bfe001d83d2800760b32001d81f48007607ba001d800780076008a001d82ab800760a9e001d82b4800760ab6001d850b800760a9a001d82af800760a96001d82db800760ede001d800680076002e001d801e800760076001d8041800760152001d801380076003a001f80188007e00de001f84648007e0932) (ReplayFast.packedGroup 1 0x1e063a000780028001e0f16000782f08001e0ac2000782ae8001e0ab2000783fe8001e09f6000781828001e000e))))
def a19 : List (Nat × Nat) := [(1,0x1974bf011006082c014605e01f00c005e02900f8064024011), (3,0x6082fc14609001b00bc03e019), (4,0x18d423c0c105f828c0bc036010007c03200e), (6,0x7563a097e01820a304c024006202f), (11,0x11e080030417e0b605180ec06c02f010007c03200e), (13,0x1974b00118088028c06001f00c804401c00a), (17,0x8f017807c03b017807c03200b), (25,0xd5e12e05182400e206e03200f8076030017807c020004), (27,0x9701b807c03001780a403e007), (32,0x30416e0b0054828c130090)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b5002dc12cc00b704b1002dc12a400b70211002dc27ec00b7086f026c401460a9e005182a6801460a96005180028014609aa005183fe8014606960051828180146062a0051827a80146096a0051825980146096200518254801460f4e005184f48014600de005180388014600a2005b83d78016e0422005b84fd8016e10de04d88028c12bc00a304ad0028c12ac00a304a90028c00dc00a300550028c2a6c0ae5003b8007800ee063a003b834e800ee0d86003b818a800ee0ffa003b827c800ee0abe003b83de800ee13ba003b82ad800ee0f4e003b84f4800ee00de003b8038800ee007a003b82b7800ee0ae2003b8028800ee0092003a8028c153c00a3054d0028c152c00a307fd0028c13dc00a304f50028c159400a3004f0028c084400a307af0028c015400a30a9d0028c15fc00a3057d03b44013e000a004f826a8013e096a004f82588013e095a004f82548013e0c32004f84378013e0b8e004f82ea8013e0eca004f816f82c5200770005001dc1354007704b5001dc12c40077025d001dc072c00770619001dc21bc007705c7001dc0cd4007707b3001dc0bec00770109001dc14fc00770159035040096103a002582568009609560025825480096095e00258300800960a9e002582a6800960b06002582a580096000a0025826a800960ffa002581a5800960a060025800780096062a0025818e8009609ea002582598009609620025819b80096164a002583ce8009602ae002580aa8009602a6002582b28009614ee0025854d800960ae20025812e8009604c200258024800960aae002583d380096007a00258235800960f620025843a80096004a003b83de800ee0f5a003b82be800ee0bbe003b834b800ee0ed2003b831d800ee09b2003b8585800ee13f6003b8161800ee0f5e003b83f3800ee08ca003b851c80312004b04ad0012c12ac004b04a90012c12bc004b06010012c160c004b07fd0012c0d2c004b03490012c28d4004b04950012c125c004b00d50012c1afc004b07890012c01e4004b0077002640076001e001d800380076095a001d818a800760956001d8185800760ce6001d80028007609aa001d83c5800760bc2001d82b0800760aba001d82ac800760ffa001d827d8007609ea001d825b800760962001d81be800760f4a001d82cc8007607d2001d8264800760aae001d82b4800760b82001d82ad80076142e001d82af800760b6e001d83b7800760afa001d8013800760076001d8012800760f3a001d800e82072007704b7001dc12c400770005001dc13540077037d001dc1324007705c1001dc011c007707a5001dc155c0077055b001dc157c007705b7001dc1dbc0077078b001dc178400770561001dc157400770559001dc16640077054f001dc1534007707fd001dc27c40077031d001dc12b4007704ab001dc12a4007704af001dc180400770083001dc01f40077003b0027c2074009f02e10027c08dc009f03dd0027c0134009f032f0027c249c009f0b430027c0f94009f03e30027c0804009f08ed055f401360d56004d835680136117e004d8183801360606004d84d2816120077007d001dc020c007704b7001dc12c400770005001dc1354007704c9001dc170400770577001dc0c2c0077031d001dc12b4007704ab001dc12a4007704af001dc18040077078b001dc0d1400770789001dc1a0c007706ab001dc1ab400770307001dc0c0c00770ae9001dc2694007702db001dc16140077002d02bd40096096e0025825880096000a0025826a80096000e002581be800960992002582e080096008e002583c5800960bc2002582b0800960aba002582ac800960b320025827d8009607d2002582b4800960f4a002582ab800960ab6002582af800960b6e002583b780096004e002582a7800960a9a002582a5800960ffa002584f880096142e002585068009606d6002580078009606160025818e80096004a003b8361800ee0d3a003b82c7800ee007e003b811b800ee0f62003b81f7800ee007a003b83c4800ee0ae2003b8527800ee007600448023c1e2c008f05e10023c1584008f055d0023c1564008f05990023c153c008f054d0023c0014008f04ad0023c12ac008f04a90023c12bc008f06010023c1ff4008f04fb0023c0124008f004b0023c010c008f05670023c0f94008f05850023c23b4008f02ef0023c17f406fd004583c5801160bc2004583fe80116141a0045850b801160ab6004582af801160a9e004582a6801160a9600458007801160d860045834e80116007e004583d880116008a004784138011e0e720047829f821b2008b000f0022c1b0c008b00050022c1354008b04b50022c12c4008b00370022c1124008b07af0022c1a64008b02110022c0bec0b8d003f8257800fe095a003f8255800fe0952003f8034800fe00d6003f82b9800fe00b60a34801ec0014007b0217047c4009e000a002780478009e012a002780458009e0f5e002782b88009e11fa07b08012c1e94004b05570012c156c004b055f0012c16dc004b076f0012c1e2c004b05e10012c1584004b055d0012c1564004b05990012c153c004b054d0012c152c004b07fd0012c285c004b0a0d0012c12dc004b04b10012c0014004b04d50012c1324004b05c10012c13ec004b03e90012c15a4004b036b0012c12b4004b03150012c12ac004b06730012c0c74004b05f70012c1a0c004b02e10012c0074004b001f0012c0c5c004b00930012c0254004b008b0012c2c54004b05710012c2b1c0f61001f82578007e095a001f82558007e0952001f83618007e0d3a001f80378007e00e2001f82b98007e00b60a34800ec0014003b02e1000ec1e2c003b05e1000ec1ff4003b07a5000ec155c003b0a17000ec13d4003b055b000ec157c003b05b7000ec15f4003b076f000ec13ec003b03e9000ec15a4003b034b000ec13e4003b04f7000ec12bc003b04a9000ec0cdc003b05bb000ec2a64003b0571000ec1594003b03e3000ec0974003b05df000ec14bc003b0697000ec18ec003b0295000ec09cc09b1) (ReplayFast.packedGroup 3 0x5b7002ec287c00bb07bd002ec001400bb04d5002ec0d2c00bb04fb002ec13d400bb04b5002ec12c400bb04af002ec12b400bb04a9002ec00f400bb086f002ec171c00bb04d9002ec175400bb09a7002ec244c00bb07df002ec1e7c00bb0303002ec031400bb09b5002ec032c1161003b8256800ee0956003b8254800ee095e003b8300800ee0a9e003b82a6800ee0b06003b82a5800ee001e003b818e800ee0f16003b82f0800ee0ffa003b840e800ee004a003b8361800ee0d3a003b801d8017610ae005d802880176141a005d850b80176007e005d83d88017600b6005d83d780176006e005d802a801760ae6005d8039828d200b70005002dc135400b707fd002dc0d2c00b70503002dc13d400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f82a68017e0a96005f80078017e063a005f85918017e09f2005f827b8017e095e005f82568017e0956005f82548017e148e005f82b28017e0f5a005f812e8017e04c2005f80248017e08ca005f802e8017e0f62005f850c8017e13c6005f822a8017e0932005f80298017e0b02005f82b98017e093e005f824e8223a00bb046b002ec1ff400bb) (ReplayFast.packedGroup 1 0x5f83b78017e0b6e005f82af8017e0ab6005f82ab8017e0ffa005f84ee8017e0ed2005f82898017e0a9e))))
def a20 : List (Nat × Nat) := [(14,0xc105f82d814609001b00bc03e011), (15,0x6af2c004b814606e03200f8076030017804801c004), (18,0x1d58e825f807f030417e0ba05c028c0de030017807c030011), (19,0x1d58e825f805180c405e011), (29,0x3ab1d04bf012e07f030417e0ba05c028c120030017807c030011), (30,0x78830415a0a3), (31,0xd5e580051819005e02d015809c024004), (34,0x1974bf012e088030414607103700f806002f010007c024011), (35,0x6a030416c0a301b008403e011), (38,0x16a0afe11e088030413205e01f00ec06002000f806002200e), (39,0x3041600ad0518264120040), (40,0x1970bf012e06082e81700a303700f806002f015809c03e012), (45,0xc105c02b41520a3), (46,0x38b1bb02000fe06a033c1820b0056828c13209002080f8076038018008003e00e), (47,0x3a017e025c0fe06a030417e0a304c824007603001780a403e011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a50012c1614004b002d0012c00a4004b07850012c00840ae5001582568005609560015825480056095e00158300800560ffa0015827d80056009200158025800560086001582b380056009e001581fb800560b0a0015812d8005611da001582fe80dfa0003031d0000c0c540003001d0000c08f4000300070000c1304000302310000c00ec000301af0000c00f40003005f0000c05e4000300ad0000c01f4000300830000c0204000304ad0000c12ac000304a90000c12bc000306010000c153c0003054d0000c160c0003000f0000c0c2c000307fd0000c018400030001000ac1104002b0443000ac00c4002b05ed000ac178c002b0025000ac0c34002b0049000ac010c002b0567000ac1594002b0585000ac0a1c002b005d000ac0be4002b00150032c1a1400cb07370032c0c0c00cb00fb03584009609f6002582b480096095a0025825580096095200258257800960c02002582c180096098200258002800960ffa002581a58009606920025825b80096096600258026800960d3e0025824580096060600258242800960e0600258111800960b3a0025819e80096143e0025823f800960906002582408009608fa00258068800960b6e00258391800960ede002582c2800960ae2002583b28009612260025828f8009609fa04148000c001c0003001d0000c13040003023d0000c08c40003003b0000c02140003007d0000c12b4000304ab0000c12a4000304af0000c18040003054f0000c1534000305830000c152c0003000f0000c0c2c000307fd0000c0d24000300250000c16dc000307690000c2774000305730000c000400cb00530032c017400cb0a830032c038c00cb05650032c21ac00cb00490032c03cc0d31005d80028017609aa005d8256801760956005d825480176095e005d8300801760d36005d835a801761422005d81868017605f6005d82c2801760b72005d844a8017609e205a08012c13ec004b031d0012c0c54004b001d0012c08f4004b00070012c1304004b02310012c00ec004b01af0012c00f4004b005f0012c15a4004b00850012c01f4004b00830012c033c004b054f0012c1534004b054b0012c003c004b07fd0012c13e4004b04af0012c12b4004b04ab0012c12a4004b076f0012c2074004b0025002ec15c400bb005d0032c062c00cb056f0032c01cc00cb00530032c01d400cb05730032c113c00cb04510032c2abc00cb06b10032c012400cb012d02b24018609f60061818e80186062a0061800e80186047a0061800380186098200618118801860076006180d780186007a0061802f801860ad2006180428018600fa0061804180186019e006182a7801860a9a006182a580186001e006183fe8018609f20061825780186095a00618255801860952006180378018600e2006182b78018600c200658032801a600ba006980c6801a6014200698034801ae00d600778039801de00a60077803a801de0ae600778227801de155e00778358801de0092007780968159200eb07fd003ac0d2400eb0445003ac2a6c00eb0055032c4014e00a6007580008196200e707fd0039c0d2400e704f70039c13d400e704930039c04ec00e7057f02be401ae0ffa006b8257801ae095a006b8255801ae0952006b82db801ae0ed2006b84ee801ae143e006b82b9801ae136e006b83dd801ae004206b08034c1ff400d304af0034c12b400d304ab0034c12a400d305710034c0dcc00d3076f0034c16dc00d309dd0034c287c00d305730034c26dc00d307bb0034c00840d610065818a801961646006580a980196004a09c68030c2c8c00c307fd0030c13e400c304f70030c12bc00c304ad0030c12ac00c304a90030c207400c303790030c10cc00c3076f0030c160400c307f90030c16dc00c3074f0030c27740ae5005d801e80176095a005d8255801760952005d8257801760c02005d82c180176000a005d826a801760ffa005d81a5801760982005d828180176047a005d818e8017600c2005d8096801760aca005d812e8017604c2005d80248017608d6005d82328017600c6005d82b8801760842005d83b7801760a26005c8031c072c0a79006182568018609560061825480186095e00618300801860b06006180028018609aa006183fe80186069600618260801860a060061827d80186096e00618259801860a3a0061802680186067a00618021801860446006182c2801860606006180f1801860d620061827080186060e0061815a8150a00bf07fd002fc123400bf04a1002fc128c00bf0437002fc10b400bf09c1002fc1b3c00bf05bd002fc04b400bf01cb02b2400ee095a003b8255800ee0952003b8257800ee0c02003b82a7800ee0a9a003b82c1800ee001e003b818a800ee063a003b827d800ee00be003b840e800ee0076006182b480186091a0061823d80186092200618247801860946006182528018607f60061854d8018614ee006182ab8018600c2006383d78018e00c60065801e80196085a006584e0801960d860065802881a7200c7054f0031c153400c7054b0031c0c5400c704af0031c12b400c704ab0031c12a400c707b10031c21d400c7046d0031c278c00c704550031c029400c700530031c02ac00c709df02b9401860922006182478018614ee006182ab801860f1a006180028018609aa006183fe8018606960061828180186062a0061818e8018609ea006182548018600b60061843a801860d3a0061819b80186164a006180a9801860aca006183d680186085a0061812e8018604c20061834b80186104604d8802fc001400bf04d5002fc1ff400bf034b002fc140c00bf000f002fc0c5400bf031d002fc2c8c00bf04f9002fc13dc00bf04f5002fc12cc00bf04b1002fc12a400bf076f002fc16dc00bf055f002fc156c00bf0557002fc1e9c00bf005f0030c1ebc00c3005b0030c1ec400c308750030c278c00c3069d0030c126400c303370030c290400c307d30030c160400c305650030c1eb400c301550030c097400c302610030c10cc00c309fb0030c1a5c09b1) (ReplayFast.packedGroup 3 0x158300800560b06001582a5800560f16001582f0800560ffa001583d3800560802001582ad80056141a001584f8800560abe001583c4800560d5a001583558005606060015818380056134a001582c280056005a00158014800560f0a00158010815ca000300070000c0074000304c10000c08f4000302310000c00ec0003007d0000c020c000304ad0000c12ac000304a90000c12bc000306010000c153c0003054d0000c160c0003054b0000c0014000304d50000c1ff40003034b0000c140c0003000f0000c0c740003078b0000c178400030001000ac1e9c002b036d000ac1004002b055b000ac2834002b09f1000ac157c002b0789000ac0054004b06ad0012c1aac004b03030012c0c1c004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1583fe8005609f60015800a80096009200258025800960086002582b38009607ee002582c28009611da00258177800960bfa037e8005c0014001704d50005c12b4001704ab0005c12a4001704af0005c1804001702fb0005c002c004b05850012c07e4004b05b90012c2254004b04f102d040056155e001582568005609560015825480056095e) (ReplayFast.packedGroup 0 0x15800280056095a0015825580056095200158257800560c02))))
def a21 : List (Nat × Nat) := [(0,0x2fc030417e0ad051824006c03001780a403e011), (5,0x5a806082e814609e04c80b402200d), (10,0x16a023c11007f03501820ba05180f807403000f806002200e), (29,0xbf012e07f030417e0ba05c028c120030017807c030011), (41,0x4a00d003001780a4022007), (46,0x2d404401820ba0518278132050018004401c008), (47,0xbf03f81e00ae05181cc07c01f), (49,0x14003f81c408203e01e00e0040011), (57,0xe586ed05181c40d2029)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x180028000609aa000183c5800060bc2000182b0800060aba000182ac800060aaa000182a8800060ffa0001827d8000609ea0001825b8000609620001825780006095a0001825580006095200018003800060002000f84858003e06c2000f81a68003e1042000f83c98003e0bfe000f82648003e0b82000f82b48003e0a96000f811e8003e0462000f82a68003e06ce000f81ac8003e0a9e000f82a98003e0aae000f82ad8003e141a000f84f88003e0abe000f82db8003e0f12000f82be8003e0f3a000f8007800460056001180108004600620011800980046002207a08018c153c006305530018c155c006304b70018c12cc0063003b0018c020c006301af0018c1aac006306b10018c030c006303030018c1acc0063033d0111400860056002181b380086001e0021827d8008606c2002182b48008610420021827a800860f26002182a5800860a9a002182a7800860aa6002182ab800860ab6002182af800860b6e002182be800860f3a0021826480086062a002183fe800860aca002185718008600760021804180086035e00208015c1e4c0057054b0015c15340057054f0015c154c005705570015c156c0057055f0015c12dc005704b10015c0014005704d50015c1324005705c10015c1e2c005705e10015c1ff4005709f10015c15dc005703070015c00ac006300350018c0d3c0063057b0018c0ad40a85002183fe800860aca002181b3800860f16002182f0800860f26002182a5800860a9a002182a7800860aa6002182ab8008613e20021825b800860962002180028008609aa00218264800860b82002182ad800860abe002183c4800860bfe002181858008609ee00218259800860d560021835880086061a002181818008604460021819e800860dc2002183bf800860b3e0021827e80086043a002183b2800860ed6034e8007c1324001f03150007c0014001f03170007c0074001f004f0007c0d54001f008d0007c0d7c001f02ed0007c2c54001f034f0007c00ac001d001d83f98007600b607788007c0c5c001f078b0007c1784001f07fd0007c1e4c001f054b0007c1534001f054f0007c154c001f05570007c27c4001f04b70007c12c4001f00050007c1354001f04c90007c1704001f055b0007c157c001f07890007c0c54001f05610007c0d2c001f04b30007c1594001f004f0007c2b8c001f03550007c1f14001f008d0007c0d4c001f035f0007c27ec001f02ed0007c2124001f056d0007c2cf4001f09ef0007c0d8c001f035d0007c1fac001f09f50007c043c0a610001800380006062a0001818e80006000a0001826a800060f16000182f0800060ac2000182ae800060ab2000182aa800060ffa000181a580006095a0001825580006095200018257800060c02000182598000609620001800780006003a0001826080006047a000181188000600020021818b8008601260021804780086012a00218045800860aca00218010800c6009e003183d8800c6161a003181df800c6078e003182ca800c605da003182a9800c613f600318424800c60a9a0031858a800c604d2003182ab800c60ada0031859e800c60792003182c2800c6061a00318509800c6078a00318015800c6079a003183f4800c614a600318087814c20043004101bd40006000a0001826a800060ffa000181a580006003a00018260800060a060001811880006047a0001800780006000e0001818e800060f16000182f0800060ac2000182ae8000609f60001827a80006095e0001825680006095600018254800060002002182a9800860aae002182c7800860ab60021850680086142e002184f8800860abe002182db8008610aa0021842b800860ede002182be800860ad20021840e800860f3a002183c480086002a002182a6800860076002180418008600fa00218024800860f6a0021802580086005200218356800860d560021801880086006a002182b980086004207848025c0c2c0097078b0025c1784009705610025c1574009705590025c1554009705510025c28a400a9004982db80126000a004983fe801260f160049827d80126095e004980218012600aa00498186801260092004b8025801860ace006182c58018611da00618177801860bfa0abe802ac1e2c00ab0857002ac12bc00ab04ad002ac12ac00ab04a9002ac22fc00ab06ad002ac1aac00ab07b7002ac00c400ab0035002ac15cc00ab002103c24010e0052002c801dc1e2c007705e1001dc15840077055d001dc156400770555001dc1b0c0077069d001dc019c00770071001dc165400770a77001dc016c0077005502c9400b60d5a002d8355800b60606002d818382692005300050014c1ff40053078b0014c13ec005304af0014c01240053004b0014c159c0053058b0014c23b4005302ef0014c17f406fd001583c58005610ae001582db80056001e0015800280056095a0015825580056095200158257800560c02001583fe8005609f6001582a5800560b060015800f8005601060015803e80056009a0015802480056009600158021800560ace001582c5800560b0a001584768005605de001582fe80dfa000300050000c1354000307fd0000c0d2c0003001d0000c1304000305030000c08c40003023d0000c003c000300070000c0c2c0003031d0000c12b4000304ab0000c12a4000304af0000c18040003054f0000c1534000305830000c00ec000300830000c01f4000300870000c02b4000300150000c0004005307af0014c016c005307b10014c002c005300670014c11b4005306bd0014c1164005300a70014c0c1c005300250014c00ac0b09002583fe80096069600258256800960952002582dc80096162206148000c0c74000300070000c003c0003001d0000c08f4000302310000c0014000304d50000c1ff40003034b0000c1304000305030000c153c0003054d0000c00ec000300830000c01f4000300150000c021c000304ad0000c12ac000304a90000c12bc000306010000c160c0003030b0000c0004004b07b10012c002c0e09
def a22 : List (Nat × Nat) := [(0,0x6082fc14609001f00d805e01f), (10,0x35796a01a80c105181b80c805e01f00ec06002f00f8060022004), (14,0x3041700ae0518240082031), (18,0x3041580a304e8268132090), (20,0x37683501820a304e808403e011), (21,0x60828c13209001d807c036010), (22,0x11e088030413a09902f00f806002000f806002200e), (29,0x32e974425c0c105c028c0dc03e01d80c005e00e), (33,0x1bb423c11006a030414609d04c817807c03000f806002200e), (36,0x6af08f04401a80c105182640bc05401f00ec06001f00c004401c004), (42,0x357847814609c02f015007c03b010007c01c004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1477 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1477 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1477 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1477 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1477 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1477 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1477 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1477 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1477 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1477 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1477 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1477 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1477 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1477 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1477 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1477 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1477 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1477 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1477 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1477 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1477 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1477 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1477 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1477 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1477 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1477 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1477 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1477 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1477 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1477 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1477 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1477 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1477 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1477 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1477 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1477 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1477 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1477 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1477 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1477 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1477 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1477 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1477 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1477 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1477 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1477 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1477 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1477 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1477 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1477 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1477 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1477 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1477 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1477 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1477 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1477 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1477 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1477 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1477 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1477 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1477 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1477 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1477 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1477 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1477 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1477 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1477 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1477 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1477 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1477 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1477 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1477 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1477 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1477 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1477 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1477 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1477 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1477 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1477 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1477 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1477 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1477 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1477 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1477 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1477 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1477 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1477 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1477 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1477 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1477 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1477 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1477 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1477 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1477 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1477 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1477 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1477 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1477 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1477 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1477 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1477 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1477 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1477 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1477 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1477 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1477 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1477 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1477 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1477 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1477 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1477 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1477 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1477 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1477 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1477 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1477 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1477 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1477 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1477 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1477 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1477 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1477 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1477 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1477 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1477 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1477 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1477 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1477 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1477 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1477 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1477 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1477 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1477 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1477 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1477 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1477 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1477 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1477 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1477 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1477 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1477 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1477 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1477 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1477 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1477 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1477 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 56, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1477 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9400) : outRef i%2≠0 → outRef i/2<1477 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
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
        · by_cases he63_68 : i<4352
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
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
  · by_cases he73_110 : i<7040
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
        · by_cases he73_77 : i<4928
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
          · by_cases he77_79 : i<5056
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
            · by_cases he79_80 : i<5120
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
        · by_cases he82_86 : i<5504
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
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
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
      · by_cases he91_100 : i<6400
        · by_cases he91_95 : i<6080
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
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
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
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
        · by_cases he100_105 : i<6720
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
              · by_cases he108_109 : i<6976
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
    · by_cases he110_128 : i<8192
      · by_cases he110_119 : i<7616
        · by_cases he110_114 : i<7296
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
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
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
        · by_cases he119_123 : i<7872
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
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
      · by_cases he128_137 : i<8768
        · by_cases he128_132 : i<8448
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
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
        · by_cases he137_142 : i<9088
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9400 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9400 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9400 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9400 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9400 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9400 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9400 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9400 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9400 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9400 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9400 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9400 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9400 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9400 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9400 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9400 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9400 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9400 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9400 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9400 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9400 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9400 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9400 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 5, newAt (1472+i.val)<9400 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1477) : newAt i<9400 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
