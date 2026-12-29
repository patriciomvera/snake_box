import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x91024253bcc1913bb018f3ba818e3ba462c270c5dd1770b6a18005ff25dcc7c183860d263c98e1714b422d045f3915243f909082e90fa42328fc2c428e4a380b0642220d8185061082720981810d7823711541650a882a10dcc3660d843600a642980a50292096024a0910243036c158 else 0x52bcd95365cc914690c8c324d1a732591ac4caa4a592064442851012287ca15292d03a2914a4840de49a923e4809196458910e4281fd4ece20348433be883b2100ef719d86513f74650439c6601904fb7199d1981998fc51920fc4432648e9192442909e47e915a42640c82d440a6455) else (if page < 3 then 0x92ee4b192a649f925648591ae45d912242e32cccc732c975f330cb902e156f22e217d62e398155bb49eb27dc9ea5a289f15f4d68627cd7ec5a206991a3c68e5a106921a456e95d1037f583960d913960391d96100459608581a4ae929a49c9246482919e45a911642a33b4da74940d92 else 0x6c89b21682da076a01a7f56995a756bd5a856c187e56a646f942e50993fe4be92b2498922246e918244b90c582b518946d94224fe92f6497921e46d912980763293524d5135c4d4d35b93f64bc92ca4aa9282496921a46c912577743ed10844018a544198d33fe10005a518a23ff98bb)) else (if page < 6 then (if page < 5 then 0x84621176ce20778275ab8829dab7827dab58269d5d7d2dd2b7ee5d3d7cbdff4752dd4a7d11d267eb5ff57be1f8b7b2dc137b29b967e35b937e21b907e19f856e3db326cb1ec76cc1ef17b11efa6a8daa07bb9a9f702db19720da8b7071c1a685dc0e7025c076dcdb726dbdb6e6ccdb27 else 0x8ae22b78b5161d58716265891622808957e56455e157715dd57795e8577d5e957b6174803a17c877222d8765f7c5069428508141c51ed47e7b8d3014c493084da936476660f175cdd858515d8475b60d785c5d8d75c20e184ee0cf7249c9b8295c93847a0a1707dc216e8dba1846dba0) else (if page < 7 then 0x842a3058c123c4813a352814e01b8d0dfd28ca9fd07f5df6c7dd22fe7dce2fc8dcddac7699da58bddda976a232476addaa8bd1da78c7a31d8bc17375c997275cb572a5ca22d9728a2db8c3632570a5c288b1dc278b162c4709a2c28b063086eae30f6ea23096d09b418b01b408afa2bd else 0x5bf551153012974a051e9442d0424004f023ad0dc33324b9229408491f5c6a112303850b8426c047a2a78aae2ad8aba27d8a023a489fa2838ea23a78f7624089323938e563d98e163868e223d087ae37987be37c8f2a1b88d6218c8d3e157855a160857e15e8cd23d48412103842e306))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1660595162c57f160457515d057715c457015bc567157c53e14b052a1484524147851c145c512145050d14084fb13944e413644d0133c4ca13244be12e44b112c04a6127c49912462b457e998465d996f657193e64e592d64798f463918d963318ad620984160b181e60357f75f7d7ad else 0x3108c3730a4c283090c193044c102ff8bfd2fc4be32f50bcb2f08bb82ebcba52e84b1d2c64b052be8af92becaf52b98ade2ad4aa42a50a8429a4a5f297894724c892524909262484920245890e24288ed237c8cb22f08a9220c8821d887601d707575c6074a1cc06ff1be46ec1b70596) else (if page < 11 then 0x59656585955654590d52a54953d24f413cf4f393c74f052c64b152c14ae12b04a6d18145a915a4565156454914744fd12444550b942d90a742690994259095424508a421d08241ad05f413904c3e34f7f3dd0f733dc0f6f3d98f5c3d68f473ce8f2a3ca0f0f3974e583924e26313cc4b else 0x43bd4382ded4363fa939d278cfe94ca4fe64c9c7d63acc7cd3ab93ab3ab1291042cea337e8dec37ac7cb03f00fb1f0c29105c016704340eb036816003840c9954654f651d904640986561798565c557135c697115c597145c3570e5c157045c197025c056dc5b656d05add6b65acd6b2)) else (if page < 14 then (if page < 13 then 0x7ae5ed78211ecd899ded1820207f8719ecf81fa1bf81f5a3f81e20766899a257b19e1f6e51b806df5b766dd1b716db1aa66a91a946a3da876a15a8269f5a40689da1b6865a16683da0d6819a886841a0362a5936649192341018d23bf98ba3abd819605d81421197ed1f517d252b8b7d else 0x84b231684ae3158f5e12a8c523d58f4e0b08b8e0af8f0e0818b3e0828b3a3b78f623c98f1a3bd8eea3b67e7a3137e763918c49f9c8c4638d7c21f078b7e3727b522cd8b31ed58b2e36377e5e9c8e51e9b8dee3758daa3668d899fb57de2627f2a14c88aa14988a62168759f5b83ce1d5) else (if page < 15 then 0x653d920647d92154b1736889d430874d31e65d196c9522541950253f94f653c94ee53a94e653894de53594d196100d9f1e848900b7c5ccd871a5a7789de1f387d44d277fddd277e1f572861c6a8ce63338c0da5b1fb62f37ae87e535acec735992227b7959059f636b8efa3ee8fa23e7 else 0x7e8628e0c5dbe466a19a66884c5d3520d328fa90f189e917d5c01f4e61151d65258e1752750cd950e1a96a4dfe86d6e2d18e947a91e894a64a212333b9d31946190c23e50a0d360d42d1db876d06a98755edd73d2ca494f073445362e589d60497ce12386d363458d0014412f59d994b)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x1c8b042a2c96b4d68e8c4d5817481a936f6a41ea414d9f3643c9dfb01ee2525cd21c75205be166214a94f78a683cc84275bdd505623e5457b4d6276804f9d77a1b2669ae0905cd5c7089c1c68667dd3165ad7ae058c03216999947cc594e8cde3eb6f65729490d57904b8f1a8c65d9f else 0x89e225f7c55adc09f02155fea3187e95ac3719a08c86b63518109ade6b9dacd6ecdac16b1e03d869a1aa86a22086619ae172ea27289ce2757159c4f717999b69e5af183160bf8301cce8b95cca73321336fb1be86f9e065668599e668213984d213289ba1298a89beb87c5a508814533) else (if page < 19 then 0xd0d39206a54d80f783f55e5d22448943d6107443107141a60bac1de1db01db0c1c1af70fda3768d5ad36871c714929a476fb9b0487fe1526b8dae47abdbcc697216480fdccd6f41bca896da5d6d3da5a7315aff6bedbf56fddb69844db086c241446fd9bfb884a20b881e2097dfe39f else 0x7ef5c6d6abc1e888ca256716957309d01404e9cabc87b48e68a7223c8a75b5869a9a71825da7269cdb5d6d79b6369d19f36d69b568e2db578885a6e7bb1a6c67b5c8534c495717bcd3c04adaa94e3dd907dd8d650b402b880c83124e354981094d6935c4d670834e6c3a1433b083c20c)) else (if page < 22 then (if page < 21 then 0x3e5973f61d1813565542f4c6d18859e17b83c756b95ae82db281c9895ece070749115c6d7da538455a2957c0e7b853811052410d13aec3190c2421251b1b5503e0e6903c82e9408481e20708121e390f653361df84022c983ee159851dd776accf407de1a236e1db856b55f3368b1afa else 0x7cc9058730587308d0609818e0ba671dc633c1c2336f45f4d0e7063704d008895286170c3188d5c2076a16900735ebddc86da80ee953572018e464762157b218997b487e02ea867d7fe101833751947ec1fb89f534bc1a15ef635f447cb2a25410c33e5531a461d42e59dd73e5b8d0c4) else (if page < 23 then 0x1a142e42d9c3fc0d44c8910fc12716acd3b0f7021080c4fc903d82b53a2c9e17ca4549670dd866f5dd437f0d0717e415f1624a2007fe80f076b5f11644c4bf617d24c013896f2e4d88e3a0a09878082369518e661d9de0435e949106d01d4737dcdd77354586efcf9e3bf0efb40ec59f else 0x1dd534f517d4604d443ee2cdc69c6bf04ee738c69d5eee1e08680cbc6848ec11f6cfa98d189697b642186bd5bf075ae0f6753990874b84d475184ec12e888d29ac8727b71d444b412d386fa19939a136b76bd1ef0c743f229199af1fc83e806881ed34c0fcd0130345336dea639f0679))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xbbc3940bec3aa10a03ca06ecebd0b989b10738fba0a78347024cd3709c01a47105df439bd3f717d039e2580fed34881ca0ce865e16ec8be40315e061c863c71755b82d7431381691fb077ca010ab46338004bb71fe8fcb18086440ad064b5c5ce7639d42ae0abc80e470937f25a85b1 else 0x87dc5bd75860bb3450d1202b9d4d83360c75ce434a70f834b83b420971b9a1d2d80d455e920d33528fda5410f043e71c5f31cdd420235c6175515e30cacd13816d3a5691039b808407a52b5dcc774d4ac766d5d987ee0b91f749a967d55ce1171dd583715c86231893337461919089bd) else (if page < 27 then 0x80bc9a025c22e636859c68674ecf31fc992576a0301fec77c69563c153f941d8db94ff354111c6950c5853ea0124e2a06c81ae06149c9e3f69903292d119fa7391df52de58af06000ac7379bc026281cc5666023410e21d7a9dd556d15b461064420687da0501406a28db590c49103d4 else 0x7214b83b3206e8051d147fc119b5c64bf9755a027677c6321e0d22047d5ebd671220c6f801e23e94fd90f4d26d33483bc0ac03f80eb446c80cdfc90e987890e2017a1dd85a56b15f1010e5d9d7c761977aad26f74a1b5c6b45aed7dde19a522e196508ce773ed09d58dbc5e133ad32e)) else (if page < 30 then (if page < 29 then 0x66959e967a1de9588161f342a15d7789d8c70bdd8b1681d6e21ac852299488930e095276c8c5f2cb19c066d23cb1aa99f967861a283bddc342f9a61863e18e6c419bc697d9b167759c17791c2e77b5dee6c4e1548d25a6266f8de937a8b972e5a3b48d2a18867099bd8655991662a3b3 else 0x8f000f10be1ee676d9db97151a006d2867c49c195d31c0c2a51783106f0997283f8e7f02b460a1aa4ccb359005980406158b9cda47f6a00c77cc38f7549cd587c8cfd43de1de6cb4cfc87a01ab77ae20e8a7ddf2013d1f7135c86a5c899ae66dd9b566cd9e64bbd71d53dddef53d8d11) else (if page < 31 then 0x73641378aa1433579925133fd91477697ba825811d776ddde77b1dbf3adcfce621a25720bcab00eee07433e61730c820f7691571b77e9b6276c19f25934a225ccc97389603b08a41e8978f9fbc0fa958e6c0d6f06c145b525949940e805b3171c1e50eb060306ca1818a6972331f8057 else 0x954855814d55a24cb1f7e7ae19d769a1f437b6c1c31a69db12e05a9d07646287c84dc2366e0478505eb077f4ff34dc210d7fbc65d1a1d493188cd7805d5dc01a2832f068e02502247ea)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x97189a4971a5c634edd847919e5a5828d0934865c688457339719e3437317572d5175c18ce1593f6e5c649c4de6805058497185b179021b8971a5c646f65c603151bf1884eb56908dd84e315e15cf4db846000001a2461e5dd4db711157766bf1af6025977474852725ddc2540415750 else 0x71125c678f25c6971a5c697191ee9719e4e4de5c3b971a5c679365c619165c6971a5c6971a5c6971a11f7c3a5c686c8db611be5c6971a5c67f8e5c6971a5c6971a5c69718088791cd5b971a5c605a65c6971a5c61900eb8048c6944a2a2ff971a5c697192884a856be971a5c661065c6) else (if page < 3 then 0x971a5c6971a5c6971a5c6971a5c6678a5c6651d5623371561971a5c658025c6971a5c6971a5c69718054971a5c6971a5c6971a5c6971a5c6971a5c647925c6971a5c697190e40d60d160f10eb4971a207971a5c6971a5c6971a5c6971a5c6971a5c697194e8022e5c6971a5c6971a11a else 0x8c48dca363160675ed75d9719e2c10965c60aee5c6180c629971a5c6971a5c6971a5c6971a5c6971a5c6578a5c6971a5c6971a5c65d665c6971a5c697199a2650a5c67d05e11971a5c6971946b971a5c6971a5c6971a5c697194f569ca5c644a65c6971a5c66ca25c6971a5c6049a5c6)) else (if page < 6 then (if page < 5 then 0x9718db4971a5c6971a5c669be5c697181259718d2a36e8d00720cd11971a25f687e5c69719b1c971a5c6971a5c6971a5c69719e51182493c8b2922e971a5c6675122f4a765c6375a5c67df25c66885a1b9719dfc5019db92c3db20971a5c674b227280a9d75971a5c6778e5c69719d35 else 0x971a5c69718d29971a5c6971a5c6971a5c65df1abd9719d38971a5c6971a5c69719c14971a5c6971a5c676c65c68c4e5c6971a5c6971a5c697188a5971a5c65d150c0971a5c618565c69718dbd37125c69718c6c783a5c69719274971a5c69719df7971a5c6971a5c6971a5c6971a5c6) else (if page < 7 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6688a5c65d5a5c6971a5c69718db9971a5c6971a5c697199d9971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6708a5c6971a5c60ce25c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c69719c9a971a5c6971a5c6971a5c69719cc3971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6) else (if page < 11 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6)) else (if page < 14 then (if page < 13 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6) else (if page < 15 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6) else (if page < 19 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6)) else (if page < 22 then (if page < 21 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6) else (if page < 23 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6) else (if page < 27 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6)) else (if page < 30 then (if page < 29 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6) else (if page < 31 then 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6 else 0x971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6971a5c6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x94846652111ce037017809f7017809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809f08104042011c20410108067080840320118202100c80470810404201dc202100e80460808403a0118202100e80670810404201fc202100f80460808403e011c202100f80660808403e0198403e019008e1010807c03b0404201f00ec201f00e80463e11d8f84663e111be01f00d805e3a1198e8446d80ec03e01bec03e01b005db00f8074037d807c03a01bf807403600b8c8446b80dc03e017ae01f00b801f700f805c00f5c03e01900bee01f00c805fe01900b801e8804401e00d8803c01a009bc03e011007de011007801ef008803c017f008803c0173405a01d006cd016804401b3403a011006da01d00880366807401a00bb403a00d005cd0088034017d008803401724052019004c9014804401324032011004d20190088026900c802400b48044012007,0xaa40a8e0a780a4a0a1d09ef09c209940967093a090c08de08b008820854082607f807ca079c076e0740071206e406b70689065b062e0618060205ec05be05a8059205640537050904dc04b0049a046c043e041103e303b6038a035c0330030302d602a9027d024f022101f301c60198016b013d011100e300b50087005a002d0000) else (0x18208102080f70408203d010e0810407e021fc07603700ffe03b01b80be080fc05e01f8203f01b807e080fc06e02f8203f01d807e080fc07602f8203f01d80de761379d84a6761199d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403c01d80c805401abb03d80ec0377607b01d80aeec07602b00ddd80f407601bbb01e80ec05737097cdc25b37094cdc23f3708ecdc23337088cd80ec03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b5b81dc06e017b703b80dc04f6e037013805edc07203700bdb80e406e027e20410188047880c4052011e204101880a6080c4052011e204101880b6080c405a011c405a029008c101880b4053c406202f008f102080c405f0406202f008f101880bc053880bc0520118203101780a6080c405e02d9784b65e11f9784665e1119684a65a11d968447580ec05e02bec05e02b005f602f01680ae5211d,0xb510b220af30ac40a970a6a0a3c0a0e09e009b2098409560940092a091408b0084c07e807840755072606f706c806990683066d06570641062b061505ff059b053704d304a404750446041703e803ba038c035e0330030202d402a70279024b021d01ef01c10194016601380122010c00f600e000ca00b4009e0070004300160000)) else (if page < 3 then (0x1610a0d842776109bd8425f61096d842536108fd8423b6108cd84223fc0be04f00fff030817c03f840be04f00fff030817c09f840be05700ffd030817403b840ba04d00efd030817409b840ba05500efd03081740ab840ba05b00efd03081740b7840ba05b026f902c8124033e40c205900ce102c8124033e40c2059024e102c8154033e40c205902ae102c8154093840b205700cf903081640af840b2057024f10308144023c40a2049008e10288124023c40c2051024f10288134023840a204d008f1030814409bc40c2051027d1026811401bb40a204d022dd028813408b4b08dd9028812408b47093e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c004182081020808704102041018e08104072021,0x9c509af09990983096d09570941092b091508ff08e908bb088d085f0831080307d507a70779074b071d06ef06c1069306650637060905db05ad057f0551052304f504c70499046b043d040f03e103b303850357032902fb02cd02b7028902730244021501e601b701a1018b0175015f01490133011d010700f1008d005e002f0000) else (0x648264122089a904c824411352099044821664122089042d4824411208799048822410f020710308106040f2061020c081e40e20418103e81840830207d0388106040fa079030c081fc0c2041bf847efa179be85c6fa161be8506fa137be84b6fa129be847efa11dbe8466fa1118103e81ec0bbf40f605b01dfd03d81ac077790b8de42c3790a0de425b79094de423f7908cf903a81a40b30207903a81a7b819c0ae037fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037b88586e2141b884eee2137b884bee212db884a6e211fb88467f81c40de04ffa06d02680b7e81c40da02de206d03280b7e81c40da065e206d03580b7e81c40da06bf206902480a7c81c40d2029f20710348127c81c40d2065f206903380a7c81c40d2067,0x8ef08c0089108620833080407d507a607770748071906ea06bb068c06760660064a0634061e060805f205dc05c605b0059a05840555052704f904e304cd04b704a1048b0475045f0431040203d403a60378034a031c030602f002da02c402ae02980282026c0256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xeb05782b4157760af05682afa41520a5044f482c41520a5e905882a414fce0af053821f9c16e0af053db82bc14e087e705b82a414f6e0a9053821edc15e0a9053f08304142091e10608284133820a104c8247841820a104ee0828413a091c10508274133c20c1050827f8414209f048e0828413e091c1050827c1334209f04c82470414209f04ef0837c14209fdf050827c12fbe0a104f826f7414209d04ad0827412a08ddd04e826c12bb60bb04d822f6c17609f04ded827c13608bdb05d82741377609d04d822f6c13e09d04ddd827c13a09b9f04e826c117b20a104c822764132095044ec8284132095d904c825c113b20a104c825f6413209704aeb82dc13e097d704f825c10f6e09904b821edc13e09904bcf826412e087d1050824411ba209104682274419e091047cf824411e087dd066827411b9a0ad04e8236b413a08d042e682b412208dcd04e824411b5a09d04882373413a08d045d6827411a08bad04882341173a091046822f24152099044e482a4122089,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x74832418e0c5d9064831c18bce0cf064831f9418a085022ea831410a045e506a831408baa0cd0628117541920c5022c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204041820a1020e082c4142041c105c8284083820bd05081070417a0b1020e082fc142041c105f82c4083820bf05e8106fc1760b7057ff830417e09fff06082fc15ffe0c105f82dffc1820bf05de082fc1760b7fa05f02f01760b2055026af81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05f02f01760aa04d00ebec17609b01dfd82ec15603bf605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b205300dbd817c0b805b82c812c036f705b829c06f6e0a704b80dfc41820b1048f883041620a9c105882a4123e20b10568247c41820b1056e082c415a091b105682a4123820b105682a7c41820b1057e082c415e091b105782a4123820b105782a7041620af056d882bc15a0a9af055829c11fde0b1057823fbc1620af053d882bc14e08fef05882bc157620af055829ec415a0a5046d882b415608deb05782ac117d60ad055822fac1760ad055dd82b415608b,0xd970d680d390d0a0cdb0cac0c7d0c4e0c1f0bc80b720b1b0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508e608b70888083207dc0786073006da06ab067c062605d0057a052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x3e41d20e7054fc83a41ce0c9f1074839c193f20f1074839f841b20d1050f083741b20d1e106f8364143fe0df067827ffc1c20df067fe837419a09dfd070837419bba0db0668277841ba0db04efc8364192099f90708364133f20e106c8327e41b20d704cfc83641ae0c9f907083641afe20e10688247c41a20c9048f08344192091f10708344193e20d10668247841a20cd048f883841a20cdf1068833c123c20d10678247841a20cf064e8833c19a091f1068833c19bc20d106783374419e0cd064f703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e0276f833c1960c7df068833c11fbe0d1067831f7c1a20cf065f883b41a20cded066831411bba0cd0628237b41ba0cd062e8833418a08ded068833418bba0d10668317341960c5046ee83341960c5d1066832c18ba20cf066832f6c19e0cb045f5836c19e0cbcf066832c117b60cf066832fa41920c5044ec832418a089e906c832418ba20c90628227a41a20c9062ec83441920c5,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b064505ef0599054304ed049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xcd026df80fef407b66033b1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c0372e0179500ac880463c01f1a00d8b005c480261400b0107f83841830107f83c41830107f83e41830107f83f4183fe0f706f82fffc1ee0ef05fff83dc1de0dfff07d837c17ffe0fb07b82fffc1f60f706fc041fe0ef06fc041fa0f5076ff83ec1b60bbff07d83ac177fe0fb075836ffc1fa0fb06dff83f41f60ebf907a83a41b3f20f70748367e41ee0f506cfc83dc1ea0e9f907b839c16ff20f7073835ffc1f20f705bff83e41ee0d7ff07c83dc1cfe20ed07482c7c41da0e9068ff83bc19e0afff07883bc19ffa0ed06682b7c41da0cd056fe83c41da0adfd07683ac15be20ed07582b7c41da0eb066fe83c41da0ebf90748324153e20e906482a7e41e20e9054fc83c41d20c9,0x970095b09460931091c090708f208dd08c808b3089e08890874085f084a08350820080b07f607e107cc07b707a2078d075d072d06fd06cd069e066f0640061105e205b305830553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3f01e609003e0043e01e609003c0043cc1e00900380043f81c009003f0180021e60e00480180021fc0ce04801f809c010fc06702400f804e00879833812004e00878033812007002700438019c0900300138021e60cc04801300219c0cc0480138098010ce064024009c0480086702e812004e01d0043c015c09003800b80219c0ae048013805c010fc05602400f802c0087982b012002c0087802b012007001600433815809002700b00215c0ac04800b8058010fc05402400f80280087982a01200280086702a012004e0140043cc12002300867024009c02300870027812006000f00433813c09002700780213c0900118078021fc09c04801f8038010fc04e02400f801c00870027012006000e00433813809002700700213c09c0480078038010f304c0240030010e004c02400c001800867026012004e00c00427813009000f0060021e609000980433812004e00980427812001e00980438a0c4e2811202081ff03ffe81f7ec0f7ee077f503af981cfc40e3de06fed036f581afa40d3ca065e1030ef817f740bbb605bd902ceb815f540aba2051,0xcba0c7e0c420c060bbd0b810b380aef0ab30a6a0a2109e5099c0953090a08c10878082f07f307aa0761071806cf0693064a061b05df0596054d051104c8047f043603ed03a40368031f02d6028d025e022201e601d001ba01a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1e60f004f01c003de60e004f018003dfc0ce04f01f809c01efc06702780f804e00f70033813c060027007b3819809e027013003dc00c804f018009001ece064027809c04800f70030013c060020007b3818009e027010003d9c0ba04f013807401ece05b027809c03600f6702b813c04e017007bcc15809e016007b3815809e02700b003de60a804f00a003d9c0a804f013805001ef304f008c03d9c09e027008c03df80f304e01f0039f00f304e01e0039e60e004e0180039fc0ce04e01f809c01cfc06702700f804e00e79833813804e00e70033813806002700733819809c02701300399c0c804e013809001cce05b027009c03600e6702b813804e01700733815809c02700b00399c0a804e013805001cf304f027003c01ce004f02700c001e00e67027813804e00f0073f01e609803e0063cc1c00980300063f819c09803f0138031f80ce04c01f009c018f3067026009c018f006702600e004e00c7003381300600270063381980980270130031c00c804c0180090018ce064026009c04800c6702e813004e01d00633816c09802700d80319c0ae04c013805c018ce056026009c02c00c6702a013004e01400638013c09803000780319c09e04c013803c018fc07981f0027f00f303c004fcc1e0070009f983800c0013fe067024c0fc04ee0067018009c013ce05d0138074013f304f00780279c09e02700780279c09c02700700279c0980270060027fc0fc04801f80f8010,0x10ad107110350fec0fa30f5a0f110ec80e7f0e360ded0da40d5b0d120cd60c8d0c510c080bd90b9d0b610b250ae90aa00a570a1b09d20989094008f708ae0865081c07e00797074e071206d6068d0644060805bf0576052d04e4049b0452040903c00377032e02e5029c026d023e020f01e001a40168012c00fd00c1008500490000)) else (if page < 11 then (0xfe06703200fc04e0247e033819007c0270123c019c0c80380138091c00ce064018009c048ce066032009c04c0247f033818007e02701038019c0c00300138081f80ce05d01f009c03ace05d01cc09c03af006702e80e004e01d70033817406002700eb381980ba02701300759c0c805d013809003afe06702d80fc04e01b7e033816c07c02700db8019c0b6030013806d9c0cc05b0138098036ce06402d809c04801b6702e816c04e01d00dbf01e60ae03e00bbcc1c00ae03000bbf819c0ae03f013805df80ce05701f009c02ef006702b80e004e01770033815c06002700bb381980ae027013005d9c0c8057013809002ece05d02b809c03a0176702d815c04e01b00bbf01e60ac03e00b3e01e60ac03c00b3cc1c00ac03000b3f819c0ac03f0138059f80ce05601f009c02cf006702b00e004e01670033815806002700b3f01980ac03e01300599c0cc056013809802cfc06402b00f804801667032015804e02400b3381740ac02700e80599c0b6056013806c02cf005702b00e002e0166702b815804e01700b3e01e60a803c00a3cc1c00a803000a3f819c0a803f0138051f80ce05401f009c028f006702a00e004e01470033815006002700a3381980a802701300519c0c80540138090028cc06402a00980480146702e815004e01d00a33816c0a802700d8051e00ae05401c005c028ce05702a009c02e0146702b015004e01600a3e01e6078011f983c00e0023fe06701f809c023ce05d0138074023fc07982780f801ef807982780f001e,0x1170112710de1095104c10030fba0f710f280eec0ea30e5a0e110dc80d7f0d360ced0ca40c5b0c120bd60b9a0b510b080abf0a760a2d09e4099b0952091608da089e0855080c07c3077a073106e8069f0656060d05c4057b053204f604ba0471042803df0396034d030402bb0272022901e00197014e011f00f000b40078003c0000) else (0x8203d016fd01e80efd01d8076080f4077e4072029f204101cc101c8066080e4053e4072037e406e0298203901bf500af5012ca015f404bd407398097b01b80ce90128016d0148096b011ce023940475403a015e805400b900a8017a01900af80340171c01e007b803c00f1404a0058a00d002d4012005b003d80178017b51d5fa01cb7f01f00f303e01e3f01e60f003e01c3e01e60f003c01c3f01e60e003e0183e01e60e003c0183cc1e00e00380183f81f80ce03f01f009dfc0f806701f80f004efe07983380fc04efe06701f80e604efc07983380f804ef807983380f004efe07803380fc0700277983c019c0700277f038019c07e030013bf01c00ce03e018009de60e0067018009dc00ce039818009de00e006701c00c004efc07983300f804cf807983300f004cf307803300e004cfe06703300fc04e0267e033819807c0270133c019c0cc0380138099c00ce066018009c04c,0xab00a8f0a6e0a4e0a2d0a0c09eb09ca09a90988096809470933091f090c08f908e508d208b208920872085f084c0839081807f907da07bb079d077c075d073c071b06fc06eb06da06ca06b2069a065e062205e605aa056e053204e904a00464042803ec03b00367032b02e20299025d022101d8019c0160012400db009200490000))) else (if page < 14 then (if page < 13 then (0x1e80bc05c02c8148094f504afa82969412bea0bdbd04ade8296e414bea0b3b304ad98296ec16e0b3e50568296b414a085e50548296b41520a59d04a82166412a0859d04c82566c1275609b045d5823c1173608f045e582341175608d045cd82341171e08d045e3825c10f4e097043d3823c10f2e08f043e3822410f4e089043cb822410f1e089043e2829410b8a095042e2823410b4a08d042ca823410b8a089042d2822410b1a089042c5821e2c10b0e085fa075032fd03c81d7b81cfa81cfd81ac057bc0da06bce047013ef034819f2811404bec0be05bf605d02ddf02e816ec815c02fdc0b2057b205500add02c8157e810407b0407a01d,0x7c5077c07670752073d0728071306fe06e906d406bf06aa0688066606440622060005de05bc059a058505630541051f04fd04db04b90497047504530431040f03ed03cb03a9038703650343032102ff02dd02bb029902770262024d0238021701f601e201ce01ad018c016b014a0129010800e700c600a500840063004200210000) else (0x3ec1d60abfb075832fbc1d60abef075832fec1de0ebed07582afb41d60cbfb07683afbc1da0ebef073829fbc1ce0c7e9073829fbc1d20e7e50628297b41ca0c5e90728297a41ca0c5ed0748397cc1d7e60e7eb073f98397ac1cbce0e5fb06d826fec1b60cbdf06d826fec1be0dbdf06d832f741b609bdd06d832f7c1ba0dbdf06b825f641ae097d906b831f7c1b20d7d50628257d41aa0c5dd06a8317641aa095d906a8317741b20d5f206d03581a8092db049f9836f5c127e60d7db06bf983576c1abae0d5e406a03301900c50427203501980c50420113f41820bdc105e82770417a0adfd05e82eef41760adc105e82efe41820b9f905c82dee416e099b905b82a7041720b7,0x832081007ee07cc07aa0788076607440722070006de06bc069a067806560634061205f005ce05b905a4058f057a05650550052e050c04ea04c804a6048404620440041e03fc03da03b80396037403520330030e02ec02b0029b02860271025c02470232021d020801bf017601540132011000ee00cc00aa00880066004400220000)) else (if page < 15 then (0xed60f803c76a3a083c80e5da0e7e0f203975707901cb8a04e02071418004ee202eb8803ae202db88036ed60fe03f76b07e01f3811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d41606d315ffb483f81f807e03e554043021000c004dc0608274134099f307803bc19c0b1055dc416e07903a01c40dc05801f00dc06002f0157983801b20c804c5000e206102080f80780290107702ec1600af053023b981ac0c8063821a000ff07983b817d0007c83941b00c505c4001f20f60728314171c5066032013809000e0043e41e40e106d0364125fe0f206f835013e092ff079037c1a80cf0497883841820be05e02c01333a03d00f807803b015006bb817c0b0057829811dfc0f007783a81cc0cee2839419bc507283273813c090047822810d1e02f016c07c03b010007c02dc50668327d01820bb05b82901291e02f00f804001f00d005ac008003081780b80500104b80dc03e01800bc054026b001840bc05c02c01400417004001c40d806802800c37817c0a004f826812dc20c105f02f01700b002071409a049f907a8357e41ea0e5fd07c83d7ec1e7ee0f3,0xd340d0f0cdd0cab0c860c630c400c2a0c140bfe0be80bc30b9e0b860b6e0b560b3e0b260b0e0af60ade0ac60aae0a960a7e0a660a2709e809ac096308cb088f082b07e207a60769071f06d5067e063505ec05a3054d04f604ad04640441041e03d50371034e030502ae0257020001a90152010900b30090006e004c002a00150000) else (0x1fe0fd079838018209cff07c83cc1920c1bc03b01b807c03a0190065e02c015a0aa05202333015809c0478234109a00c805802a01400980488230109a00c50580280122085ba00f304f007ac008003081780b80490228082000f207603a01840bc05c02c00e0041c08d5e0f3ce01e80b7880c105ffc03681ac0d405701e005dc00ce03501980c80600277e83541780b80590290133e60e003501980c8060eac70303881bc0c802fbe02000fa07403601700792e03700f806002f011df010007d03d01c40ca03c9601c40ca03b01780b7761abfe41e20ee0760340161700b0054829011e087e006f83681ac0ce04f6d02e813c09b04573035819c0c8063fe03ec1de0dfa081d007803801900900291d03a00f00700320120053ab05e00f3aa1bf82e01640380196fc35505800c354195829804d8d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051950bfc14009a010006b2a1808280041978c6a0ba01d6002d504b025002c014bf85a609604a005802980025011c08c044005001c00c00470237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c5a808e044003801169023801dcb0e2e0e603371637683900c9c08db20da02d6d835783500a9600aaa09204800480215f8aaa09200975639683a80d5d00e2e0ea0355540450210014004aa808a043002800da20cba0c802476907f03e00fc078,0x10210fd80f9c0f470efe0eb50e450dfc0dca0d660ce90cc40ca20c7f0c290bd30b7d0b340ae80a910a4709f009a6098e094508fc08b30877083b080c07b5075e073a06ef06be068d065b062905f705c5057a0549051704cc0481040f03dd0391035f032d02fb02bd029902670235020301d101850153012100ef00b00071003f0000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x155003e01100780138a0e006a82700c001ce2835415009c01400738806102a807c03a019bc02000f2074038819c06f0007d03a01ac0760300168092f008003c81c40ce05801bc7807c037010007c034011003f883ac1760b005682938a0b701bdc028013a099047821f601700a004c82581296c09001b0042000c105f02c013a099eac7030b803901000710370140092041016ff83c81c20df06a024aaa00bc03e00f0024001fa0fa07a033418a0bce282c414204ee202cf8a0bb01dfa837014009d0466402a01300890430213f019009c024010407bc00cc06402e80c003ae2833019009e04e0078039c5066032015c0a801700a25c03e01b80c005e02a014803b8a065026f1008203fe806ed03501980c9c08d63c80cc064031412bc40628117c41c80d4068833c18a0849701b807c03701800bc054029ff07d03e41e40e105f02dc125c80d40660314152091044eb02781300970437683ac17c0b0057829b0417a0a10277702f81600af055023bfc1e60ee06f02fbb817c0af055029811d9809c04802341140848003841bc0c904c8246d383f01e607cf307001800b405602a4b807c03701800bc05400e003d54005001800918030812407001900a0047401980a004e024411c08a0440213cc1780b70520274133dac2000f306483040f1fc0e006f83681ac0ced620f3dc05e028013a09a04677037819e0cd063023809de60f005d8278080031f3067027808155010a00a0035f8079830417009401600a3f01e60e006e8333cc182091,0x1159111a10d01086103c0fe50f820f2b0ec70e7e0e5b0e120dc90d9a0d500cc30c7a0c3b0be40bb40b9e0b7b0b3f0af60aad0a640a0d09b60952092f090c08cd08b5087908560800079c073906e306a7065e062f05e605aa0561051804ce049c045303ef03bd036602f602ad02610218020001b70161011800e900b7005e00220000) else (0x4001fe0fa07b03b817d0007e83e81e80ec05e7003641ac0d40640262e014009904b02501114a02d013809804b0054a00d003001480980117804001e40ec06802c7e03801ba0da06a0333f01c00dd06a0330139a00b00488238118088be05802bc1540a60477702f81600af055029a000f107703b01d00b08003c41dc0ec0740342000e106f03701b00a0d805c026412c0940446c02e014009904b0223401600a00488238111a00b0050024411c08cb0050024411c08c0446802c01400910460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8c804c02401120860426c02e014009904a02238014209e04e02601210007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023af814009f04d025811dbc0be050027c13408ec8054026012008904263029812c08e044021ee01600a90530290111f00f007483981c80a8f007483981c80c80547c03a41cc0e406402a3c01c00d10670330121e00e006883381980c8e006883381980c80487803801a20cc0640243f01da0ea0720330159d80bc05802b415408cec05e02c015a0a40467602f015a0aa0520233b01780b005682a8149980ac04e0234114084ac04e024011a08a0426602b012008d0450213f01e00ed0750390159f80f007683901980acf007683a81c80cc0564001fe0f306782fbc81de0e907202aff41f40f906e0307b01820ad0548232000f9074035418a0b8e2832410b0007f83e41e80e706c02e38a0d5057024005c010,0x120711bd1173112a10e11097104d10030fba0f710f280edf0e960e4c0e020db80d6f0d260cdd0c940c4b0c020bb80b6e0b240ada0a900a4709fe09b5096b092108d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01c20186014a010e00c400a1004a0000)) else (if page < 19 then (0x25806c01e00c005a0240065e010007903b01d00d003888014006001100700300117e04001fc0ec06e02f00fa3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00a17004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191002800c00400110060023b419a0c5058028012208edc06282f013a09a042e282f014009d04d0216dc15e0a90520244111a00c5050024411c085ee06082ec15e0ad0475702a012007102080c7141780b005682a810be20cd06082b415408cf106482e015a0a90444001f20f607a03241710007e83d01b80cd056db828013a09904b0222e014009d04c8258111b80bc0500274134094dc05e02741340940466702b812008f045021bc01de0ea073033815d0007083781b80d00507803801a20ce0640243701780a004e8250119780a004e826812808c8003f41e80ec06e02f33815c09e047822810d9c0ae04f024011e08aae04f024011e08a0437802c415c0ac0540243a01700b00548298111d00b805802a4148088ec06803341940c40467603701a00cd06202332815409a0470230117f40ee07603ac1940aad8068032418c0c40447403401920c606202228c066027012008e006ec06e03341940c40467603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e3e41ec0f407403601710007c83d81d00d805c7d03781b80db065026a000ff07d03d81dc0de,0x136e131712c01269121211bb1164110d10b6105f10080fb10f5a0f030eac0e550dfe0da70d500cf90ca20c4c0c030bba0b710b280adf0a960a4d0a0409bb0971092708de0895084c080307ba0771072706de0695064c060205b90570052704de0495044c040303ba0371032802df0296024c020301ba0170012600dd0093004a0000) else (0x3b019a0c105682a413bdc0be05782a815208ef305f02dc15209f043c600b004100e8064011fe0fd07703781820bbff07e83d01c20db05e6f030416e09f04c823a000c105d827c1320408d016803c01c00d802a4c06601700a004e006d505b02a0082039d505b027006c01cff07e83e41d00b7d505b026006c018fd07c83a01b00c1ff07e83e419a0bbff07c83cc1b00c1df04f027013608ab604f026012e086b605702a014e086e605b02b81500a7e605702a014e086e605b02a014e086ba05702b015608aea05702b015608aea05d02b815608ae605b02b814e086e405602a014a084da05d027013608aba04f027013608afe07e03ec1d40dada04f027013608afc07d83a81b40bad605b027812e086d605b0278130097d605b026012e086d404e026012a084df04c025c11f0007903b01d00c205e02c01400700208f017807c037010007c0340198f01fc09e03e010007c034011fa07a03881840bc04d01e0083901680ac02200e8054014006f305f02dc14009d04c821ef008003c81d80e206501c7f83841820bc05c02bc1239a0cb06282f014009d04d58010006102e015c0a00209701b807c03001780980171c02e00f004001d00a002e000ed070836019a0c50504700fa061010007402800cbc02000f207603a01600717c04001f40f407402e00f25c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600416004001840b805802800825006801c00a404c0240044a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008,0x128a124111f811af1165111c10d3108a10400ff60fac0f700f340ef80ebc0e800e440e080dcc0d900d540d180cdc0ca00c640c280bec0bb00b740b380afc0ac00a840a480a0c09d009940958092908ac084807e40782072006ca0673061d05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 22 then (if page < 21 then (0x5f805400a357033809db6c1c0060db60da02d65c06001032e02e80758d016c036c680ae01768606401235883581a805602a5fa05602a0058028d0e0ce0660138099ac019c0cc02701327406b02d80f807803b005c780c205701f00dc04001f00d4600b005501b808003e019e046af02d01580a9c406c83541820a4d8064830413a099048eb006702b809c02eed05702b015608ae2833410b960ae05602af141700a004c825810bc406081065007103380dc0600290124001e20ee06803341820ad9401a009203801800a400b7c04001f40d806102a80f38812e038819c07c02f016ca00d006501c00c00520268e017007801f00e80640191c02e00f003e01d00a00325003701800b40520260045f010007d03a01c40d603bf305f02f016e0a904c822a5803c01800b4054011002ca009203801800a404c0248e00f004001d00d004400b1002480c00400110070032e207a03701b00d604a0155e40ec05e02c015c08c016b081d80bc05802b811802d1103b01780b0057023005a3805c01d808003e01d00a5f010007d03a018409a02dbf01fc0ec071030813c07dfe0fa07c83b81820b78003e41e80d806482a7fc1e20e106a833c18bf20f107703b01820a98003c41dc0e806802b7880ff07883041700ad8003c41dc0c90548247a01700b0054829010f980c805b02a006c028d506282f014009d04d78838418a0c10488216ec1600ad0520244117a00b0050026c12208bb805682a414c0910446c03241820a904e82676018a0b8050026410bce0b805802a4148088,0x11af118a11651140111b10f610d110ac1087106210230fe40fa50f660f0f0eab0e540e150dd80d8f0d500d140cf10cc20c790c560bff0ba80b510afa0aa30a4c09f5099e094708f0089a084307ec0795073e06e70690063905e2058b053404dd0494044a040103b8036e032402da0291024801ff01b6016d012400db009200490000) else (0x7101e60a404e82671a030416202e0167101e40e104f8274121ac41c0060aa8029008802801355022005002480c005a02000f8047341780b005682a81490007c83d01e00e406c03201700a8f907383201600a90520260120084ee05d82c015e0ad04f823b1a033417602e01600a2aa006402200a004ed833417609d04a0233e41920b0054829013355022005002680c0040019008803a5806c02680f006002d0120046aa013402200d00355408f02780bc04101b808003e01900880139f1bb6aa04400a004d01780a40400118e018409a03c010007402800ced46af03501980c9f80ce03e01a80cc0640274001840bc05802800e004001900b00523005802480e004001900a0046aa00bc02200f0026af07001800b405602a7c83c81b40d904c824aec14009d04a02301171002800c00400110070017b51c0fb81bc0d0067832810e04e9401a0092030014809802355025c128057019407c03b01c00dc06002f0148047b51abc0e406a03301938103cc0b405602a58010006102f015c092020008eb102d01580a9f20f607403541920b88003081780b8050018008002200e0067f83e41e20ee0680324161c08d5e07903081680b31e030816c07c03b010007c01dc40a082000fa06101000740197c04001f40e206b02e00ee000fa06102d814007c03b010007c02d1e030816c07c03b010007c02dc08d5e07902d01640330007903b01840bc05502800e0041e00c004001d00d005002200e006002358835c0b4054dd80da06b03531b02d815c03601758104e0072c0826003174c15802cba60a80145fb05b00dafd82b805d8dc17403acbe0c8024689067013b5703300997e015802c,0x130f12d212931249122411e51172112910b810480ff20fa60f670f1e0ed50e620dfe0dbf0d320d1a0cb40c500c110bbb0b3e0ada0a9b0a4f0a0609bd0966094e08f808a107fa07ae076f070b06d90690061305bd0571050d04a9045203d50371032502b5023a020801d601970172014d0128010300de00b90094006f004a00250000)) else (if page < 23 then (0x2800bb040010407c03b01c00462007103080c003e0110070032c008003e81840bc05801000763c05e01f00ec04001f00e803a8207d03081340820300168033880e004001c40c0030017807e5c07103580f8076030017803b901a80cc029012804801400680030816009a03c00e8050023f40e8071030817809a03c0104780bc03b010007c02c00e9401e409203001480900110007083781b00cd06282838812e03881ac07c02f014ca007003001480980220059600ec06002d01200440172c03881ac0760300168092f008003e81e40ae03700cf101e60dc05c028013a099fc05d024008203d0086c03201700a805002641280900424001c20c105f02e015a091dc060827413208c80030417c0b8058027412300070830417c0b80580277f01740ac02080f4059740ae05602ac137c507c83cc083c0c1f80f303881b40cc064ff07e83e41ec0c905c7101fa0db05f02a813f1801c00800320160088017880f9048c001f20f607a03801be0d405c02635883c00e17403880f20490078038010dda1c407f03e41e409203f01f00c17e81580a803881040635f812403700c805c014004e046af2aa071023811804e01840780290100074033c00ac04f026008202c010807b5881a80cc0649401c40ce04101b80a40498e0ae054029f880ff07c83c81c2092aa802900c8028013d5cd63ac4047ac4027c407f83e41e40f10497101fc0f907901f40417c04001f40f406102a80f2800e006002000c80580280110070022aa04400a0030017808003a01100471015e0aa05482481230007c83c81c20dc0678280124091f207083741ac09d0495f010007d038816c09a03bbc05682a81520910464b80e206e01f00dc05e02a014e3405702a006e027c6c5d105702a006e027c680ae05600ec0575f8120010,0x1472140e13aa134612e2127e121a11b6115410f1108f10380fe10f8a0f330edc0e850e2e0dd70d800d370cc70c700c340bdd0b860b3d0b010ad10a780a2f09e5098e096b08fa08d5087c080907bd076406bd065a062805d105a205580519050104e904d10487043d03e6036a02f702ad023c01f3019c015300ef00b0006400250000) else (0x11802c00dc04001f00c8052f008003e81e40b005701bdf010007d03601840b603bbe02000fa074030816c0777807c01f40f206102b80de3c05e02080dc03e0190074700c205501d808003e01df006703200c2051008fc83c41600a90520222e807101e409d00f0043880f205782b4124091e006703200e2051008eb103501980c805a02a7c83d01ce0d806482dfe41e20ee0708324161c08d5e06102f815003f760a004f82741180859401e40ca030014809a3005802080740320169401a006e02f01680a7fc1e20ec074038419f1802c00dc03e01d00ce4831418209d04c825a5003701780b4052008f906482a414c0a40447583341760b00568233341780ad05502a41230007f83e41ca0b7054f101e20c104f82479f83f81e007e0387101820ad04c8246e9027012001c0087101e20c104e8246e9027812001e0085d204c0240030010ba409e04c007803174813c09c00f0072e9027013001c00c7c835414009904b7101820b004e82478016c08503000db801aa0b603000dbc81740b6059f101c20c1058703011f0830416e0b001bf903901ac0d406403141780a004f8274128092c004001c40dc06c028010407c03c01c00c2e807c03b01800b4054024010007403400c97047816e06e01b80c005e02000f806801d7c09602ec10007d03880ec06002d00df903b81c80be05782a414e0920470213b01a007c03701900c0052026012005ad80bc05801f00dc04c02000f806401dc00c0052026012008002200e00600225011805b81a006e03001480800320088003c81d00d006102f01600a00380105e02500b704001e40ca03701800a7901a80c8037017809c02400a0026801e00e006002d01500a404c00cba04001e808203b01b80c0054020f206f83501700a004d82641290007d03c819c06e0300148092fc03b01780ad0460104062011,0x150d14b6145f140813b1135a130312ac1263121a11ce1184113b10ef10a6105d10110fc80f7e0f340eea0ea10e570e0e0dc40d7b0d320ce90c9f0c620c230be60ba70b6a0b2b0aec0aad0a6e0a2f09f309b6097a093e090f08df08c7088b07f4076a06e0065505d7055a04de046103e6036802eb027a020b019c012c00c900660000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x1780b803e01e008003e01d00d00380195006802800c0052024010006402200ec0048014008203e01e00a403201100655408802100a0049018008003a0110075701a007603801b80c005e02d014803b6013407c03b01800bc05a026008803a4007002d014809804001d00880380117809402000f207603880e00600290134901e00c005a02a012008002200e0065e02300b704001e40d005801b80800334006e030017807c0320140088022aa02000e206502800f007002d014d001e00c003e01d00a004401c00bd003c01b80c005e02d01500a401955025c03e01b80bc0540290088012000fa07403081780b605001d8082aa04a007003001480980480110056801800a404c0200088038018008f7070035017c0a004f825812408e8003fc1f60f907583781a80be0494001e40ec07403400c00520260127d03b81d80eb05f02f017608b01d7a01f00ec06002d015007c03a011a80340184092030014806402200ebc04901f00ec06e02000f80740338007903881b80a004101f00f00530007903a01840bc05c02b80dc041780b003e010007c03201600700220008203b01c00bc05a02401000322208003e818409a0300168046aa01f40e204d0180074032011f205602600d406603200b00312e038819c07c03701800bc055fe0f107583781a00c10508107e41c20de06683141820990307102c20ae01800bc05a029008f9035019e0be050027c13408efd06683041780ad04e81f00837c08e02000fa05b01d808003bf40c205e028010403a0140067903bc1ce0b805802ac1520a4fa07403881b80c204d01e00c30008203e018007403201600458410007d03d017004001d00d47007801f00e805002200b9401c40920380148090023fe0e106082f01700b004fdf80e20304124091014007a6c0b602080ec06e02600b5c0100071033814005e0299601b006002d01200740232c036013407802d01480465803c01780b4048011005ca00d004901b80bc052011d6055507f033812407e0274a00d003701800bc05202494012406e03001780a40491c01d808003a014008802e3803b0100074032011005f1426c07602080ec06e016b801fc0e206c034010405f7803c81d00e206102480e23805c02080ec03e01d00cc780c204f01f007c02c011,0x19d9195d18e0186317e3176616ea166d15ef157314f51486141313a4133512c2125211df11701100108f101f0faf0f400ed00e610df10d810d120ca20c3e0bd80b750b110aae0a4b09e70984092108bd085b07f80796073306cf0678062105cb0572051b04c4046d041603bf0368030f02b80261020a01b3015c010500ae00570000) else (0x8003e41e80e706382e230058024810403a019008fc83241820a905202478a10007c83c01aa0b80547e03e41e00c102080c0041f80f907803041240410180083811abcaa811e030815007c037017808003e00480030417c0b8056827c123d00e606082e016c0ae05682a7b01820ad05502a7b81cc0de06b034019e0ca064013a5807d02680f006002d0148033641920c5058028012208e9601b007803001680a40190007c83d81920c505c02c01530006802080f80780300148098040008ee06082f816e0af054823b4018a0b0048823810bc08d5e17c0b0047010007d030817c0a805001e008003bc08d5e16004001f40c205e02a01400920450106703201200710308147f01f20f2078039019a0c105782b41536004001840aa0500228083b51abc2e008003e81c40dc05001800a71a02d815c04101fe3405b02b81500279601f40e203c01800b4054029ee075836817c0b0057827013608ee046af0b002000c2058028011404001f80030417c0b8057827412355022005002480c005e0290100044009b20d705f028013e08e80030417c0b80568280123b60c105f02f01760b20550106e810007a02080f8076030010007c03a00cfc07c83c01c20c102080c0041d00e605c02d81600ae05482935416c09802080e7141700b605802b81520858801c4092030010006402200e80030417c0b805682a4141600124090017807c02400f0027e02e813807c02080f6000f207083781b00d606082741250007903841b00d40678324140092fc05602700f804101ec001c20de06c0324182091fc07c83841980c906082640830007f83e41ce0d806482e2000f907a03c01b00c806282e01514103401240700300148080032016a804c02000d0058024810407c03c01800a40400198003e41e00e4066032018a0b80540213c81dc0e106a034019e0ca060824811c041ce064027809002f008803e000ff07c83c81c20d40680334140092d106683141820ad054f3f07f03f01e40f004081078183a81cc0e403501980c9d58e060e607201980c97408003d010407603701800bc05a020aa811004802100a004901780b4040011aa814103400f007603801b80b4052011e046af0b002000c205e0280134040019,0x1950190618af1866180f17b9175616bc1665160215c6155614f2149c144513e11364130e12c512111177112e10b1105a0fda0f9b0f5c0ef80e880e080db10d310ce80c910c2e0ba40b410ade0aa20a4c09e80991092b08e20871080007b7076006fd06a6063505c4052004a2041803c2034402fb02a2024901fd0180010000800000)) else (if page < 27 then (0x1c40800304141ab823006102a807c03318030812405202000e806758197438a0cc0645d204c02400c2041010f141aa0bc056028013a0940480212000f1072834018a0b09b02d80ec03e01d80e006e026ba4098048010404201fb6040010407c03c01c00dc064030013007c0330007c83601920c105802b81520a0020c001c20de06e032418a0a09b02d80ec03e01b809802d1802c012405202000c80532f871410b97c38a0e5d505b02b808203ffa05f02ec15409a01d65f0e283577c16c0ae02080ff58858010007d03081780a805002480838a0d505b02b806c02ed6065d0e28216e803fc1e40df06a024803dbc0ba05b02b808203f8003fc1c20de06e032418a0c104fde010007d03c81a00b0038d106683141780b00568293341960c505e02c015a0a4d106483141700b005482931a02b8158041018e782f814009f049f683ac16c0b005782a011c0868e017004001d00d0032000c105e02e016002100f8076000fd07603901980c806282f01090007e83841bc0c906082481230007e83e41d80e806a0324182092a002000c204101f00e006001dcbe1c5032c600b00380100064028007aa81c408f00bc05602000f8013a01760b805682a4148092048fe83341780ad05482441191803c815406e02000f8067e01d80dc06002f01680a401c008c8060827c12208f0260107fc1fa0c105f02e01600a0cb80ba05702b00570007f83f01f20ea06f035c17c0baf906b82e014009f04c8253e41e20c105f02f01700a0048f583041600ae056829012208c0456082e815c0ad052024411808ad003e01b80c005e02a014809001d2e01f00ec06002f016809801d6e0a004f8264122085b7050027c132088042d5408f00f806e02f010007c03400a0027101f20f20708300124011d6065d0e283575783c01b40d606a02480e19c0ae05602a009c041018de02c010407c01f00e806402c00e,0x15851555150914b21473142713b6136c130812bc122511a7115010f910a2107d1058101c0fd30fae0f720ef20ea80e760e1d0dd40d630d0c0cb60c600c0a0bcb0b8f0b2c0ae20a7e0a0d09a9093808d408af085807f2078f073906e20674061e05c80589051804c2045f03ef038c031d02b90270022701a70150011e00c5006f0000) else (0xba411004e02600a0041018004401c008e283f01980c804e010407b7e02500a804c02400f2071018009b641aa0bc05c02c8149c20d5060827f601700a905002641280918003041760b8058028013f7e815809002080c405fc507f03381980c803f013afc03701820a8050026012809204802000a004101f00f003de20e106e03601820a0048c001f20f407883601a20c105f02f0141bc0cf05f02ec16e0a004f82481097401380980108046000fa07902b80dc04001900a5c010007103701940a00308003c81d80e206e0328140070030f406082e01640ad0548253601900c105402801320940480212000fd07c83d81b00b88003f41d80dc05e028013a08c8c01e40c202000c8058011b809a04501f00ec06e02f01680a6e008003c81c40dc05001800a6f017007c03b010007c03a0140075f805602a008203180030817809a04502080f806002d01480822006102680c005a020008803ae807c03c01d80c806002f013006802200bcb80ba05b02b815803e01e00ec06002900d003a2006102680c004001d008803b1b02d815c09001b007c01f0007083781aa0c50504001fe0fd07a036c17809d88014008202d010007402200e8003081780b805001e008003a01a00a4782200c104e82640bc03e018008003e018008803a5006801800bc052011003e102f01700ae05001c008003e01900a4001840bc04901c0064028011d0060824411c08c0444001fe0f907a03c01d00e006a032018a0b805402632f17441740b605702b015006801b80c005e00eff07883b019e0c1048e6831418209d04d0267fc1e20ec068033c1820b08003e41e80c906282e014009904a63405702a00820318003e41d00c905c0280132091df05d027813608ad0066830416009d04882235c1920b8050027c132088d106683141780a004e826a000f107703b01920c50585f010007d032817008a03cf907883b01a00c906082c3fc1b60be05d82a813e03a9401e40ce03801800bc0520249402000fa079038819c07003001680a6000fa074030813408203e01c00c005a019d5c1c506ac0010407803701780b4052019008d0018004101f00f006e03001071426c05f02b8104076037,0x18d0185017f91786173d170e16b81661161515be14fd14a7142913b9137a131712c0125011fa118a114010dc108510160fb20f430f040e7a0e160d8c0cf20c8e0c350beb0b940b300ab30a0e09b7093b08d8088f07ea0750070706be066805f705b80554051804c2046c041603bf0368031202bc025801da0150012b00bb00570000))) else (if page < 30 then (if page < 29 then (0x68033c1600a00490244118084f2072033c17c0bb05802bc124084f2072033c17c0bb05802bc124084e283fc1f20f2067830416e092ff07c83c819e0cd062830417c092022ff83e41e40cf06483141820be0490117f01f20f006082b81240710260104060020fd07903b41cc0adff07c83c81c80de06a030417c0af0494001f20f207883b81a00ad048e802b41520a0049024411d0007c83c81e20cf0568246e80240021e40e606682f015a0a9048dd0060828412401c00c5d2060828403c01c00c5d0060828412401e00e5d0060828412401e00c55507002780c001eba009800c7c83c819e0be05d82e014009f04c825812574013c01eba009c00e57827c12408f0427903c41c80be05782a412408e0427c83c81e20ea074ff03f01f20c0008c001e40f1074035019e0c50580213f01e40dd06a033c1980be050027c1240848003e41e40f107703901a00cd0584001e40f107703901a00cd05802a7fc1fa0f907903b81c80de06a033417e0990494001e40f107603901a00cd06082b411802cad049024411a086ff07903bc1c80aff207883bc1c80afc5054824812208a044cf824812208f0427602ec1600ad049023010de40ee07202f81600af054824811c084f206a033c1820be04f8274124084cf04f824811e0848003fc1c80d406782f816e092d006682c0140099049024411dfe0f907903901a80cf06082f8125fe0f907703901bc0d406082f8125920a90490228113e40ed073033415be40f1077839019f9a0ad049023410d9e092048823c109740b4e022ba45a90115a904f008803d748b4e09e011007bfc1e40f10778393fc1e40ef072033fc81de0e406782bf3c15e0920478212bc1240910478212000f907883a01b00d005c02c2ec13e09b0430212481140860427903a81cc0e4,0x146b14081398132812c4124711ca11401104108710230fcd0f760f510efb0eaf0e630e170dcb0d8c0d670cdd0cb80c930c570be70bab0b6f0afe0a740a03099208fb0870083407f807bc0773073706e1066405f405b8055404f10481041103d50399035d032102e502c0029b0269022a01ee01b20176013a00fe009a005e002f0000) else (0x1ac0cba1c5072ca02300b701b80c005202000c804400bb80c005e029010007c0320110067101ec0be05782a412dc4079027c13a0990497101e40e105d82e013a0990497101bc09f04d025811dc407203501980c50426c02e014009904a024811a08abf40ac0540104062011c681c407902a0082031e203e41e40f106002480fc07ce204782380f305f02e013c09004781840bc05501f008003fe60f004f02400c205100f4701f00f304f02700f006102a80ee3805c020808003a0140067e83c41780ad0550244119dac2000ff07e83e81f20f2077037815a07e8003fc1fa0f907903b81bc0d706282a7ab1c0cc6c12807c83c41d20c505b02b80c803801800a404955038814101f00f006002f010007c009c409704780ee03e01800bc04001f008ff03e41ea0c0008d0410006102a814007803801900900416004001840bc0550280082aa071025c11e01f00c005e02000f804401c004e202fc13fac4aa806e032014009a03e01c00c005e029013008002397c38a0cc0645d204f02700c2041010c001fe0fd07a036c13bfe0f3077033c17c09f8003fc1fa0f207703901bc0d405f024aa00d005001800a404801f00c804401dc5070835413e091f907903841ac0d4067828013a092048c001f20e506b83141714006a82d815c0a804001040780300105f010007d03c818409a02dff07c83d01b00c105beb0278130097044d000f206102080f80780300104001fe0f907a036016f10038818406001d0088030011fe0fd07d83c81dc0e406f035017c0ba0494001fe0fd07d83e41e40ef07202e2000ff07e83e41e40ef07203701830007f83e41e40ee07203781a80be0495d004c024806e02200b80280099701740ae056027813809003d0104076030ba010006082f81700ad00e0042e8037018208c00e0063c81dc0e406f03501a00cf064824811c04ef206f035019e0be05d828013e0920470213c81dc0e405f02ec1600af0490238109e40ee072030417c0af056824811c084f207703901820be05782a412408e04279039019e0c105f02bc1520920427f83e41e40e406f03501820be05b824806de40ee07203781a80cf064824812208402763405b027808203fff07c83c81dc0e407083501820be049634057027808203ffc07c83c01820ae0490104060020,0x1a0d19db195d18ef18a5185b17f717ad1763170016b416681604154514ef147e142713d1134412c612051185110710cb104d0ff60f5c0f390e850e530e070dbd0d740cf60c790c3c0bbf0b750af70aa00a570a1b09b7096d0909087f080e079d071f06b9062c05c6057a04f0046603e9036c02ef027f01f5016b012c00af00700000)) else (if page < 31 then (0x3880f607902b415209f0490246aa071025c12801800bc0520110037e83e41ec0e8060df00fa07403601840b603c01df141f20f107603901a00cf0580106fc03c81dc0e406082f815e0920470210082031e2050018004101e00c0041c0c1e0070e203cc1d00b005682a4125abc1e60e003c81680b2054e203fc1f40f907b03d41e40e905371409a005e203c81e20ad054824b880f207882bc15a0928003f41e80f206f83581a80bc0497101e40e105f027c132092d5e17c09703f81e20d005802b410007e03c81a40c803e01d80c005e029013504100079038819c06e030014f0303901a80cc0648003fc1fa0f4076036c1797401820a104f024806e01c00bdf8080030417c0b805682a008203100e4400a004d01800b40400110077203141580a8052fe03e41820be05d82d815e04101d00c00410007c83c81e20ef07403141700b6057dd00f807803b01800b405402000e8068019f20f106a83141820b8054e082d81600ae0548216aa03c81dc0e406f03501a00cf062824811c0840277d837c1ac0d40497682c415c0ab0457903901ac0d406403141820a004f8274128092f206a033c17c0a004f826410997438a0f9079033c1820be03f0130091c509d03b81d80eb06502e807c03c01d80dc035c5049813a3806102680f005a02000e8066000fd07a03ac1b80bc88012408202d00e804401dfa0f9075837019a0c1ff05b824ffc16e0a004f824fc81cc0cd06082b415209d8f017806e02f010007c03200e8003fc1820bc05b82c0081d00c105802b4152088be02000fa06c035816c09b0007e83c81e20e406483141700b005782a4111600a004902080c005a02000e80640230006102c010407c03801b80c003e01d00cdb020008203e01e00ec06e03001780a403e0198003c818409a041018008003e01d008803b0813408202901000740320119b826006e030014809803e019008db00f807003701800a40460160044001840bc05c02680c004001d008803a5804101680a805201d008e3405b02b815803b0148030011f20f107703b01d00c1057ff83e41d00e706c030758197438a0f207703781a00cf049023809d7401760b70490244108041010807eaa04b80dc04101f00c005e01b00b804401c004,0x196a19061893185717f3178216e81691166c161515bc154b152814de1494142313cc12d71273123411dd117710f7109310570fcd0f4f0ec50e6f0e260d7f0d430d070c700c0d0b8d0af50ad20a6e0a2409cd09840962092608d0086c081507cc077506dd066105d7054004b6045403e3037302f6029f023901e3019a010d009a0000) else (0x76a2d3830010006102f01680ac04101f00f00700320180090041d583880fe07c83c81800ac054027010007d03301840b40560208043f01c00ac054027012007f03001680ac04101d80e0064010e203f81f80f9079038019c0c806002b015009c03f81d80bc058020ff03f01f20e006b035019c0c806002b015009c04801780b004001d80df880fa05782b4135fa0f905d82e01640a404a79030017c0b7050027c1320960490213880f906c02f816e0a004f826412c0920437c83c81c20be05b828013e099f8079030017c0b7050027c132096c0030814008203e01d80e00600200088038011fc0ce06401f80c2051008f141e40d406002f816e0a004f826412c092b001f40c205e02c010403be40c005f02dc14009f04c825810f2801b80bc0520240088022c007d03081780b00490100047880f305e028013e09d04cdd204f0270130090010f0033013c0980260104043c506702c41430007903c41d80e406802bc15bb80cd05e02b413a09a04a76a2aa87141e40da06b024b5881c40d406902280a6fd07102800f2067030015e0a804902000e204e02080f8076038e506282f01600ad0557101fe0fd07c827b8808003e81e40e2066032813006002d008cb01c00ce05602a00d80600270134078011be02000fa0710328170079abc38814007f02480fc0720308104040011e204041fc0f207803800fa020e2047807c02000f8074022007e203c81c209f04c824b5787101fc09204081f80e406102080463806102d80ec04001d0066801c00c0052024010004401c00c0047101820b0050702357955018206102a012408203000f8064022004e046af08f01840a803e01d807c03a016,0x131f1251117610b80fdf0efa0ebd0e670dea0d5f0cfc0c8c0bf50b9f0b140abd0a4d09f60992093b08ef08990869080507af0756070a063c05f305b6052b04a0044903bc035802f402aa022a01d30157012700800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2026 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9554 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000002444000025105001100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9555 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9555 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9555 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9555 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9555 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9555 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9555 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9555 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9555 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9555 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9555 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9555 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9555 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9555 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9555 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9555 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9555 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9555 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9555 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9555 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9555 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9555 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9555 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9555 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9555 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9555 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9555 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9555 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9555 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9555 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9555 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 42, refAt (1984+i.val)<9555 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2026) : refAt i<9555 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9555, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2026) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9555, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2026
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a9838d806a607d201a981dd806a61f22074c8097c1dcc025f07710097c1db4025f08450097c17ac025f00b30097c07ac025f00610097c2dfc025f010904b1402c614fa00b183e9802c615b600b182d1802c6091e00b182aa802c61eca00b185e2802c617d600b1823a802c607e600b183b5802c6158600b18420802c60f4200b183af802c60eb600b183b2802c60ec200b183ae802c60eb200b183b8802c60eda00b181fb802c6053200b1857e802c60a4600b182ba802c60bda00b18422802c603d600b187cf802c6025e00b18148802c2025f048f0097c168c025f0beb0097c29f4025f07d30097c2b6c025f0f650097c2f14025f076f0097c1dcc025f02d90097c0434025f010b0097c0444025f02b50097c165c025f012f00d4c06a404e304750138c15d404e301eb0138c1dc404e305f90138c211404e3076d0138c17b404e3027d0138c1dac04e305a10138c1df404e305b50138c2b0c04e308410138c1e8404e302710221c19c40887067b0221c0fac088706670221c199408870b2b0221c309408870e510221c29bc088708290221c106408870c4d0221c25c408870cd10221c3784088705a50221c104c088705a70221c1e5408870b430221c1e5c088703a70221c2f9408870ab30221c0d740d5502b582ba80ad6108a02b5823a80ad60ed602b5856180ad6108202b583d080ad60ebe02b583ad80ad60eae02b583a980ad60a0e02b5824780ad60b4602b583b880ad60ede02b583b680ad61ec202b5857d80ad61cb202b586f280ad609a602b5860580ad61dfa02b5800280ad61d3e0c2a8138c06a404e301090138c043404e3048f0138c168c04e30beb0138c11d404e30a7d0138c1f4c04e30adb0138c3d9404e30bc50138c15d404e301eb0138c1dc404e305f90138c211404e307730138c09f404e3076f0138c0b6404e3068d0138c1dac04e30ac30138c210404e30c130138c216404e30271015ac105c056b089f015ac0f64056b0c7b015ac12d4056b0685015ac088c056b0f61015ac3bdc056b01b3015ac165c056b04d3015ac0fa4056b0ea9015ac2aa4056b0f89015ac2bdc056b05a7015ac3034056b0b43015ac1f84056b05d1015ac1e4c0f2101eb853e807ae0fa601eb82d0807ae091e01eb82d1807ae03d602b580f780ad61f1602b5859b8169204e307710138c15d404e305f90138c211404e3076d0138c17b404e30a7d0138c1f4c04e30adb0138c168c04e3048f0138c3d9404e30bc50138c2fac04e304750138c1dcc04e3027d0138c1dbc04e302d90138c1a3404e3076b0138c2b0c04e308410138c1e8404e3075f0138c1d6c04e307570138c1d4c04e308590138c2e8404e307110138c106404e301890138c20a404e305a50138c0f6c04e30e510138c1a1c04e30ed30138c342404e30e4b0138c19fc04e305970138c110c04e3065f0729402c60aea00b18422802c6091e00b182d1802c61eca00b1822a802c614fa00b183e9802c615b600b185e2802c617d600b1823a802c60ede00b183b9802c605b200b1813e802c6088a00b18291802c60162027183b6809c60bda02718346809c60b42027183bd809c60ed602718561809c61082027183b2809c60ec2027183ae809c60eb2027183b8809c6056a027181388117e04e6045f822f811e608f20481844f81206082e04818738812061c420481872581206191a048182c3812060f02048187cf81206026a048180c48120603520710823cc1dc408f30575023cc17e408f30845023cc11d408f305a1023cc123c08f305a3023cc29f408f3076b023cc2b0c08f3076f023cc0f6408f30e1d023cc161c08f30135023cc31ec08f304b5023cc3d8408f30ef7023cc06cc08f30597023cc134c08f303e9023cc3e2c08f30741023cc057c08f3010d023cc05fc08f3098d023cc3b8408f309a1023cc3e2408f30607052f4117e0ede045f81398117e04e2045f83b98117e04fa045f816c8117e0d1a045f842c8117e0cce045f83328117e0516045f87008117e1c06045f87028117e1232045f837e80b3208ab0773022ac09f408ab076f022ac0b6408ab068d022ac2bb408ab08eb022ac1bb408ab0271022ac1c9c08ab06f7022ac1bbc08ab0fc9022ac38cc08ab089d022ac18cc1c090445813581116053208ea8221c02cc088703dd0221c04bc088703f30221c018c0887048f0221c29f4088705a10221c3e4c088701150221c04240887076d0221c17ac088708450221c293c088707730221c1a3c0887076b0221c2b0c088708410221c1e840887075f0221c1d6c08870c130221c1dc408870fbd0221c258c08870dc30221c2b14088703d90221c0034088705870221c2bdc0887081d0221c0e5408870aeb0221c148c0887081f0221c1984088703f1044f4090e00c6024382fd8090e0072024385f98090e1466024385f08090e10fe0b788097c04bc0487013d023a407ee080e01fb81b2807ee19ae099080b5c3ba41789016980b2805a60ae6016980b5813ba02cb016900b2c059409d901e58305807960c1201e586008079603ca097880ccc066403f70a2300fdc25cc03f7042100fdc104c120d01e7801c826ba03670fbf00d9c3f04036701b100d9c1964036706a500d9c1aa403670f2b00d9c3504036708130387406c61f7e01b187e0806c6176601b187da806c60d0a01b187dc806c60eda01b183b8806c60ee601b1842c806c61dee01b1859f806c61cae01b187e1806c6080e01b18564806c606ca01b181af806c6081201b18121806c60e1e01b1845e806c6081a01b18398806c61e8601b187e2806c60c4e01b1832e806c61a1a01b1849b806c603f601b18316806c61f8e01b18725806c61f9201b187e5806c6036201b3823c806ce090201b38222806ce00ca0b1a80d8c1dc4036305f900d8c1db4036305eb00d8c211403630b3f00d8c392c03630b0100d8c1d3c036305dd00d8c3f340363061f00d8c06c4036701b300f3c1de403cf0fcf00f3c079c08870fd10221c117c088704550221c110c1fa7076907e9c02941fa705d907e9c01941fa5) (ReplayFast.packedGroup 3 0x1a982fc806a61ca601a9853b806a604be093c80c9c064c0353018f055d404be0bb2012f83b8804be0eda012f803e804be0112012f8526804be19ca012f85af804be032608428053c029c025f00010097c01d4025f097b0097c01f4147900b18765802c60ee600b18346802c60b4200b182d1802c614fa00b183e9802c615b600b183bd802c60ed600b18561802c6108200b183d0802c60ebe00b18247802c60ede00b181fa802c617d600b1813e802c61eca00b18058804be08ea012f85e2804be08aa012f81ed804be1ca2012f8332804be15e6012f83fc804be113a012f82c3804be07b2012f8109804be0c62012f809a804be09a6012f8097806a614ee01a985d4806a60d0201a98175806a61f0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21383b58084e1586021384208084e0f42021383af8084e0eb6021383ab8084e0ea6021382478084e0b460213847c8084e127e0213832e8084e09a6021387818084e00ca0213872a8084e1f1a059680f5c1dc403d7076d00f5c003403d70c0d00f5c3e2403d705e900f5c297c03d70aad00f5c06bc132d01a983ad806a60eae01a983a9806a60bf6) (ReplayFast.packedGroup 0 0x21383b78084e0d0a021381f48084e0ee6))))
def a0 : List (Nat × Nat) := [(83,0x2800dc05a0290088038018007), (88,0xe203f819c0af056827c0fc04e), (151,0xe806ed0e204440e203c01800b405200c), (178,0x33818009e03f81840be040), (180,0x38019c0c004f01fc0be040), (181,0xe7e1c407f03e41e40c004901f80f8070), (201,0x1da8d5e07203881b40cc02d), (204,0x2fc17007c83d01b00b804001fc0e206c030814009e03e), (212,0x197017009904b022007a03b), (216,0xf206002f816e0a004f826412c092), (217,0x79030017c0b7050027c132096), (242,0x2000fe06e03081780b205702780f803e011), (243,0x11e03f813c07c03b010007c03a011), (245,0xe046af0e205e023808003c81840a8038010007402200b), (253,0x5801f20d9067026412008003881840bc020), (265,0x7101fc0ce04c825812208803f0138082021), (289,0x1c08d5e55408f04700c203e01d807c03a011), (546,0x2f816e0af05682a815208e), (554,0x3880fe07803381600af056827c12408e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758561801d61082007583d0801d60ebe007583ad801d60eae007583a9801d61c32007583a7801d6160200758058801d60a4600758085801d60eda007582d0801d60b460075853e801d60fa60075856d801d60ef60075859f801d60f02007582f7801d60ede007581e9801d600060075825a801d60d0a007585e1801d60aea0075803a806da0007002b0001c000c02a305cd04ae4026e091e009b82d18026e0a0e009b83b58026e1586009b84208026e0f42009b83af8026e0eb6009b83ab8026e0ea6009b870c8026e0e9e009b85808026e17d6009b83b68026e0162009b85838026e0a46009b80888026e0216009b82d08026e14fa009b83e98026e15b6009b83bd8026e167e009b83c08026e0bde009b83b88026e0bba009b86098026e1caa009b859c8026e013601518138805460bf6015182e7805460b76015182ed805461cb201518592805460f8a015184c580546037209608058c070c0163010b0058c1db4016307710058c123c016305a30058c2fac016305550058c03dc016305a10058c29f4016307d30058c2b6c0163077b0058c2cfc016307810058c1dcc0163076f0058c1dac01630ac30058c2104016307a10058c1d7c0163075b0058c1d5c016307530058c304c016306830058c3d9c016306610058c34ac01630bc50058c104c016300b100a8c15d402a305f900a8c09bc02a301ef00a8c060c02a30ed700a8c395402a3027100a8c3dfc02a30e5900a8c0adc02a30c6d00a8c281c02a3015100fbc080414dd018383308060e0ee6018381538060e1416018383b78060e0d06018381e98060e04da018380fb8380a016302a70058c0fbc0163010f0058c042c0163076d0058c1dc40163048f0058c168c01630beb0058c1554016300f70058c168401630a7d0058c1f4c01630adb0058c1dec01630b3f0058c1e040163076f0058c1dac01630ac30058c2104016307a10058c1d7c0163075b0058c1d5c016307530058c2f0c01630ba50058c308401630bb10058c3964016305970058c134c01630d270058c00ac1f01009b83b58026e1586009b84208026e0f42009b83af8026e0eb6009b83ab8026e0ea6009b872a8026e0162009b82aa8026e0a0e009b870c8026e0e9e009b82d18026e0a46009b80c18026e013a009b87758026e0136025b82cd8096e14ee025b85e382c020307076b00c1c2b0c0307084100c1c1e840307075f00c1c1d6c0307075700c1c1d4c03070e5500c1c02c40307076d00c1c2c1c0307052300c1c15540307077100c1c123c03070c1300c1c1684030705a300c1c29f40307025b00c1c2ce4030705fb00c14096e0eda025b82f68096e0ee2025b807b8096e022a025b80888096e18c6025b85668096e157a025b87be8096e010e025b84c98096e1b6a025b830a82aea0307076d00c1c148c030705ed00c1c1dac03070ac300c1c2104030707a100c1c1d7c0307075b00c1c1d5c0307075300c1c3954030700b100c1c2c1c0307077100c1c1554030700f700c1c04640307011100c1c042c0307076f00c1c141c03070e1900c1c1d3c030705a100c1c168c03070a7d00c1c1f4c03070adb00c1c1dec0307077d00c1c123c03070b0100c1c2fb403070b3900c1c2cfc0307078100c1c2f740307027100c1c3964030705cb00c1c09f40307025b00c1c0f540307095d00c1c258403070b9100c1c3a7c03070aa100c1c060c05230a650421409f60b42027d82d1809f614fa027d83e9809f615b6027d83bd809f6167e027d83c0809f60eda027d83b8809f601ee027d808a809f60ed6027d8154809f6055a027d82ba809f6178a027d80f7809f616ca027d87ae82aea04e30bc301094096e0b42025b82d18096e14fa025b83e98096e15b6025b83bd8096e167e025b83c08096e0216025b80868096e0ed6025b85618096e1082025b82478096e1826025b82e58096e1662025b82cb8096e04b60271810c809c606aa027182bf809c602a20d64810cc235c043308dd010cc08641c7901b78247806de0b4601b785f5806de0aaa01b78137806de03ba01b7808a806de022201b782d0806de14fa01b783e9806de15b601b783bd806de167e01b783c0806de0ee201b782fc806de0eda01b782f5806de108a01b782ee806de0ed601b78561806de108201b783d0806de0ebe01b783ad806de182601b78136806de0a4601b78583806de0bb601b7851a806de130201b785ee806de131201b78537806de0b7e01b780c4806de0f8a01b782cd806de036e02718156809c606ae0f5e8136c16ec04db05b90136c1dcc04db076f0136c198404db0a070136c0a9c04db0a0b0136c09b40f09026f83b5809be1586026f8420809be0f42026f83af809be0eb6026f8247809be0b46026f8050809be1dd6026f87b38166a04ab0773012ac1dbc04ab026b012ac0a7c04ab0951012ac2c4c04ab073f012ac248404ab066304464062e140e018b81378399200eb01f9003ac168400eb05a3003ac29f400eb07d3003ac2b6c00eb077b003ac141c00eb076b003ac2b0c00eb0841003ac1e8400eb075f003ac1d6c00eb0757003ac1d4c00eb0e19003ac1d3c00eb0b01003ac2cfc00eb0781003ac1dc400eb05f9003ac1db400eb05eb003ac293c00eb048f003ac304c00eb03d5003ac07d400eb01ff003ac07f400eb057f003ac148c00eb0eeb003ac062c00eb0f73003ac044400eb08f5003ac292400eb007503a54084e0ede021387658084e04460213812a8084e1a1e0fc480fcc141c03f3076b00fcc2b0c03f3084100fcc1e8403f3075f00fcc1d6c03f3075700fcc1d4c03f30e1900fcc1d3c03f30b0100fcc293c03f3077300fcc1dbc03f3048f00fcc168c03f303e900fcc09c403f304b500fcc084c03f301f9013ec3c0c04fb0e55013ec3b2c04fb022300d9409c600aa0271802f82ce2042707730109c1dbc0427076b0109c2b0c042708410109c1e840427075f0109c1d6c042707570109c1d4c0427048f0109c168c042706850109c084c04e302230138c13ec04e3004f0138c017404e30e530138c3bd40b2d) (ReplayFast.packedGroup 3 0x9b83ab8026e0ea6009b870c8026e0e9e009b85808026e07d2009b80fc8026e14ee009b815483e1200eb0115003ac043c00eb010b003ac1db400eb0771003ac123c00eb05a3003ac141c00eb076b003ac2b0c00eb0841003ac1e8400eb075f003ac1d6c00eb0757003ac1d4c00eb0e19003ac1d3c00eb0b01003ac2fac00eb0555003ac03dc00eb05a1003ac29f400eb07d3003ac2b6c00eb077b003ac2cfc00eb0781003ac1dbc00eb0c13003ac02c400eb0523003ac026c00eb0075004ec34b4013b085f004ec2124013b03f7004ec027402a30eeb00a8c166c02a30a7700a8c2f0c02a30ba500a8c2efc02a30e5900a8c165c02a304d300a8c349c02a3002b07c0401d6013600758283801d60ed6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8410024c1e840093075f0024c1d6c009307570024c1d4c00930a4f0024c1f9c009306810024c2f0c009302a90024c2ec40093070d0024c396400930f850024c134c009305970024c0964009305cb0024c053c009304fb0024c2ffc0093002b0024c21e40093004907c04026e0a0e009b83b58026e1586009b84208026e0f42009b83af8026e0eb6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a30024c2fac009305550024c03dc009305a10024c29f4009307d30024c2b6c0093077b0024c2cfc009307810024c1dcc0093068d0024c1dbc0093076b0024c2b0c0093) (ReplayFast.packedGroup 0 0x24c1db4009307710024c123c0093))))))
def a1 : List (Nat × Nat) := [(1,0x8c00e006e029010007c032005), (36,0x1c407f03381820ad04881f809c020), (58,0x1c40a083f819c0ad03f0138040010), (77,0xe203f819c0ad03f0138042010), (193,0x15503880ad0548248122005), (197,0xf206682f01700b705682a4122088), (265,0x7101e40c004f8264124091), (268,0x6802c015a0a004f8248122088), (298,0x1c407902e015e0a9049024411c088), (310,0x2aa07101700ad0548244110005), (311,0x1c407f033815a07e027010406202f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12981ec804a604220129808f804a6023a01298209804a6111a01298373804a608ea012983ca804a619da012983cb804a6013e01298566804a60a4601298039804a600120c5c8092c0274024b059b0092c1dd4024b07770092c0ba4024b02df0092c0b8c024b085b0092c0fa4024b042d0092c10ac024b076b0092c2b0c024b08410092c1e84024b075f0092c1d6c024b07570092c1d4c024b048f0092c304c024b05a30092c1cb4024b025d0092c09a4024b02630092c3964024b04fb0092c11d4024b04d30092c17cc024b06010092c04a4024b05870092c1c94024b071d0092c0d34024b057f0092c047c024b087f0092c04ac024b00b10092c049402770cfd009dc00d402770a31009dc3cc4027703d9009dc14fc02630393071f404ae013a012b82cd804ae0252012b82c3804ae069a012b83ba804ae04d2012b823a804ae0eee012b8174804ae10b6012b8054804ae013e012b829f804ae013605548094c1ddc025307750094c098c025304d30094c18040253076b0094c2b0c025308410094c1e840253075f0094c1d6c025307570094c1d4c0253085b0094c02740253059b0094c0b7c025302e30094c1cb402530e590094c17cc025302690094c11d40253025d0094c13ec025302e90094c0b94025303e90094c10ac025303ff0094c3da402530def0094c0d4c025301290095c02a40257009f0095c14fc0257009b02aa404a60ed601298561804a6108201298247804a618260129843f804a6002e012982e5804a6016201298095804a602520131851f804c6008201318045804c612ca013181ea804c6000a01318291804c6128a013181c2804c60a7e0131848f804c607d60c1a8058c21fc016305cb0058c319c0163081d0058c2ba401630029058b4027607d2009d83bb802760eea009d83b5802761586009d8420802760f42009d83af802760eb6009d83ab802760ea6009d8247802761826009d8058802760b0e009d87b480276013a013182cb804c604ba01318133804c604d201318131804c609f60131872c804c608ea01318269804c60be60131843f804c601660131809a804c60c02013182e5804c618ce0131840e804c615d20131801482c5a013b042b004ec10b4013b00b1004ec161c013b0121004ec3da4013b03e9004ec1ddc013b0775004ec1dac013b0ac3004ec2104013b07a1004ec1d7c013b075b004ec1d5c013b0753004ec123c013b0c13004ec29f4013b01f3004ec0274026304b50098c397402630e630098c099402630be10098c057c026304750098c21fc026300b30787402760eee009d80f9802760162009d86f7802760b0e009d81f4802760eea009d83b5802761586009d8420802760f42009d83af802760eb6009d83ab802760ea6009d8247802761826009d804e804c61caa0131872f804c604b201318300804c60b960131823a804c60166013185b7804c618860131878a804c6080e013180a7804c60b4e01318291804c60b4a013181c38278a013b0777004ec17cc013b00b1004ec161c013b0131004ec07cc013b042b004ec10b4013b0121004ec3da4013b03e9004ec1dd4013b0507004ec1dac013b0ac3004ec2104013b07a1004ec1d7c013b075b004ec1d5c013b0753004ec3864013b074f004ec123c013b0c13004ec29f4013b0be1004ec3204013b016d004ec04ec013b0b01004ec0984013b04d3004ec18040139013b843f804ee01660ae28058c1ddc0163071d0058c15fc0163013b0058c165c016301f30058404ee0856013b8216804ee023e013b81f4804ee0eee013b83ba804ee0ed6013b8561804ee1082013b83d0804ee0ebe013b83ad804ee0eae013b83a9804ee091e013b8609804ee04ba013b8133804ee04d2013b8131804ee09f6013b872c804ee08ea013b8269804ee0be6013b843f804ee0166013b8003804ee027601518085805460c02015182e580546162e0151802080546184e01518014820720163042d0058c10ac0163071d0058c15fc0163011b0058c047c01630a550058c0fa4016307770058c1dd40163076b0058c2b0c016308410058c1e840163075f0058c1d6c016307570058c1d4c0163048f0058c304c01630a7d0058c04dc016300b100a8c12d402a30e5d00a8c398c02a3026500a8c2f8402a3047500a8c21fc02a300b300a8c31e402a3016d00a8c1c5c02a30ab700a8c055c14bd00b1838e802c60afe00b1809b802c6085a00b18215802c6023600b183ba802c60eee00b18174802c605c600b1842d802c607d200b183b5802c6158600b18420802c60f4200b183af802c60eb600b183ab802c60ea600b18247802c614fa00b182f9802c6029a00b18058805461caa0151872f8054604b201518300805460b960151823a805460166015180038054619fa015186d8805461e3a0151802180546006a015180b78054603a20151829f8054619b60151875480546131a015182d38054607b20151820580546072a015184a0805460cf608a08058c0534016301370058c10b40163042b0058c046c0163011f0058c0fa4016307770058c1dd4016305070058c1dac01630ac30058c2104016307a10058c1d7c0163075b0058c1d5c016307530058c38640163074f0058c123c01630c130058c29f401630cc70058c05c40163016f0058c05b40163010b0058c2c04016302610058c134c0163060100584042e10fe010b8059832c2016305f30058c172c01630bdb0058c34bc0163002d0058c207401630a5f0058c055c1339009d82e580276085a009d8215802760262009d80908027602be009d85f0802761b72009d86d98027600760a5e804dc10b4013705a3004dc35cc01370fa7004dc38e40137038d004dc0e4c01370a19004dc38040137037b06f7401d606060d9e8024c141c0093076b0024c2b0c009308410024c1e840093075f0024c1d6c009307570024c1d4c00930e190024c1d3c00930b010024c123c009305a30024c1db4009307710024c2fac009305550024c03dc0093009b0024c01d400930049004ec15d4013b05f9004ec09bc1b05) (ReplayFast.packedGroup 3 0x12b80b6804ae039e012b8095804ee082e013b81c6804ee0722013b83c4804ee0e9a013b80f6804ee1e42013b80ae804ee13420a5e8095c1684025705a30095c29f4025707d30095c2b6c0257077b0095c1dac0257077d0095c16d4025708d30095c3644025708d10095c22340257037b0095c0e14025707810095c2274025707970095c148c025705f70095c0fac1b190129804e804a60b360129842d804a60eea012983bb804a605d20129804d804a60aaa01298216804a61ae6012981f9804a607d201298215804a60ed6012982d1804a60b42012983be804a60b6a0129853e804a60fa601298561804a6108201298247804a618260129838e804a61496012981c9804a60262012982bf804a611a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12b82cd804ae10b6012b86b9804ae0252012b82c3804ae108e012b83ca804ae0856012b8090804ae1ed2012b86f7804ae0136012b82aa804ae024a012b82cb804ae05c6012b81f4804ae0b42012b82d1804ae15b6012b83bd804ae0ed6012b83be804ae1586012b8420804ae091e012b8609804ae013e012b8566804ae0266012b84b1804ae00fa) (ReplayFast.packedGroup 0 0x4ae14fa012b83e9804ae0eea012b83bb804ae05d2012b8216804ae013a))))
def a2 : List (Nat × Nat) := [(36,0x7101fc0ce05681f809c010), (58,0x10007c83441920c505c0280132091), (77,0x7142000fe078834019c0b005782b40fc04e), (78,0x7141fc0ce05081f80e204e), (88,0x15500a003c01c00c004001f00e8064022004), (133,0xaa8110038812408202000f8064022004), (146,0x7141fc0e106702840fc04e), (148,0x1c507f034019c0cd05682840fc04e), (149,0x38a0fe068033815a0a103f013802200c), (152,0x2000f207883901a00cd06082b411802c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318247800c60b46003187dd800c60062012982aa804a61c7201298094804b61caa012d872e804b61cbe012d8728804b6029a012d8748804b61eea012d878e814fa0253009d0094c166c025305a30094c1c94025300310094c155402530e390094c0494025305970094c1c7402530fbb0094c10b40253042b0094c15fc0253011b0094c1dd4025307770094c0ba40253085b0094c0fa40253009b0094c1dac02530ac30094c21040253048f0094c304c02530a7d0094c2f840253087f0094c04a4025b012b0096c148c025b0e430096c323c025b053f0096c02a415e9012b8004804ae015a09668094c02740253059b0094c168c025307250094c00c4025305550094c38e4025301250094c165c0253071d0094c3eec0253042d0094c10ac0253057f0094c046c025307750094c1ddc025302e90094c216c025303e90094c1dac02530ac30094c2104025307a10094c1d7c0253075b0094c1d5c025307530094c168402530a7d0094c1f4c02530adb0094c1dec0253048f0094c05b4025301290095c169402570e450095c0ca40257031d0095c239c02570e4d0095c3cbc0257074d0095c07b419b100318092800c60b2e0031838e800c61f76003181ee800c6085a00318215800c60afe0031808d800c614aa003181f4800c60136003183bb800c60eea003183b5800c6158600318420800c60f42003183af800c60eb6003183ab800c60ea600318247800c618260031853e800c6013e0031800b800c6159a0031829f800c6190a0031801a800c6008e00318095800c617c20031807a800c61f06003184ba800c612ee00318731800c6006e0031801d800c6103a003180188297a02570e5d0095c397c025705f30095c172c1035012980b6804a6006a012981f4804a60bea012980f8804a6029601298663804a61cba0129872f804a60b96081a804dc10b40137042b004dc1dac01370ac3004dc2104013707a1004dc3da40137011f004dc161c0137071d05374005e0eee0017804f8005e0026001782008005e024a001782cb8005e013a001782cd8005e0eea001781748005e05ca001781f48005e085a001782158005e0ed6001785618005e1082001783d08005e0ebe001783ad8005e0eae001783a98005e0b42001782d18005e14fa001783e98005e15b6001783bd8005e091e001786098005e159a0017804d8005e0b0e001786f78005e02420017800b804a6110a01298182804a6060201298181804a612c6012984a2804a6008201298084804a6006a0129803e804a602da012980e7804a60a46012982f8804a60256012983c0804a603e201298096804a6025201b7809d806de1a6601b78731806de1cbe01b785f083202027703f5009dc1d6c027700ed009dc333c02770669053a404b607d2012d82f1804b60bca012d8756804b615ae012d807a8397a0257076b0095c2b0c025709e30095c23340257074d0095c107c025701ed0095c180c0257015d0095c2654025707170095c268402570611052f404a60be201298566804a6013e0129816f804a605ca012981f4804a60eae012983a9804a603e201298094804ae000a012b872e804ae1e2e0e628094c2b34025303f50094c1d5c025307530094c2e4c02530fb30094c0fb402530ccd0094c01c4025302bd0094c1d2c025303e10094c089402530dd5072c4026e0eee009b804f8026e07ea009b80098026e0802009b83ba8026e05be009b81718026e10b6009b81728026e07d2009b82168026e0856009b83b58026e1586009b84208026e0f42009b83af8026e0eb6009b82d18026e0b42009b83be8026e0b6a009b853e8026e0fa6009b82478026e1826009b83928026e0e3a009b86478026e1a92009b82bf8026e0a46009b83358026e07d6009b808e8026e0be2009b86618026e0012009b83ca8026e00fa009b851a8026e181e009b85b48026e07da009b86668026e00e6009b82d28026e0576009b81d381e5a002f009f000bc0fa4002f0121000bc005c01370adf004dc398c01370e5f004dc00a401370ae3004dc2f84013700f5004dc011c12ed001380928004e0b2e0013804e8004e0b36001383ba8004e0eee001381748004e10b6001381f48004e085a001382158004e0ed6001385618004e1082001383d08004e0ebe001383ad8004e0eae001383a98004e091e001386098004e14fa0013804d8004e0aaa001380948004e0b0e001387b48004e024200138009804ae013e012b8566804ae0266012b8095804b6002e012d856f804b61cc6012d872f804b60052012d8571804b617c2012d807a804b6008e09768009c04ec002701290009c37bc002708850009c10ac0027042d0009c161c002701210009c3da40027009d0009c166c0027085b0009c1dd4002707770009c0ba40027009b0009c1554002701250009c165c002702df0009c0b8c002702e50009c0fa4002705070009c1dac00270ac30009c2104002707a10009c1d7c0027075b0009c1d5c002707530009c38640027074f0009c123c00270c130009c29f400270b010009c3a6c002702650009c0964002706010009c057c00270e590009c13ec00270e830009c17cc002705cb0009c2f840027085f0009c373c00270a750009c05440027012d0009c004c036f0db300dbc1e1c036f0a5f00dbc18a4036f0a0b00dbc0a04036f040900dbc38cc036f066b00dbc3b7c036f02c900dbc0e341385015185208054618fe0151802580546006e015184bb805460052081c809dc04a402770def009dc22140277042b009dc10b402770587009dc048402770f69009dc02740277059b009dc216c02770775009dc1ddc027702e9009dc026c02770555009dc049402770597009dc0b7c027702e5009dc0fa402770507009dc1dac02770ac3009dc2104027707a1009dc1d7c0277075b009dc1d5c02770753009dc38640277074f009dc123c02770c13009dc29f4027703d9009dc04ac02770b01009dc3a6c02770259009dc081c02770601009dc057c027704fb009dc3a0c02770787009dc2f840277085f009dc00dc18fd) (ReplayFast.packedGroup 3 0x75b0008c1d5c002307530008c38640023074f0008c00c400230b010008c0d44002300130008c14fc002301250008c165c0023042d0008c10ac0023071d0008c15fc0023011b0008c29f4002307750008c0964002304fb0008c2f84002302650008c39640023014d0008c1ddc002302610008c134c002306010008c0fa40023009b0008c123c00230c130008c155400230e830008c217c00230d010008c00a40023002d0008c207400230a5f0008c0044006f00370094c055c18fd0031838e800c60afe0031852a800c60e4a00318092800c60b2e0031804e800c60b36003183ba800c60eee0031816f800c607d2003183b5800c6158600318420800c60f42003183af800c60eb6003183ab800c60ea6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1183d0800460ebe001183ad800460eae001183a9800461c32001183a780046091e001182d1800460e4a0011838e8004614aa00118018800461602001181a880046002200298704800a61c7200298727800a60e5200298722800a6119e00298374822ba0023009d0008c166c002305070008c1dac00230ac30008c2104002307a10008c1d7c0023) (ReplayFast.packedGroup 1 0x46013a001182cd800460eea001183bb8004605d20011816f8004610b600118283800460ed600118561800461082))))
def a3 : List (Nat × Nat) := [(8,0x7141fc0ce06682840fc04e), (9,0xe283f81a00ce05682840fc04e), (11,0x38a0fe06702b414207e02700bc022004), (77,0x38a0fe06701f809c005), (149,0x880140092041014808002200e), (157,0x65c059810407e02f), (168,0x2aa01780b803e01e008003e01d00c8038018004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c3853e8070e14ce01c3809082f820373076b00dcc1da403730b4500dcc1c1403730ec300dcc0e840d5501b78215806de085a01b78178806de0e4601b78561806de1ee201b7840a806de0ed601b783bf806de1c220e248096c293c1ee50045801e80116008a012d857482572025307590094c1d4c025307b30094c30440f710125870f8365201e30ac30078c3dc401e30c0703b5402760eae009d8540802761a86009d868f8261a006f074b001bc16f4006f00f1001bc0f8c006f0e05001bc08f4006f0e55001bc394c006f004f0685400c60eae003181fa800c61b4200318608829fa005304110014c27f400530f750014c20a400530a7f0014c0fb4005305f105214005e0d16001785398005e0d02001783348005e059e0017815e8005e0596001781f68005e07e2096a8009c1c3c00270643045d4004604420bd28007c1764001f0a350007c305c001f0071040e400060136000183bb800060eea000183b580006158600018420800060f42000183af800060eb6000183ab800060ea600018247800061826000182d18000607d20001804e800060b3600018092800060b2e00018008800060b0e000186f7800060e46000180008003e1c72000f82aa8003e0026000f823a8003e013e000f800b8003e159a000f829f8003e0fd2000f86e48003e0082000f8007800a607ce0029872e800a61e6a0e5e8007c0274001f059b0007c168c001f00110007c37bc001f07230007c0004001f0e390007c004c001f04750007c1554001f07770007c027c001f03e90007c026c001f076b0007c2b0c001f08410007c123c001f0c130007c2b34001f01250007c165c001f05870007c005c001f053f0007c3724001f008f0007c011c001f04190007c10ac001f042d0007c0484001f07a10007c1d7c001f075b0007c29f4001f04fb0007c3a0c001f0be10007c25dc001f0f0104ba400060eee000180008003e0aaa000f80098003e08ea000f804f8003a002705550009c10ac0027042d0009c0044002705870009c048400270def0009c0494002705970009c02740027059b0009c0fa40027009b0009c1ddc002707750009c1dac00270ac30009c2104002707a10009c1d7c0027075b0009c1d5c002707530009c123c00270c130009c29f4002702610009c0994002702590009c0d5c002704d30009c3964002704fb0009c3a0c002700130014c18040053015f0014c2f840053085f0014c14fc0053001b00a84003e0002000f82aa8003e085a000f804e8003e0b36000f80088003e1bde000f83ba8003e0eee000f81748003e10b6000f86ca8003e082e000f82c38003e024a000f82cb8003e05ca000f81f48003e0136000f83b58003e1586000f84208003e091e000f86098003e002e000f85668003e0a7e000f83f48003e1b92000f80448003e1832000f85708003e0a46000f81f58003e070a000f86a28233a0003042d0000c02740003059b0000c004400030def0000c1dd4000307770000c0ba40003085b0000c3654000307230000c161c000301250000c165c000302df0000c0b94000303e90000c1684000305a30000c29f4000307d30000c2b6c0003077b0000c0004001f03850007c2854001f08cf0007c11d4001f04010007c0c14001f09450007c3c7c001f053f0007c2294001f074d0007c02a4001f01ed001840006085a0001804e800060b3600018008800061bde000183ba800060eee000181748000610b6000186ca80006082e000182158000605e200018391800060b0e0001809080006024a000182cb8000605be000181728000607d2000182d0800060b460001853e800060fa60001856d800060ef6000183b5800061586000183b3800060a4600018014800060802000181ab800060602000181818000608ea00018056800060002000f82d28003e13c6000f84668003e120a000f83a68003e083e000f80f68003e0c06000f80ae8003e0fb6000f80188003e03be000f87008003e1342000f81d281e8a000305230000c1ddc000300110000c37bc0003009d0000c166c000300290000c0d5c000304750000c02b4000304010000c22140003042b0000c10b4000305870000c0484000301250000c165c000307750000c0b7c0003085b0000c0fa40003009b0000c1dac00030ac30000c2104000307a10000c1d7c0003075b0000c1d5c000307530000c123c00030c130000c29f4000301f10000c0004001f07290007c23a4001f03db0007c3944001f06550007c13ec001f07870007c2f84001f0f170007c003c006f0e63001bc258c006f016d0640400060022000186f7800060e46000182d18000607d20001842d800060eea000183bb8000605be0001804e800060b3600018092800060b2e000182c380006085a00018174800061b2a00018014800060802000181ab8000608ea0001829180006015a000180f88000600620001870080006082e00018442800060136000182d08000614fa000183e98000615b6000183bd800060ed600018561800061082000183d0800060ebe000183ad80006091e000186098000607da0001813a8000604e6000183a5800060aca00018000800de006e0129829f804a61d22012981c8804a607b601298728804a60e9a012984b3804a61d0e01298301804a602120eac801bc1fa4006f0a3d001bc02341831003182d0800c60b460031853e800c60fa60031856d800c60ef60031837a800c60712003181c6800c6105a003183a6800c60a7e003181ed800c6188a0f528014c1ddc005305230014c17c40053042d0014c02740053059b0014c004400530def0014c1dd4005302e90014c216c00530d950014c1c8c005305870014c0494005305970014c0b7c0053076b0014c2b0c005308410014c1e840053075f0014c1d6c005307570014c1684005305a30014c29f4005307d30014c2b6c0053077b0014c004c005308cf0014c14fc00530dcd0014c104c005303810014c0dec005305d90014c1e0400530e010014c07c4005308310014c0e24005303ed0014c1d34005309890014c075c1d65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20780578081e166a020782878081e05aa0207871d8081e1c120e908100c2cfc0403042d0100c10ac040302f30100c0d3c192101f981e6807e60d1201f9859f807e6169201f98216807e60e0a01f9834a807e611fa01f987ac807e6125601f981d8807e60d6601f98355807e6074201f9875b807e6168a01f987bd807e61bb201f98700807e61d4a01f980f8807e6159201f98399807e606fe01f9875f807e605ba01f9816f807e603ee01f9869c807e6115607f280fbc10b403ef0a5500fbc0c9403ef031d03fa407c60e5e01f18430807c60d7201f1836081f3203df05d500f7c175c12d501cf830f8073e0c3a01cf82fa825f203870e0b00e1c38341e89016784208059e02ce01c382168070e0856) (ReplayFast.packedGroup 2 0x8f60422023d8154808f60d22023d859f808f614aa023d8392808f607fe023d8344808f61692023d8216808f60836023d8112808f60cc2023d8647808f61796023d8732808f61a52023d8739808f61402023d81f4808f61c6e023d832a839aa044b02d50112c38ec044b0e0907474081e150a020783b08081e0eba020783ac8081e0142))))
def a4 : List (Nat × Nat) := [(0,0x38a0fe06702840fc04e), (7,0x2aa04b025004901e00e006002f01680a4022004), (8,0x32418a0c104f8274132087), (9,0x1bc0be050027c134087), (11,0x31a04b81820bb04d025807c03a01b00c005e00e), (20,0xbf012807903b81820be05782a812408e04201a00ca041), (24,0x31a04a015006802080dc05e024), (27,0x2e8155023c0bb04d822c10c08402080dc05e004), (34,0x155023005f01d80e004001f00d8064028011), (78,0xcb863409602e815c0ac0360104078024), (120,0x38185c01fc0f003601a008202f), (146,0x10007903c41d80e4067832418a0b0), (148,0x6362e884a016c0a803400c005e024), (150,0x38814002080f0060020), (179,0x1c0838a0ce06601840be01f), (219,0x1c0c38a10006f03241820be04901f80f0070), (220,0x1dac2000f907903501920b804e82480fc07c), (225,0x2aa03c81c80de06a034019e0c5057824810804e), (231,0x2f008003c81cc0d0041), (247,0x25c03e01800bc04600e), (248,0x7f83c81be0dd06c835013c092), (251,0x1c506e83341900b00540280130091), (252,0x3fc1fa0f907803b019c0c104f0248122041), (256,0x10007f83e41e40e10668280124091), (259,0xff079039019c0c105402481220840388138082031), (274,0xff07903901820af0548248122084), (286,0x3fc1f20cd06082b415209204881c4082030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2110139c198404e70b0b0139c30bc1cc9025d8382809761d4a085c812dc088404b7020f012dc09a404b70265012dc2cfc04b70777012dc0b7c04b702e3012dc0fa404b7042d012dc10ac04b702f3012dc1c7404b70725012dc3cdc04b70801012dc0f3404b70689012dc3a8404b7022b012dc096c04bb0cf7012ec1c1404bb085d012ec0efc1bb1025b859f8096e0e3a025b82168096e0856025b81798096e0442025b81078096e04ca025b81348096e1002025b83928096e079a025b879b8096e0eee025b816f8096e1d42025b81158096e1cee025b81718096e14aa025b81038096e04b6025d813e809761c120e90812dc200404b70e65012dc0dfc1e0d022b835c823ea04430b3f0110c1c94044308010110c0f3404430e110110c0acc0443035107224083e079a020f83448083e04b6020f865f8083e04e6020f859f8083e1e6e020f84008083e0402020f82168083e0856020f81798083e14aa020f838e8083e0e4a020f81ff8083e0eee020f8107808860d2602218170808860d2a022181038088619ee02218133808860e62022186918088611760221845f80886046e0221831e8088611b20221819082372040f08010103c0a64040f0e3b0103c3824040f0e8f0103c081c0443053b0110c02940a3d020f812d8083e167e020f879b8083e0eee020f81e68083e0d12020f81778083e07ee020f81078088604ea02218382833d2041f025b0107c08ac041f02730107c2a14041f07610107c1d74041f07590107c1d54041f0b3f0107c3cdc041f08010107c0f34041f02010107c10b4041f042b0107c0bcc041f0a550107c1c74041f07250107c0ffc041f07770107c083c044307310110c348c044308bb0110c22fc0443025d0110c089c044302370110c0884055302a70154c13340553005f025640a9e00ca02a7803582ed2046f0731011bc380c046f0e05011bc0904046f06ab011bc0e84046f0d1d011bc316411810227879f8089e046e022781138380a041f03cd0107c1a24041f025b0107c0bbc041f02af0107c08ac041f02730107c2cfc041f0f370107c2004041f02010107c10b4041f042b0107c0bcc041f071d0107c1c94041f07770107c099c041f020f0153c24b4054f092f0153c0da4054f029f0153c09bc054f04990153c01ac09ed029f835580a7e0742029f81e680a7e0d12029f856480a7e170a029f848280a7e1c4a029f8373822c204b7022b012dc09cc04b70b3f012dc3cdc04b70801012dc0f3404b70201012dc295404b70725012dc1ddc04b7042d012dc0b5404b702dd012dc0b6c04b702d1012dc0b5c04b70291012dc0a9c04b7029f012dc096c05530cf70154c099c0553020f0154c366c0553092d0154c236c0553063b0154c28241c05025b81e68096e1002025b816e8096e0522025b81688096e05a6025b85d58096e05ae025b816d8096e167e025b82168096e0856025b81798096e0e4a025b83448096e0e0a025b842e8096e04b602a9833f80aa6076602a9875280aa6078602a987a880aa61db606aa814fc09f4053f0299014fc1984053d02a781e680a9e100202a7859f80a9e0eee02a7816e80a9e052202a7816b80a9e05b602a7816a80a9e045602a7813980a9e1e6e02a7810080a9e14aa02a7839280a9e085a02a7819080a9e063e02a7818e80a9e03f202a7849780a9e04ce02a7867b80a9e04fa02a7864780a6205230b3f0148c1c9405230e110148c0d441c89022b8139808ae167e022b879b808ae1002022b81e6808ae0402022b8392808ae0eee022b833a808ae0cfa022b811580a4604e20291813a80a4605ba0291814880a9e1c2202a781a88391205230b3f0148c10b4052306750148c19e4052307770148c3cdc0523067d0148c2004052303cd0148c0804052302730148c08ac052302710148c09d4052302d50148c0b74052302d10148c0a7c0523042b0148c0bcc05230a550148c1c74052307250148c1a24052302910153c0a64054f0cf50153c2174054f01f90153c0ecc054f0ea50153c0c7c054f03270153c1aac054f0edb0153c39040fe9029f810880a7e15e6029f86a480a7e1a2a029f832a8236a05330d43014cc1d6c0533075f014cc1e8405330b3b014cc0284053300ab029440a46167e029183bb80a461e6e0291833a80a460cfa0291840080a46079a0291810080a4604e60291811580a4604e20291813a80a4605a60291816e80a4605aa0291833c80a46085a0291821580a4605e60291852a80a460e4a0291834480a460792029181e180a46167a0291848580a4612120291842e80a4604660291813180a4619ee0291813e80a4606fe0291845a80a460f9e09ca813ec200404fb0207013ec154404fb0099028f409d6167e02758216809d6085602758179809d60e3a02758392809d61002027581e6809d60d1202758177809d61a32027581fb809d6055e0275867a809d6193a0275842e809d6076602758752809d60d560275835c83a82045706750115c1a24045702d70115c346404550273859f809ce085a02738215809ce05e60273852a809ce0e4a0273879b809ce0eee02738400809ce1c1e02738713809ce0e5e027381a2809ce1c360273816e809ce1cfe0273818d80cda0457067d0115c2004045703cd0115c080404570b3f0115c10b40457042b0115c0bcc0457071d0115c0ffc045706890115c0b5c045707310115c348c045702ef0115c22fc045702af0115c327404570cc10115c08ac11f502718133809c60cb602718137809c609ee027180358126204df005d0137c01540959026785428099e0ec2026783ae8099e0eb2026783aa8099e1d8a0267827b8099e009e04cc8131c38a404c702330131c0c8411b1025d859f80976085a025d82158097605e6025d8392809761e6e025d83bb809761002025d81e6809760d12025d8382809760d2a025d84f08097610ba025d81d9809760762025d8752809760d56025d87008097619fe025d8441809760d72025d875380976101a025d816e8097605be025d816b8097612ae01f8812dc0e5403f1) (ReplayFast.packedGroup 3 0x25b82168096e04d2025b812c8096e04b60273813e809ce0c4a02738313809ce110a02738317809ce0c6a02738494809ce11560dae812dc096404b70269012dc200404b70e0f012dc38ec04b70b3f012dc10b404b70661012dc33ec04b708ab012dc084404b70699012dc189404b70627012dc24a419b90211859f80846085a0211840080846079a02118344808460d5e0211835a80846110e0211844180846111a02118700808460dde0cec8107c2cfc041f0f370107c1ddc041f042d0107c10ac041f08010107c0f34041f06890107c1c94041f0a550107c0884041f020f0108c0fa4042302e30108c0b9c042302df0108c39dc0423025b0108c38ec0423025d0108c33d4042302070108c09f40423))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x211810780846167e0211879b808460eee02118216808461002021181e6808460d120211871d808461c1e0211814c8084604b6021181778084605a2021181e38084604e60211813e8084604220275867181a6204e706270139c18e404e70635068a4096e167e025b83bb8096e1002025b87078096e1c76025b814c8096e07ee025b81078096e1e6e) (ReplayFast.packedGroup 0 0x84607ee))))
def a5 : List (Nat × Nat) := [(259,0xff078039019c0c105f02b01240910420138082031), (263,0x1fe0f9066830412204e), (264,0x1fe0f907803bc1c80c105e024409c031), (272,0x1fe0f90788334182091), (275,0x1e40e406a032018a0c1050027c13a09b04b8250124084), (277,0x1c00df06c8350190098), (283,0x8003fc1f80f9079035017c09f04d824810c084), (302,0x4001fe0fd07c83c81de0e406683141780b8), (305,0x1b20cd06282c014009904a824812208e), (307,0x38019c09e04e0138082021), (311,0x38019c098027010404201f), (312,0x38019c09e04a8138082021), (313,0x3141820ba05702b4122085), (318,0xff078039019c0c105702a01240910420138082031), (328,0x8003fc1f20f20788334160091), (332,0x3c019c0ae0560138082031), (335,0x7f83e41e40f007203681a80c806082f81500a004d8264128092), (339,0xba409c04c0184082021)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2eb810780bae042202eb816580bae05ca02eb867a80bae07d202eb81e680bae085a02eb834480bae192e02eb831380bae0c4a02eb841f80bae19f202eb840080bae06be02eb852880bae05d202eb871380bae115602eb83f980bae129e02eb815080bae05c202eb849480bae1a4602eb85d180bae0e1602eb810d80bae00ca05788172c2cfc05cb042d0172c0f3405cb06890172c325c05cb06390172c189405cb083f0172c33e405cb08010172c1c1405cb06950172c19fc05cb02e50175c099405d70ac90175c0d7c05d70a510175c3d6405d70f630175c0ba405d70cbf0175c389405d706ef044840ba605a602e9816b826f205cb07050172c0f3405cb06890172c36b405cb022b0172c22c405cb06e70172c3a8405cb09f70172c0b4c175502cb81e680b2e0d1202cb859f80b2e042202cb867c80b2e040e02cb810780b2e1e6e02cb83bb80b2e100202cb813480b2e10c202cb817280b2e059602e9867b80ba60e0a02e9834a80ba61a6e02e984fa80ba60e660af08172c2cfc05cb042d0172c209405cb03630172c280c192d02cb813480b2e079a02cb834480b2e167e02cb810880b2e19f202cb810780b2e1e6e02cb821680b2e100202cb816580b9606c202e581ad80b961d8e02e5841f80b96192e02e583ae80b960c6a02e583ac80b9605b202e583aa80b3a05b30693016cc2c3c125d02cf816780b66041e02d9859f80b661e6e02d983bb80b66100202d985da80b66043602d9802a80b661c4e02d9816b82132059f020f0167c2cfc059f0f370167c1ddc059f08010167c013c059f005f0167c2ee4059f02d70167c389c059f04a70167c1c2c095502cb859f80b2e1e6e02cb840080b2e079a02cb834480b2e042202cb867c80b2e10c202cb813480b2e041e02cb83bb80b2e11c602cb865180b2e11aa02cb81a480b2e059602cf810d80b3e00be02cf825380b3e0e1604aa8165c1a24059703cd0165c2bc4059707050165c218405970ca90165c0d9c059703a10165c2414059708b10165c1b5c059706e70165c3a84059709010165c0b44137d021b82648086e0e1604ca8108c081c0423020f0108c2cfc04230f370108c1ddc0423042d0108c2004042303cd0108c1a2404230211010dc086c059706730165c19d40597082f0165c1a4c059706950165c33ec05970cf50165c3b1c059706990165c1d74059706af0165c1acc059707590165c37d4059707550165c0a9c059702a90165c3aec05970b110165c0af4059700550165c017c097502bd85dc80af6009e0bb48154c2be40553087d0154c341c0553005f0154c1d6c05530e590154c1d5c0ea5021b81578086e167e021b82168086e0856021b84008086e079a021b83448086e043602a9835780aa60d6602a9835a80aa61ab602a9817880aa60d6e02a9844180aa6121202a983ae80aa61c0202a983ac80aa61e6602a983aa80aa619ea02a981f480aa605de02a986fa80aa605ae02a981e480aa61b7e02a987d580aa60e16027d813e80aa600ba02a9802a812a204fb0bb9013ec01ac09e5021b81578086e04b6021b84008086e044a021b859f8086e085a021b81e68086e0d12021b841a8086e0d32021b810d809f619c6027d81c3809f619f6027d81cf809f61242027d833d809f61396027d850f809f60c52027d8322809f60602027d8673809f611da027d81308226a042302af0108c081c04230b3f0108c3cdc042307770108c10b40423042b0108c2004042303cd0108c1a24042308850108c0bdc04230211013ec086c04fb0f47013ec0b5404fb09a5013ec39bc04fb02ef013ec0fa404fb0265013ec33dc04fb022b013ec1c1404fb0f63013ec0e841bb1021b84008086e167e021b81e68086e0d12021b84368086e0746021b81698086e05de021b87458086e07d2021b81328086e04d2021b859e8086e0e0a0cf68108c2004042302af0108c2cfc0423042d0108c18e4042306890108c18bc04230a010108c380404230f370108c0ab40423042b0108c0bdc042308850108c083c042307770108c0f340423082f0108c0b6c042307f30108c22ac042308610108c39bc04230c590108c20dc1e8d020781078081e167e0207879b8081e0eee020784008081e07ee020781088081e0ce6020783488081e040e021b867d8086e0436027d8156809f6056e027d805580ad20437042d010dc200404370225010dc09d40d310207859f8081e0eee020781088081e05b6020783488081e1e6e020784008081e079a020783448081e19f20207810d8081e1c4e02068108c083c04230b3f0108c3cdc042307770108c10b4042308010108c0f34042306890108c084404fb02a9013ec33e404fb021b013ec325c04fb02bd013ec09f4059702d50165c382405970e91010340af60e5e0e88810dc0f3404370689010dc2cfc04370cf9010dc0fdc0437020f010dc3cdc04370777010dc10b404370801010dc22140437062f010dc18d4043702bb010dc389c043702df010dc1fcc0437021b046c40aee0eee02bb815b80aee015e02bb828d80aee0e1605188154c0844055303f70154c083c05530b3f0154c3cdc055307770154c10b4055308010154c1a24055302a9015dc189c05770885015dc18bc05770639015dc18d405770a01015dc3804057702ad015dc0adc057700ab015dc0ad405770949015dc09fc1a2d02b782bd80ade0e160582815ac14c4056b070b029a40ab6085602ad821680ab605ee02ad873c80ab61c4e02ad816a83d1a055303f70154c083c05530b3f0154c3cdc055307770154c10b4055308010154c08940553025b0154c0a64055302750154c1a640553072f0744409d61a86027583ad809d61ab602758683809d60eba0275859d809d6014202758055809d60f6e0a80812dc2cfc04b7042d012dc200404b703cd012dc1a2404b70661012dc33ec04b7083f012dc1a6404b7069d012dc1abc04b706b5012dc220c04b70eb1012dc377404b70e01012dc2eac04b70857012dc0b4404b70283012dc0edc04b70a0b012dc357404b70cf1012dc2d441381) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x34f807d80d3e0202034f840080d3e05ba034f816980d3e05a2034f816b80d3e19ce034f85d580d3e1f56034f870d80d3e0cfe034f813780d3e083e034f827b80d3e1772034f827c80d3e1b120b2e81a2c2cfc068b0f3701a2c1ddc068b042d01a2c10ac068b080101a2c39d4068b001301a2c09bc068b04f701a2c01ac1771031b849680c6e0d8a092e8175c0b2c05d703cd0175c1a2405d70b3f0175c084405d70cf90175c081c05d7020f0175c3cdc05d707770175c10b405d70ec70175c20fc05d70c970175c1d7405d706350175c1d6405d707550175c0b9405d70cf50175c0fa405d702eb018dc23ec063702cf018dc1a8406370693018dc23c4125d02eb859f80bae1e6e02eb810380bae0eee) (ReplayFast.packedGroup 2 0xd1606360345810680d1606ca0345859f80d16110a0345810780d161e6e034583bb80d16085a0345821580d1610020345834480d16069e0345873a80d1604de034581a280d4604760351827b80d4600d60bb881a2c2cfc068b088501a2c3cdc068b031b01a2c0814068b0e0301a2c24ec068b06c101a240d3e020a))))
def a6 : List (Nat × Nat) := [(259,0x7f83e41e00e4060824409c031), (264,0x7f83e41e00e406082a412204e), (269,0x71419c0cc064027009c01c), (301,0x1fe0f907203301820b005682a4122084), (314,0x7141e00d505702b0082031), (318,0x2e9038019009e04c0120082021), (340,0xe283801aa09c04c0180082021), (342,0x7141fe0f9079039019e0c105802a4124085), (346,0x71419c0cc06402b009c02c), (347,0x7141e00ce06603200e004e), (349,0xe283c019c0cc06402a009c031), (350,0x174813c09c04c0104042018), (357,0x7f83e41e00e4070830412204e), (359,0x2e903fc1f20e406a032018209c04c024409c021), (364,0xf207083581820a004e825012408c), (370,0xff07e83e41e00e407003641980c806082a0124091), (372,0x1fe0d606082fc12e086), (373,0xff07c83c01c80d9064030412204e), (397,0x1b60bc050027412808c), (418,0xba40ff07e03e41c00db06c83241820bc052028013a0940488138060021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20786d48081e1c36020781a58081e155e020784678081e11ba0207834c8081e1c9a020781bc8081e0d36020783798081e06720207832081cf202df003b00b7c200402df01ff00b7c384402df020f00b7c2cfc02df0f3700b7c1ddc02df042d00b7c10ac02df03cd00b7c1a2402df02e300b7c0b7c02df026100b7c096402df016f0103c36a4040f0e790103c386c040f0e270103c39d4040f0e690103c0d2c040f069b0103c1a74040f06af0103c1ad4040f06b70103c221c040f0f490103c2724040f08830103c3934040f067f0103c1bc4040f06f50103c1bcc040f0bab0103c0ce4040f08570103c1cf4040f0d5d0103c18a41381016f812c805be04d2016f816f805be05c6016f8159805be1002016f8708805be167e016f8216805be079a016f8344805be02be016f81ab805be043e016f841f805be0d32016f834d805be0d3a016f8357805be0d6a016f8443805be1e92016f83e6805be1d56016f8726805be0736016f8461805be076e016f837f805be1756016f8451805be1392067e80afc384402bf03cd00afc2abc02bf08cf00afc1a6402bf0e4d00afc1a6c02bf069d00afc1f341879003b80ff800ee0566003b8400800ee1c22003b8107800ee167e003b879b800ee0eee003b8216800ee0856003b81e6800ee0d12003b8312800ee0c4e003b8442800ee0c5e003b831c800ee0c6a003b817b800ee141a003b85f7800ee041a003b8103800ee05c6003b816f800ee04c2003b8132800ee04b2003b8713800ee1c4a003b810d800ee0456003b8120800ee0076015f82008057e0fa2015f84678057e1b5e015f87268057e06f2015f84948057e0de2015f84188057e144209d2801dc172c00770777001dc17cc00770601001dc10340077042d001dc10ac0077016f001dc15dc00770a6f001dc15e4007704f1001dc04840077015f001dc1e8400770db3001dc210400770a6d001dc2ad400770ac3001dc0e840077003b0165c376405970db90165c07b40ed1016f8206805be1e6e016f83bb805be085a016f8215805be0e16016f808d805be0b02016f8533805be0a36016f80a6805be1082016f86bd805be1586016f80b780b2e0e2602cb87db80b2e02ae02cb83b480b2e153602cb838283d8a040f020d0103c07fc040f02b30103c2cfc040f042d0103c18bc040f06390103c2fbc040f0a0d0103c10ac040f02f70103c18d4040f08850103c1894040f08010103c3844040f020f0103c3cdc040f07770103c0f34040f06890103c1fcc040f08d90103c1004040f034b0103c0f6c040f02070165c32fc05970b510165c0bbc05970e250165c3484059702b50165c086c059706770165c1a2c0597040d0165c1cc4059702110165c1aac05970f430165c102405970a210165c23fc059709bd0165c0e7c05970a510165c3804059704150165c0904059702cb0167c213c059f05790167c13dc059f0baf0167c03bc189d02cb82e580b2e0eee02cb821680b2e085602cb816580b3e09ea02cf82bb80b3e14ce02cf82af80b3e0a3602cf808e80b3e023602cf80a680b3e17ce02cf807980b3e00ee0b948165c1ddc0597070b0165c006c05970c3102be40906094e02418385812aa042303a10108c1ae41211020d859f80836085a020d80ff80836141a020d82158083605ee020d831a808360c5e020d8159808361002020d8708808361e6e020d83bb80836079a020d83448083607d2020d83f98083611b2020d81a580836040e020d85a8808361c4a020d83988099a040f06270103c1894040f02d50103c0b5c125101ff8107807fe167e01ff879b807fe0eee01ff8216807fe079a01ff8344807fe040e01ff8108807fe19f201ff8165807fe041a01ff80ff80906110a024186b1809060c6a0241831b8090615e2024183ae809060cee02418382809060eb20241867a809060eaa024181f48090614060241816780906125e0241818d823c203ff020d00ffc0b2c03ff03cd00ffc1a2403ff0b3f00ffc084403ff0cf900ffc081c03ff020f00ffc3cdc03ff077700ffc10b403ff080100ffc325c03ff034f00ffc327c03ff0e0100ffc07fc04830cf70120c1c14048306950120c2d14048309e30120c0ec4048308fd0120c0e840483030b0120c0c0c04830e710120c1bbc048306ab0120c3d8c04830ea10120c3b0c048302dd0120c0b7c048308d70120c1fdc11b901ff8107807fe167e01ff879b807fe0eee01ff8216807fe100201ff81e6807fe0d1201ff81f4807fe05d601ff852d807fe00ea01ff80ff8090604ce0241816b809060e620241871a809061b320241840c8090611760241812081aaa05d703e90175c2cfc05d70f370175c1ddc05d708010175c0f3405d703450175c09bc05d702d70175c1cc405d703510175c316405d706ab0175c0e841181026f813780bae150a02eb83b080bae0eba02eb83ac80bae0eaa02eb827b80bae00d60bb88106c0f34041b06890106c2cfc041b02110106c33e4041b02070106c3cdc041b07770106c10b4041b08010106c0bac041b08850106c0d74041b03070106c0d94041b03530106c33d4041b03e9010640d4e0d56035381e680d4e0d120353838280d4e0d2a035385a280d4e1ec6035384f380d4e1a6a0353876180d4e073e035384db80d4e1c020353873880d4e0dde035384e480d4e13ee035385d5819fa041b08010106c2cfc041b0f370106c0f34041b06890106c0844041b0cf90106c0bac041b08850106c0d3c041b035d0106c1aac041b03650106c0b2c041b07770106c0d14041b03510106c1a4c041b0271010640d4610020351816b80d460e620351871a80d46047608ba81a2c2a14068b076101a2c1d74068b075901a2c1d54068b02a701a2c1334068b005f0256408361002020d859f808361e6e020d81e6808360d12020d81088083619f2020d817580836110a020d81a780836150a020d83b0808360eba020d83ac808360eaa020d81ae808360d56020d816580836040e020d818d80836041a034584e480d16068a03518382836f2069f0e0f01a7c1cbc1d11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20d0130c098405970e350165c1fdc059707cd0165c1fd4059708d70165c230c05970bb30165c07d405d10261859f809860436026183bb8098613d60261834d80986056a02618542809860d120261846d8098611ba026181ec8098607aa0261844d809860c5202618429809861a7e026185d980986137a026186f980986043e0261812c809860e160261828c809860f06026183ad83c2a04b30581012cc146c04b30585012cc153404b30065012cc176404b301ed06234087e0ad2021f83858159a041b08010106c0f34041b06890106c1a4c041b0b510106c19fc041b02d105d54081e02de0207801d8081e03fe020781598081e1002020787088081e041e0207859f8081e1e6e020782168081e079a) (ReplayFast.packedGroup 2 0x4c302070130c05bc04c3003b0130c07fc04c302b30130c200404c30e110130c083c04c30b3f0130c3cdc04c3042d0130c0f3404c30aaf0130c1f4404c308cf0130c39b404c3083f0130c1a6404c30e4d0130c0e0c04c3069b0130c1a7404c306af0130c1acc04c306b50130c0e2404c306f10130c272404c30deb0130c3aac04c3))))
def a7 : List (Nat × Nat) := [(29,0x3fc1f20e4060824410a04e), (175,0x7f83e41e40f107203801a00ce06603141820b00508278108041), (183,0x3fc1f20e4060828412204e), (255,0x3fc1f20f0072030412204e), (259,0x3fc1f20e4067830412204e), (262,0x1fe0f907a030416c0b00520274128091), (264,0x4001fe0f907a037c1ae0b8), (271,0x71419c0cc06402e809c03a), (288,0x71419c0cc064026009c018), (300,0x1f80e0067033015c0a8027013008203b01c00b403a00c), (304,0x3fc1f20e4068030412204e), (311,0x38019c09e04c0138082021), (418,0x38019c09c04c0138082021), (423,0x1fe0f2072035019e0c9049024410804e), (425,0x1fe0fd07c83c81d00e406b03501920c10540260124084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f847d805be0cb6016f8119805be11de016f846c805be1136016f8328805be0c9a0902801dc2cfc00770777001dc00ec02df02db0103400ee167e003b879b800ee0076016f8107805be0036016f8391805be043a016f815d805be0eee016f81e6805be0e0e016f8216805be0dc6016f8215805be05ea016f8400805be0d12016f875b805be0d56016f80ff805be19ea016f81f4805be197e016e8103c2cfc040f07770103c3cdc040f003b0103c083c040f001b0103c1c8c040f021d0103c0aec040f03cd0103c1c1c040f042d0103c1b8c040f042b0103c0bd4040f08010103c1a24040f0eb70103c1aac040f01ff0103c33d4040f01050103c03ec040f00fd0103c0bac040f075b0103c1d5c040f0a7f0103c1d4c040f07370103c0e8c040f0a730103c1ce4040f06e50103c0b54040f02d10103c0b5c040f0a710103c2eac040f021f0103c3954040f067f0103c3c64040f02710103c0d8c1cb101ff834a83d6202df068900b7c0f3402df0b3f00b7c10b402df001b00b7c3adc02df042b00b7c0bd402df072300b7c1ce402df021d00b7c07fc02df08fb00b7c081c02df003b00b7c3cdc02df080100b7c1aac02df073700b7c0e8c02df042100b7c0be402df06d300b7c1b4402df020f00b7c1ddc02df022f00b7c05bc04c307310130c1b2c04c301f10130c1d2404cd022f8132808be1c12022f8150808be198a022f846e808be04ce022f81178316a043b0b3f010ec083c043b001b010ec1c8c043b003b010ec0adc043b0689010ec0f34043b042d010ec1cdc043b03a3010ec3adc043b0739010ec1b94043b06df010ec10ac043b02f5010ec1b44043b0777010ec0abc043b091f010ec32dc043b01fd010ec0b54043b0cc5010ec0904043b08fb010ec2d54043b021b010ec09a4043b02b5010ec017c043b0d21010ec02ac19710207859f8081e041e0207800d8081e0e460207801d8081e056e020783448081e079a020782168081e0e6e020781d18081e0dc60207839c8081e0dca0207836f8081e0da2020783bb8081e1156020781348081e06c6020781208081e040e021d815780876123e021d865b80876043a0261816a80986198a02618444809861a420261810d80986056a0261802f8098601560cb88103c2cfc040f020f0103c006c040f07230103c1a24040f042d0103c0f34040f07390103c00ec040f08ab0103c0d8c040f02410103c0dd4040f02eb0103c1d6c040f07570103c1d4c040f06e30103c1c1c040f0f370103c1ddc040f02bb0103c081c04c30b5500ff4081e079a0207816d8081e05ae020784958081e1caa0207802a833d203ff0b3f00ffc083c03ff001b00ffc1c8c03ff003b00ffc0aec03ff068900ffc10b403ff03cd00ffc1ce403ff036300ffc090403ff0f3700ffc200403ff042b00ffc0bd403ff086100ffc3adc03ff06ab00ffc1cdc03ff03a300ffc108403ff06d300ffc1b4403ff077700ffc05bc03ff09a500ffc331403ff069500ffc086c03ff005f067a405be056a016f83f4805be0eee016f8175805be0eb6016f8539805be0bd6016f849a805be199e016f8666805be1186016f8211805be0772016f810f805be1a3e016f82ee805be1ae2016f80748038200770b3f001dc1ddc00770689001dc0f340077042d001dc006c00770737001dc0e8c0077020f001dc1c8c007702eb001dc1d6c00770a73001dc17ac00770757001dc1084007706e3001dc3adc00770739001dc1b94007706df001dc10ac007702f5001dc1b4400770801001dc0acc00770d73001dc239c00770359001dc1064007703c7001dc3d34007708fb001dc32dc00770ccf001dc368400770a71001dc333400770265001dc29fc007702cf001dc32fc0077021f001dc347c00770d71001dc03441071001b81078006e167e001b83bb8006e085a001b84008006e079a001b83448006e03fe001b801d8006e02de001b81038006e04c2001b81ab8006e107e001b834c8006e0d5e001b835a8006e110e001b87a48006e1d56001b84848006e0826001b84f58006e0842001b81678006e1756001b810f8006e0036034b834880d2e197e034b833f80d2e07fa034b816a80d2e07d6034b817580d2e0eb6034b83ab80d2e14e6034b86d080d2e14e2034b866680d2e14fe034b860880d2e019a0d708175c2a1405d7075f0175c1e0c05d7070b053440b8e0bf202e382c080b8e09ea02e3828d80b8e0b0a02e382af80b8e0a9a02e380f683c6200370b3f000dc083c00370207000dc07fc00370261000dc0d5c0037016f000dc0b3c0037021f000dc20040037042d000dc00ec00370699000dc1abc003703cd000dc1ad400370eab000dc2eac00370689000dc242400370421000dc221c00370e4d000dc104c00370883000dc3d240037069d000dc1a6c0037083f000dc0d64003702b3000dc384400370f37000dc1ddc003709c9000dc08340037021b000dc19fc003702db000dc1a54003702e3000dc38d4003702eb000dc357c00370339000dc380c0037001b01a5c2ecc069708bd01a5c214c0697064d046c4006e0eee001b86818006e056a001b81f08006e1372001b84648006e07aa001b800d80d2e0a36034b82af80d2e0a9a034b82ec80d2e0bba034b803782e5a00370a85000dc1c2c0037001b01a5c14640697078301a5c1d6c1e150339831480ce61136033984e380ce611b20339831e822f205d70cc90175c1ca405d708bd0175c191c13a502e3810d80b8e0d3a02e3834d80b8e1e6e02e383bb80b8e04ce02e383e680b8e118602e3821180b8e0dfe02e3817180bae1c12082c8171c0ad405c7021f0171c1ddc05c70d030171c357c05c702e30175c1c2c05d7001b0175c15e405d704f10175c15f405d701ed065d40b8e0b0202e382c280b8e0abe02e382a680b8e03da0c868167c1a24059f068b0167c0b441a3102cb83bb80b2e1a0602cb815a80b2e0fd202cb810f80b2e059602cf838580b3e09ea02cf853480b3e0a3602cf801c80b3e0ebe0dc48165c2a14059705190165c1e0c059704f10165c00e41b89) (ReplayFast.packedGroup 3 0x233833f808ce139e023385d5808ce10ae0233811f808ce077202c48117c3584045f075d0117c1d64045f07550117c3b14045f0af90117c3bfc045f075b0117c1d5c045f07530117c3954045f004f07294087604ca021d8134823ea040f0b550103c32fc040f0265047d405be1002016f859f805be085a016f8215805be05ea016f8397805be05f2016f870d805be079a016f8383805be0dc6016f8344805be1d6e016f8355805be03fe016f839b805be0746016f839c805be0dca016f8391805be0da6016f816a805be05ba016f816f805be05a2016f81e3805be0782016f85d5805be0cfe016f8103805be02de021d87ce808761142021d832782732040f08010103c2c44040f03490103c1b0c1929))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75900b7c1d5402df073700b7c0e8c02df02f900b7c05bc040b02070102c0bbc040b03f70102c0a84040b0cf50102c081404670b110119c3ae4046703630119c391c046702bd0119c01540467005f042640816085a020583728081608560205817c8081605ea02058391808160da60205847d808161e7a02058117808160cb60205818d80816040a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x42d00b7c10ac02df02f500b7c1a2402df03cd00b7c1ce402df0eb700b7c087402df06e300b7c36a402df070700b7c200402df06ab00b7c07fc02df0d6100b7c1d7402df) (ReplayFast.packedGroup 0 0x2df0b3f00b7c1c8c02df))))))
def a8 : List (Nat × Nat) := [(13,0x1fe0f9072030412204e), (29,0x1fe0f9067030412204e), (183,0x1fe0f9072833c1980c105e0248122041), (255,0x4001fe0fd07a03b01b60c1), (259,0x2000d906b03501900c105f02e015a091), (270,0x3641ac0d40640304142091), (279,0x7141ca0e004f0270082021), (357,0x38a0ce06603201740b605702b015009e02700f803a00e), (359,0x3fc1f20f106082ec140091), (369,0x3f01c00ce06602d815c0a804f013809804101f00ec060019), (373,0xcba1c5067033019004e), (412,0xda06602f81740b0056028013e09c048823810e084)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b010d400960eee00258175800960eb60025853980096043e00258075800960bf2002581fb800960bd6002583ab800960556002581518009605620025815a800961a3e0025853880096199a0025853f800960bb2002586b880096019a002580678009601a2002585e880096130a0025801282122007703cd001dc1c1c0077042d001dc1b8c00770f37001dc10ac007702f5001dc1ddc00770b49001dc1a2400770eb7001dc1aac007701ff001dc1cdc007703a3001dc1ce400770407001dc35840077075d001dc1b94007702f9001dc1b7c00770723001dc1c940077001b001dc1cbc0077003b0102c0814041f03630107c083c046b03f7011ac0b74046b085b011ac3cf4046b02350134c2eac04d3067f0134c0f7c04d3065b0134c37f404d3022f0134c33dc04d303970134c286c04d30f090134c0aac04d308e50134c230c04d30d4f0134c100404d304230134c010404d30e9d0134c35e404d308410134c2be404d30ac30134c1da404d301ed0134c099404d30a970134c1ee404d308670134c284404d307530134c2a0404d305f10134c394c04d300150134c1764188d02658215809960bd60265808380996022e026580bf80996132202658669809961b020a6c8130c29cc04c30b0305c34010614ea00418427801060f5a004186bc801060eae00418538801061082004183a980106150200418561801061cce0041872a801061ca60041800a801060ed200418011801061b760041802082662046b042d011ac10ac046b02f9011ac0bd4046b0b49011ac0b74046b0f3d011ac0fdc046b0689011ac0f34046b0739011ac0d8c046b072f011ac1c1c046b06e3011ac3adc046b06ab011ac07fc046b0725011ac215c046b03b9011ac230c046b0399011ac0e5c046b0e81011ac08bc046b065b011ac0c6c046b023f011ac0b14046b0289011ac193c112d020f81028083e0076020f81e68083e0e0e020f82168083e0dc6020f879b8083e0856020f817a8083e0eee020f85a48083e0d12020f875b8083e0d56020f80ff8083e0e6e020f81d18083e0e72020f83728083e05f2020f836f8083e0e4a020f83688083e0036020f87248083e041e0235811a8098605de026184328098607d2026181188098619ee0261833f809860466026185d5809861f3a026184508098605020826811ac1b44046b042d011ac1b7c046b06e5011ac1a24046b03cd011ac1ce4046b0737011ac0e8c046b003b011ac0814046b020f011ac006c046b0723011ac0d8c046b0725011ac1ddc046b0b49011ac10ac046b02f9011ac0bd4046b0e49011ac229c046b0f37011ac1cbc046b0707011ac1b8c046b0eb7011ac1aac046b01ff011ac1b4c046b02d5011ac0b44046b02d7011ac0f1c046b0bab011ac33ac046b067f011ac0c4c046b065b011ac2734046b0827011ac08bc046b08a3011ac08cc19ed020f81e68083e0d12020f848f8083e196e020f811a8083e05aa02ee8102c00ec040b0f370102c1ddc040b0b490102c10b4040b042b0102c0bd4040b072f0102c3584040b075d0102c1d64040b07550102c0f34040b07070102c1b8c040b06890102c3adc040b06ab0102c07fc040b07370102c0e8c040b07390102c1b94040b02f90102c1b7c040b07230102c006c040b08fb0102c2f5c040b020f0102c05bc040b091f01024083e0eee020f85a48083e1e6e020f83448083e07ee020f816e8083e10b6020f867a8083e03fa020f87178083e1c5a020f874a8083e136e020f85d5819fa040b06890102c0f34040b042d0102c3adc040b042b0102c0bd4040b07230102c1ce4040b08fb0102c3584040b075d0102c1d64040b07550102c1b8c040b06e50102c0be4040b07250102c1b4c040b0c230102c07f4040b0cb90102c08cc040b0f9d0102c2284040b064f0102c209c040b0b4f0102c0b54040b02d104e6407f61ade01fd85de807f600ce0bb8801dc3cdc00770777001dc2d240077042d001dc10ac007702f5001dc1cbc00770d61001dc1d7400770759001dc1d54007703cd001dc1c1c007706e3001dc1a2400770eb7001dc1aac007701ff001dc1cdc007703a3001dc108400770739001dc1b94007702f9001dc1b7c00770723001dc1c940077001b001dc19d4007703fb001dc1a440077068b001dc20bc00770693001dc0b84007702db001dc39240077003b00fec23ec03fb016f00fec247c03fb023300fec33d403fb00fb00fec041403fb0d6f00fec3eb403fb0e2d00fec30dc03fb0e4700fec22fc03fb03e300fec1b3c03fb093300fec0f8403fb08c300fec100403fb041900fec0e6403fb0ded00fec1edc03fb075700fec1ee403fb075b00fec1eb403fb0c0900fec35e403fb05dd00fec069403fb00e900fec2cec03fb097100fec037c03fb00e300fec186c03fb008300fec3e8414d5016f845c805be142608ca801dc1ddc00770b49001dc0f340077042d001dc10ac007702f9001dc1b7c007702f5001dc0b8400770e49001dc0b6c00770693001dc20bc00770691001dc3cdc0077072f001dc1c1c007706e3001dc1a2400770eb7001dc1aac007701ff001dc1cdc007703a3001dc1ce4007706e5001dc1c8c00770725001dc1b440077001b001dc0d8c00770f3d001dc229c0077022f001dc33dc00770233001dc284c00770cb7001dc1cf400770e0b001dc0e640669001b81e68006e0d12001b859f8006e1002001b82158006e085a001b83bb8006e1e6e001b81078006e0036003b8368800ee0e46003b8383800ee05ea003b836f800ee05f2003b8372800ee0e72003b875b800ee0dc6003b8355800ee03fe003b801d805be1b52016f870d805be0e5e016f810e805be02de01fd8348807f60d2601fd8170807f605b601fd8102807f611f601fd879e807f6045e01fd867b807f6046601fd80fe8247a04670d610119c1d74046707590119c373404670b350119c1d5c04670b3b0119c3bfc0eb501f5846e807d6067601f580fa81cf2040b0b3f0102c3cdc040b0b110102c0d24040b06c30102c2374040b033b0102c19040e79) (ReplayFast.packedGroup 3 0x21b0122c0054048b01970122c0304048b03f90122c32f4048b02c70122c0914139d019782ec8065e0fd2019780668065e019e019786078065e12fe019782bb8065e032e057c811ac08fc046b02c7011ac0b14046b066d011ac273c046b064f018d4083e0772020f842b8083e1f52020f81758083e0eb6020f83ab8083e0ea6020f879b8083e0eee020f802c8083e00ce020f80308083e1caa020f86a88083e1cb2020f810d8083e1b1e020f84618083e0cb6020f818d8083e051e020f81448083e0c9e09ce8102c1ddc040b02e10102c0fdc040b02eb0102c1d6c040b07570102c1d4c040b0b490102c3cdc040b06890102c2eac040b067f0102c0094040b0cf50102c019c040b00610102c3964040b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa730102c17ac040b07070102c1b8c040b0f370102c10ac040b02f50102c2d24040b0eb70102c1aac040b01ff0102c1084040b06e50102c1b4c040b03f70102c3ea4040b02dd0102c0b84040b02050107c215c041f03b90107c083c046b0cf7011ac3d3c046b02ab011ac0ac4046b0a71011ac3334046b0ccf011ac0ad4046b0a7f011ac08d4048b) (ReplayFast.packedGroup 1 0x102c006c040b07250102c1c8c040b003b0102c0bac040b075b0102c1d5c040b07530102c399c040b07770102c1a24040b03cd0102c10b4040b07370102c0e8c040b))))
def a9 : List (Nat × Nat) := [(13,0xff07c830412204e), (18,0xe283c419c0cc06403041740b605881d809c011), (29,0x7141fe0f9072833c18204e), (32,0x65e0e283f01c00cc06402e815c0ac04f027012005002080e8040014), (183,0xe806402e01600a404c0240112084), (203,0x9b83f019c0cc064013806e03001780b405200c), (250,0xe606f03581a00cf06503201600a004c824411c04e), (254,0xba409e04c0240082021), (258,0x7141fe0f9072830416204e), (281,0x7141e00e505602a0082031), (304,0x18d01740b605702b010007a02080ec060020), (306,0x1ac438a0d606a02000c2058028010407c03c01d80dc060020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2af0150c0edc054102af817580abe0eb602af853980abe175602af810f80abe0cfe02af86b880abe07d602af806683042054302eb0150c1d6c05430a730150c1ddc0543009f0150c215c054302a10157c0b24055f066b0157c0fe4055f00c10157c0334055f0bd90157c0ad4055f02ab043740a860eee02a1830080a8607e202a1814180a86056a02a1800a82e22004b07770012c2d24004b003b0012c3844004b042d0012c3cdc004b001b0012c0bac004b075b0012c1d5c004b07530012c399c004b0a710012c027c004b02350012c086c004b00610012c0a24004b06010012c20fc004b03cd0012c1a24004b06990012c3a14004b0ea10012c189c004b06390012c18d4004b08a90012c1cc4004b09dd0012c0a84004b0a210012c29cc004b05eb0012c0094055f067f0157c2eac055f08570157c0b14055f03f10157c1bd4055f02830157c2394055f0a1b0157c0ad4055f04130157c29fc055f0ccd0157c00541711002583bb8009616920025801d800961c22002581e68009600360025879b8009605d6002583ad800960eae002583a9800961cce0025853880096013e0025811a80096085a0025810d8009600c200258144800960d320025831c800960c6a00258750800960e62002581508009611fe00258210800961442002583138009613ba0025874280096115200258344800960cde00258147800960752002587038009611ca0025801280abe1e8202cc8150c0bac0543075b0150c1d5c054307530150c399c054307770150c29c40543009f0150c108c054303b70150c1bfc054306f10150c087c0543089f074e40a3e0d72028f81d580a3e1e8608fe8144c20fc051303cd0144c1a2405130e010144c0e7c051302690144c1abc051306990144c18e4051302890147c33dc051f0e110147c3934051f090b0147c19dc051f028f0150c3a84054308ff0150c1ae41e85028f831380a3e05ba028f816880a3e11ce028f84e680a3e129208a48144c0e7c051303cd0144c1a24051307050144c1a5405130f7b0144c19fc051306e70144c0914051308c50144c27dc051302d305d5409160d720f62811ac10b4046b083f011ac2d24046b042b011ac0f34046b0689011ac1a4c046b0205011ac08d4048b0fa90122c0a04048b06990122c0914051306350144c38040513092f0144c0c6c0513039f0144c1aac051302890147c23c4051f07050147c3dec051f02110147c1b9c11890289839980a261d0a0289837383c1a048b0289012240a060d260281821680a0608560281834480a0605ee028186ba80a06054a02818155833e2048b083f0122c1a64048b06350122c24bc048b031b0122c1aac048b08f10122c0e84048b08610122c3164118102358349808d6079a02358344808d605de023585a7808d607d202358129808d611520235811a809160d320245812280a060502028f870080a3e0512028f867b80a3e11e2028f8360830f2051307050144c0ec405130ec30144c23f4051306ab0144c1bbc05130211075040a06079a0281834480a060d260281817780a0607d2028185a780a0610ca028181cf80a0604d20281810780a0604560281835080a06118a0281846080a061d4a08f08122c0f34048b06890122c1a4c048b02ef0122c0fa4048b0b4f0122c2194048b09550122c091405030e010140c0e7c050302690140c08ac050308c50140c384405030ea3067a409a6073e026981e6809a60d1202698783809a61bb2026981bc833da048b03cd0122c1a24048b02ef0122c0fa4048b023f0122c33dc048b0e110122c2344048b0c3d0122c1bc4048b06cb0122c23fc048b03a10355408fe0e0a0f32811ac0fa4046b03cd011ac1a24046b06af011ac1acc046b06b5011ac0bdc046b0883011ac057c046b0e01011ac3ccc19e90205834980816085a0205841f8081605be020581688081605ae020580cb808160d320205834e808160d66020586ba80816141e0205849780816041207ca80cbc189c032f063500cbc254c032f031b03e5400ee085a003b8215800ee0036003b81e6800ee0d12003b8369800ee0e4a003b8391800ee05ea003b817c800ee0dca003b839c800ee1d6e003b8371800ee0076019781028065e032e0235815a808d60d22023587ce808d6114202358327808d6104e02358107808d605aa0235816882732032f020500cbc006c032f072500cbc1c8c032f003b00cbc0bac032f075b00cbc1d5c032f075300cbc399c032f03cd00cbc1c1c032f042d00cbc1b8c032f0f3700cbc10ac032f02f500cbc1ddc032f0b4900cbc1a24032f0eb700cbc1aac032f01ff00cbc1cdc032f03a300cbc1ce4032f06df00cbc02a4032f0197011ac0b54046b020f011ac086c046b0061011ac33dc046b0f4d04734083e10ca020f85a7823ea032f077700cbc006c032f072500cbc1c8c032f003b00cbc0bac032f075b00cbc1d5c032f075300cbc399c032f00a900cbc0814032f068900cbc0f34032f042d00cbc1cdc032f03a300cbc29cc032f05eb00cbc1c1c032f06e300cbc3cdc032f042b00cbc0bd4032f0b4900cbc3adc032f06ab00cbc07fc032f042100cbc1b94032f06df00cbc1b44032f0cb700cbc29c4032f0ccd00cbc333c032f0a7f00cbc1764032f020f00cbc086c032f023500cbc0334032f0197011fc303c047f001902bb408d60d26023583ad808d614e6023586b8808d601820235853a808d607f202358168808d607720235811f80b1a041f07250107c1c8c041f003b0107c0bac041f075b0107c1d5c041f06890107c0814041f03cd0107c10b4041f07370107c0e8c041f06d10107c1b94041f06df0107c32dc041f0a7f0107c1ddc041f0ccf0107c3334041f0a710107c006c041f07530107c399c041f00a90107c29cc041f05eb0107c1c1c041f06e30107c3cdc041f042b0107c0bd4041f0b490107c3adc041f06ab0107c07fc041f04210107c1ce4041f00610107c0054041f0cf70107c065c041f0d730107c239c041f0d710107c22a4041f03770107c0f1c041f0a750107c1a2c05dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d10150c0b5c05430e550150c008c054302a10157c1a64055f06390157c18d4055f0f470157c0b2c055f038d045040a860eee02a1817580a860eb602a1853980a860bd602a1853880a860eae02a185a480a86085a02a1834480a860d5e02a1835a80a86110e02a187a480a86121202a1820980a8614fe02a1866680a86084202ae8012c10b4004b07770012c3cdc004b0b490012c00ec004b001b0012c0bac004b075b0012c1d5c004b07530012c399c004b0a710012c027c004b02350012c086c004b00610012c0a24004b083f0012c0f34004b06890012c0094054306af0150c1ad4054308870150c3d24054309090150c3aac054304130150c29fc05430ccd0150c108405430ccf0150c27ac0543) (ReplayFast.packedGroup 2 0xa861aa20ea08012c10b4004b07770012c3cdc004b0b490012c00ec004b001b0012c0bac004b075b0012c1d5c004b07530012c399c004b0a710012c027c004b02350012c086c004b00610012c0a24004b083f0012c0f34004b00250150c0ff4054302dd0150c0b4c0543))))
def a10 : List (Nat × Nat) := [(18,0x7141fe0f907883381980c806082f015c04e), (29,0x38a0ff07c839418204e), (203,0x6282f01740a004f0274128085), (258,0x38a0ff07203301900c105f8274120041), (263,0x2000d906b03501900c105f02e016009d), (282,0x1c507f83e41c80ce066032018209d0490240082030), (287,0x2000fd07c83ac1b80bc), (290,0x10007e83d01e40df06c8350178092), (308,0x7f83e41ce0d80608104060020), (320,0x38a10007c83541820b10500274128090), (324,0x1fe0f907903a81c80cc06403141820ae0490104060020), (327,0x2000ff07c83d41dc0df06c835017c092), (336,0x17402000ff07c83c81dc0e406a02f812401e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a10020c265400830ab50020c17a400830c33002040346007600d183bb80346169200d1870080346085600d18216803461e6e00d187138034605ee00d1835a803460d3600d1873c803461c1e00d181e6803460d1200d181b8803461c5a00d1846180346076e00d1837e80346175600d18199803460cfe00d1839e803460c9200d18417822fa011b042d0046c1a24011b00610046c0f34011b06b30046c0b2c011b0ec70046c1d74011b07590046c0bd4011b0cf70046c3d24011b09eb0046c2874011b0d5f0046c221c011b04270046c0344011b008d019ac1034066b07b3019ac29fc066b0a6b019ac230c066b0e55019ac1d5c066b0423019ac0edc066b0c5303d640bd6085a02f5834480bd604ea02f587a483bb2057703cd015dc10b4057706b3015dc0b2c05770689015dc221c05770413015dc2d2405770e79015dc3b1c0577075d015dc1d6405770427015dc0fc4057706ff015dc230c0577040d015dc0dc40577036f015dc0aec05eb00d1017ac09d405eb0f4907764034600c200d186af803461d8e00d183ae803460eb200d18216803460d1200d1867b803461e9200d184f580346011a00d183d98034614fe00d1853580346109600d1872a803460eae00d1800a80346004600d183ad803461af200d184208034615f200d18561803460ed200d180f68034602c200d18558803461e1e00d1809c8145a011b04130046c3b1c011b075d0046c1d64011b008d0068c1ed401a30a810068c395401a307b90068c1edc01a300230068c01bc01a308490068c344c01a300d1017ac177c0181008d8209802360c02008d8763802360eba008d85a480236085a008d878680236055e008d82ec80236011a02f5866680bd6130602f583ad80bd6001202f586bc80bd61e7602f5842080bd6164602f5842383b6205770d5f015dc180405770ec7015dc1d7405770759015dc1d540577042d015dc10ac05770689015dc399c05770867015dc2ef405770881015dc1d4c057707b5015dc013c05770df1015dc1d5c05770cf7015dc1d6c05770f49015dc35e4057707b3015dc2c7c05770b21015dc3194057705d9015dc385c057705c1015dc344c05770751065640ace007602b383bb80ace169202b3870080ace0d1202b381e680ace085a02b3801280ace1e6e02b3871380ace110e02b3820980ace085602b3817b80ace0d6a02b3834e80ace07ca02b3873c80ace1c1e02b3876380ace0eba02b383ac80ace0eaa02b3841f80ace003602b3870580ace1d1a02b3874880ace19f202b384f580ace139202b3815180ace1cfa02b3866480ace0e5202b3841680ace175602b381f680ace13a602b381f880ace0dfe02b3833f80ace0c8e02b3846180ace105e02b385d980ace117a02b3820680ace056602bb873380aee10ce02bb85de80aee177602bb83d980aee0f6a02bb807980aee005602bb805280aee0bb202bb86b380aee019a09888159c1d74056707590159c3bb4056702b3015dc1ecc05770a7f015dc29ac05770a11015dc396405770e55015dc1d5c05770015015dc1fec0f5902b3830080ace0eba02b383ac80ace055e02b383da80ace150202b3872c80ace1caa02b383ab80ace0f7202b3878980ace01e602b386b881eb2055f001505c4400960076002583bb8009616920025879b80096085a00258215800960036002581e6800960d1200258175800960eb6002583ab800960ea60025873380096004a02af816a80abe1c7602af815d80abe0d5e02af835980abe0d6a02af817b80abe110e02af844180abe1d5602af820980abe1c0202af816580abe055e02b3815180ace1e9202b3853f80ace015a02b3811a80ace043602b3803080ace05f202b385d580ace043e02b3817a80ace05660335874880cd6105a0335845480cd6056a033581f880cd6002a033582ec80cd61bee031383ab80c4e0ea60313872a80c4e1d0e0313801c82e7a05eb0777017ac0bac05eb075b017ac29cc05eb05eb017ac10b405eb083f017ac0f6c05eb02f50189c19fc06270f510189c09fc062708e90189c191413a502f9842b83d3a05eb0777017ac0bac05eb075b017ac1d5c05eb0753017ac399c05eb0061017ac29fc05eb00ad017ac1a4405eb082f017ac0ad405eb0b57017ac005405eb05d9017ac090405eb000507c340abe085602af821680abe05ee02af817580abe0eb602af83ab80abe0ea602af83bb80abe169202af879b80abe0d1202af867c80abe055e02f5874780bd600b202f587288395205970695011f40aee007602bb83bb80aee169202bb801280aee1c7602bb816a80aee003602bb817580aee0eb602bb83ab80aee0ea602bb873380aee1e6e02bb821680aee079a02bb834480aee0d3202bb873780aee1d0a02bb815080aee0c4a02bb831380aee0e6202bb845480aee00b202bb839080aee056602bb815780aee0d2a00ec8159c0a8c056708d10159c233c0567082d0159c1bd41c9902af83bb80abe056e02af8059833da01db07050076c08441ec50025800d8009605d6002583ad800960eae002583a9800961cce002582168009600760025841f800960eee002585a4800961e6e002581e6800960d120025853880096013e0025811a8009604360025803080096051200258012803b619ea00ed8382803b60d2a00ed81d8803b6047e00ed847e803b60d6600ed8377803b60dea00ed834c803b6144200ed8313803b60c7200ed833f803b6175600ed842b803b605a200ed84fb803b61aba00ed839882772004b07770012c006c004b02eb0012c1d6c004b07570012c1d4c004b0e670012c3cdc004b003b0012c29c4004b009f0012c08d4004b021b0012c0184004b06010012c10b4004b083f0012c2d24004b042b0012c0f34004b06890012c3844004b00250076c19dc01db06910076c1a2c01db082f0076c0b6c01db02b50076c347c01db021f0076c005401db00ed0157c3d2c055f00390157c0a84055f06af0157c0bdc055f08870157c3d24055f0ddb0157c3aac055f04130157c29fc055f0ccd0157c32d41711) (ReplayFast.packedGroup 3 0x8d0020c0104066b040d019ac0efc066b0333019ac1d6c066b0d1f019ac1d5c066b0a73019ac29c4066b0ccd019ac2c0c066b068b019ac29fc066b0a81019ac0b24066b0bd9019ac0fe4066b00cd006040cce085a0333834480cce00c20333867b80cce1e920333830080cce16920333821580cce1af20333842080cce15f20333856180cce0ed2033380f680cce02c20333875a80cce02fe0333838b80cce0fde0333809983cea008304030020c1a6c008307770020c1804008303e50020c3b1c008308c30020c108c008303b70020c1bf400830d1f0020c33ac00830d790020c1004008308410020c2be400830ac30020c1da4008301ed0020c058400830eb50020c04340083017f0020c07740083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb490020c00ec00830e0f0020c389c00830e010020c1084008302b30020c0aec00830e790020c357c008303cd0020c10b4008306b30020c0b2c008306890020c221c008304130020c10ac008302f70020c3b1c0083075d0020c1d640083083f0020c109c008300610020c0bd400830cf70020c3d2400830a1d0020c27ac008309c90020c03440083) (ReplayFast.packedGroup 0 0x83001b0020c1ddc00830f370020c00940083))))
def a11 : List (Nat × Nat) := [(18,0xe283fc1f20ce066032018204e), (32,0x1c507f83e41ee0e606603201820be056013803a011), (104,0xe283fc1f20e606783201820be052027c12804e), (118,0x2000ff07e83e41e40df06a02f0170092), (343,0xd003c01c00c005a02a014809803a011), (345,0xe283fc1f20e606603201820be05781d809c01d), (357,0x2000fd07c83ac1b80c1), (380,0x7141f80f906082f81760b60578104060020), (393,0x63405d02d813c04101d80c005a02a012008003a00c), (409,0x197438a0fc07c83801aa0cf06603201820be05b02b80fc05e02080c003a011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db0006c0b7c001b02d10006c0b5c001b07c10006c2eac001b008d0006c1a64001b06250006c189c001b06390006c18d4001b02ad0006c280c001b09d90006c2494001b067f0006c3eb4001b041f0006c1c14001b010d0006c0a24001b0e810006c037c001b00e90006c0034005f07b70017c29c4005f0a970017c212c005f07530017c2a04005f07ad0017c17ac005f0e550017c3964005f00150017c1764005f05dd0017c00e4005f05cb0017c1f0c12b5000d83ae800360eb2000d83aa8003607ca000d87d6800361692000d85d5800360c02000d8017800360eae000d8006807360f5a01cd83d98073614d601cd8041807361caa01cd800a8073600720f4a8017c1d74005f07590017c1d54005f03e50017c3eb4005f06010017c1d4c005f0a7f0017c2a04005f0e550017c3964005f00150017c008c005f05cb0017c0014005f002f00e6c2a74039b0a7300e6c00e40f5900e981c682282005f00050017c172c005f00230017c17c4005f006f0017c31ac005f0c730017c1004005f0a810017c0e341eed000d82f8800360c4a000d84ed8003607ca000d831380036138a000d8216800360c6a000d83178003607a6000d83ae800360eb2000d83aa800360eae000d83dc800360eb6000d83d68003600de000d86a9800360bba000d858f800361642000d83df800361c2e000d83de800360f76000d83d780036005e000d85dc800361c26000d82e580036000a000d83a7800360f1a000d8566800360f36000d83d3800360f56000d800682cca005f05dd0017c0f4c005f06010017c008c005f00390017c1e64005f0dc70017c1ec4005f00e90017c1e74005f078d0017c201c005f0d0b0017c00bc039b00cb060f403a60b9600e9801581ea201bf0601006fc1d7401bf0759006fc1d5401bf0e67006fc219c01bf0bbd006fc2eec01bf0753006fc1ecc01bf0b05006fc00ac01bf0757006fc1edc01bf075b006fc1eb401bf0d53006fc3c6401bf05dd006fc00e401bf0c1f006fc210401bf00c9006fc03a401bf0ac3006fc300c01bf00df00e6c07340ed1010d8763804360eba010d83ac8043603ba010d8733804360ea6010d83d980436013207b68046c2d24011b0e790046c0b44011b0bab0046c0b5c011b02df0046c0b6c011b02dd0046c0b54011b03e50046c3b1c011b075d0046c1d64011b07550046c10b4011b083f0046c10ac011b03cd0046c1a24011b06b30046c1ad4011b02f70046c221c011b08830046c2424011b067f0046c104c011b0e010046c0f24011b03eb0046c0b2c011b0dbf0046c0234021b0cf90086c2724021b0b570086c0e34021b0da50086c1004021b010d0159c077405670e670159c22040567009903d940776013e01dd80568212a021b0ec70086c1d74021b07590086c1d54021b03e50086c3eb4021b010d00eec1d5c03bb075300eec29fc03bb0e5500eec396403bb0a7100eec399c03bb0023063e404360806010d8300804361d8e010d83ad804360f5a010d86bc804361082010d857c804361586010d83b48043603da010d80b0804361d6a010d80868077602fe01dd80ee80ace186602b384d082ad204f70ec7013dc1d7404f70d55013dc1edc04f70a71013dc212c04f70753013dc1eb404f70e55013dc396404f705dd013dc001404f7002b013dc260c04f700cd005f40236085a008d835a802360d12008d87a4802361bba008d813d8023604ea008d8464802361f5a0e808020c3cdc008307770020c2d24008300250020c39e40083003b0020c383c0083042d0020c20fc0083001b0020c0f34008306890020c389c008306b30020c1ad4008308830020c242400830e010020c1084008302cb0020c0acc008300410046c023405770061015dc0aec06670f490199c33dc066700b30199c027c06670b3b0199c29c406670d0703ad40aee0d2202bb821680aee0d6a02bb85a480aee079a02bb834480aee19f202bb815580aee05ea02bb833580aee07d602bb815d80cce013e033380568212a057709eb015dc1a4405770d5f015dc1a24057703cd015dc10b405770887015dc104c057702bb0199c1d6c066707570199c29cc06670a710199c333406670a7f0199c3044066700cd0199c35c406670a750199c0edc06670283016440bd60cfe02f5843782eaa057703cd015dc1a2405770cf9015dc0e34057702ab015dc10b405770a1d015dc018405770691015dc1acc057702cb015dc180405770427015dc35e405770333015dc210405770af9015dc103405770ac3015dc230c05770769015dc108c057706ff015dc07b405770161015dc228c05770eb5015dc0f640577010d015dc077405770999015dc17a41329008d86af802360d12008d81e680236085a008d8443802360826008d8300802361d8e008d83ae802360eb2008d87338023610ce008d8440802360ea6008d82f5802360eae008d83ad802361af2008d8420802361586008d83b480236011a02bb867c80aee0f6602bb858280aee143a02bb804c80aee15f202bb803280aee03da02bb875a80aee022202bb808b80aee182202bb82ef80302011b06890046c3d24011b0caf0046c2cec011b03e90046c028419ed00418210801060566004181e680106085a0041801d80106004a004183bb8010616920041879b801061c4e00418359801061c0200418165801060c0200418763801060eba004183ac801060eaa0041841f80106003600418344801060082008d8733802361102008d83a9802361be2008d83ab802360eb6008d86bc80236011a02bb87a480aee1d0202bb802780aee00ca02bb85de80aee1bee0af88046c0f34011b042d0046c00ec011b07770046c2d24011b0f370046c389c011b06b30046c3804011b02cb0046c2104011b0ac30046c1da4011b001b0046c2204011b0df10046c399c011b07b50046c39e4011b08670046c1a24011b08870046c104c011b042b0046c0bdc011b07550046c33e4011b09c90046c1ecc011b0a1d0046c0344011b0bd90046c2be4011b0bbd0046c0444011b005d0046c07b41d69) (ReplayFast.packedGroup 3 0xbc08006c3cdc001b07770006c2d24001b00250006c39e4001b003b0006c383c001b0ec70006c1d74001b07590006c1d54001b042d0006c20fc001b001b0006c0f34001b06890006c0034005f06af0017c1a64005f0e270017c1cbc005f06390017c0b54005f02dd0017c0b6c005f02d10017c0b5c005f02ad0017c2eac005f010d0017c19fc005f07050017c0ebc005f03ab0017c2404005f002f0020c01840083004f05de400be079a002f8144800be1d02002f83788239a001b07770006c1804001b03e50006c3cdc001b0b490006c0094001b0e790006c3b1c001b075d0006c1d64001b07550006c10b4001b003b0006c20fc001b001b0006c1a24001b00410006c0ff4001b02d50006c0b74001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x418216801060076004183bb8010616920041879b801061c4e00418357801060d6a004184418010607d20041800d8010600b200418036801060082004f86fb8013e01a2004f843e8013e0ce6004f814080bba008303e90020c07f400830bb70020c0a0410c9002f8763800be0eba002f83ac800be0eaa002f816b800be040a002f8426800be00b2) (ReplayFast.packedGroup 0 0x4181e6801060d12))))
def a12 : List (Nat × Nat) := [(6,0xe283fc1f20cc064030409c01d), (23,0x7141fe0e406603201820bf048010404201c), (32,0x5d20e283fc1f20cf064030417c0940270084038011), (116,0x3c41d60bc05802b414808c), (134,0xe283301900ae0540240082031), (317,0x38a0d506603201740b605702a013c09803b01a007c03801800b8048011), (378,0x3d01e40f107582f01700b605802b4148094)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe270046c1acc011b06890046c1abc011b06b50046c220c011b0e010046c0b2c011b08870046c104c011b042b0046c0bdc011b002f0046c0034011b0e790046c383c011b0ec70046c1d74011b07590046c1d54011b083f0046c006c011b06930046c0234018b02ef0062c2194018b0b4f0062c094c018b00c50063c397c018f0e610063c1d4c018f07570063c1d6c018f0d790063c2104018f0af90063c2b0c018f07690063c180c018f01ed0063c031c01a30f490068c3a3401a30cf70068c2cec01a300a103db4031e0ea600c783dc8031e0d6a00c783ac8031e0f6600c780568031e000a00c78063803461abe00d1858283382018f0e0b0063c3a44018f0e930063c3d44018f0bab033f40316085600c5821680316169200c587138031605ee00c5870780316018e00c58062803461c1600d18746803461d2209c88062c0fac018b066b0062c0f34018b042d0062c2d24018b0e270062c1acc018b06890062c1abc018b06b50062c220c018b0e010062c0b2c018b09090062c1084018b08870062c104c018b042b0062c0bdc018b0e790062c20fc018b0ec70062c037c018b0cf90062c2724018b010d0062c0344018b038d0062c008c018b00c50081c3694020709e50081c284402070401075e4037e085a00df835a8037e0d1200df87a48037e1bba00df813a833da01a30d5f0068c0fac01a3066b0068c32d401a3042b0068c10b401a302f70068c272401a3010d0068c032c04f500c581f5803160cd600c585a4803161cf200c58713803160d3600c584dd80316079a00c583448031605de00c58216803160d6600c58357803160d6a00c58441803161c0200c5816580316121200c5821080316110e00c5820980316085600c5817b803161c1e00c583ae80316013e00c58011803161d0200c587a480316139200c584eb80316117200c581c6803161b4a00c5820080316019600c58068803160dfe00c584518031607b200c584b18031600fa00c580628037e006200df80948037e0f5a00df87ab8302201a308c30068c0cbc01a3032d0068c0cac01a308b70068c245c01a3028507014032e10ae00cb81db8032e050602c88063c2d24018f0e790063c389c018f0cb50063c0f34018f06890063c0bbc018f042d0063c1acc018f06af0063c1ad4018f08830063c3804018f02cb0063c2424018f04210063c221c018f04130063c10ac018f02f70063c383c018f083f0063c109c018f067f0063c0fe4018f0bab0063c39ec018f03b70063c357c018f08c30063c1034018f00c70065c2be401970bad0065c341c0197075b0065c1d5c01970a710065c1d4c019700230065c396401970f570065c3c9c019700cb005f4031e196a00c782168031e0d6a00c787638031e0eba00c785a48031e0d1200c780638034614e600d1854b803460f7200d184f2803461b8200d183ad80346013e00d18740803461e9200d1817a8034614fe00d1862880346150200d18002803461e7600d182ec8034600320f868063c357c018f06890063c10b4018f06b50063c19fc018f03f90063c32d4018f04150063c3b1c018f075d0063c037c018f01030063c0344018f07b70063c29c4018f07530063c1d6c018f0e590063c3d5c018f0d790063c02fc018f0b1f0063c2c84018f00c70087c032c021f0e190087c2d04021f0add0087c1d3c0f1900d1834480346085a00d1835a803460cfe00d181fc803461d8e00d183ae80346169200d1804f8034601a2010f87408043e0bfe010f83018043e05ea010f829b8043e0e1605328081c357c0207042d0081c1a24020701030087c07b4021f0e810087c1da4021f0f490087c2b0c021f08410087c341c021f075b0087c29c4021f0ccd0087c00c4021f00cd00604037e1abe00df865a8037e1b0e00df82018037e0d3a00df834d8037e1d8e00df83ae8037e169200df82168037e085600df82f18037e0b8600df83098037e01be010f80688043e03da010f83b48043e1586010f856a8043e1f46010f803d8043e19e6010f80658030201bf042b006fc170c01bf05d3006fc3b1c01bf075d006fc1edc01bf0a71006fc1d4c01bf075b006fc396401bf0f57006fc386401bf0d79006fc02fc01bf074f006fc2c7c01bf00cb006fc1e3415b900d186af803460d1200d1804f80346004600d1874080346020e00d187a480346021e00d1808b8034617ea00d1806080346160a0e628046c216c0501004f801d8013e004a004f83bb8013e1692004f879b8013e1c4e004f80178013e001a004f82168013e107e004f800d8013e079a004f839a8013e009e008d842d80a02009f0ec70027c1d74009f07590027c1d54009f0e670027c1d4c009f07570027c1d6c009f0d790027c2c84009f0e170027c1d44009f03cd0027c10b4009f0b490027c389c009f06b30027c1a24009f06af0027c1ad4009f08830027c3804009f02cb0027c2104009f0ac30027c1da4009f0b1f0027c1a4c009f0e790027c219c009f05eb0027c2c04009f09090027c1084009f08870027c104c009f042b0027c0bdc009f0e0f0027c20fc009f02ef0027c2194009f0b4f0027c094c009f079d0027c2be4009f0bbd0027c00ac009f01ed0027c03cc009f008d0027c19fc009f03f90027c2eac009f00bf0027c39ec009f03b70027c032c009f08810027c013c01a308c30068c170c01a3040d0068c32b417e9008d821580236085a008d817b802361692008d81f580236009e008d8705802361d1a008d874882722009f0e670027c1d4c009f07570027c1d6c009f0d790027c2104009f0ac30027c1da4009f06030027c219c009f05eb0027c3b1c009f075d0027c10b4009f06890027c2204009f00410027c0284009f010d0027c3d241ee100418344801061d0200418083801061e9200418088804a2005f000d0017c0094005f0ec70017c1d74005f07590017c1d54005f042d0017c00ec005f083f0017c1ddc005f0b490017c3cdc005f001b0017c0f34005f06890017c0fa4005f002f0020c389c008300410027c1cd4009f06930027c0a0405dd) (ReplayFast.packedGroup 3 0x41844180106121200418209801061c02004182108010605960041802780106011a00418729801061bfa004184f4801060ea6004182f5801060eae004183ad801061af20041842080106163e004185908010615860041870b801060ed2004183cf801060f1a004180628010619f20041843d80106143a004180568010610fa004180f680106008200c787058031e1d2200c7817c8031e0f6a00c783d68031e190600c780758041a008305eb0020c1d4c00830d5f0020c1edc008300410063c2c14018f0eb50063c177c018f01170060403160d1200c587a4803161d1a00c5867b80316167600c5805081eda011b004f0046c0f34011b042d0046c00ec011b00250046c1ddc011b0b490046c3cdc011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6af0027c1ad4009f02f70027c376c009f09090027c2ed4009f0f130027c1084009f002b005f40106005e00418006801061e6e004183bb80106169200418012801061cf20041801d801061c1e00418763801060eba004183ac801060eaa00418216801060856004181e6801060d1200418713801060d5e00418359801060d6a0041817b80106110e) (ReplayFast.packedGroup 0 0x9f0bc10027c10b4009f042b0027c1a24009f))))
def a13 : List (Nat × Nat) := [(23,0xe283fc1f20cc064030409c021), (32,0xe283fc1f20cc064030417c04e), (39,0xba41c508003e41aa0c806082d81500a004e025012003e01c00dc064030014809803e01c), (101,0xe283fc1d60be05e02ec1640ad), (111,0x7141f80f906a83041640ae0548250082020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b0016c2d24005b042d0016c006c005b03cd0016c00b4005f0d030017c3684005f094b0017c1d6c005f075f0017c1e84005f0b3b0017c3844005f0aaf0017c0e04005f08e70017c0e34005f03010017c3c1c1c01002d8542800b60ec2002d83ae800b60eb2002d8012800b605a2002d8169800b60eee002d816e800b605aa002d81fe800b6001a002d801d800b61692002d8216800b6079a002d8344800b6005a002f83a9800be0f66002f83ab800be0f72002f82f8800be0eb6002f83d6800be160a002f83af800be14d2002f83d0800be1082002f8561800be005e004b87088012e155e004b81c08012e11ce004b85f18012e0602004b87838012e15f2004b84828012e13c6004b84668012e1c02004b82108012e0ed2004b820f8012e071a004b86b88012e03da004b83da8012e03b60a248017c00b4005f07530017c1d5c005f075b0017c1d7c005f07a10017c2104005f0ac30017c2c8c005f0a690017c211c005f02d10017c2a14005f07610017c1eb4005f075d0017c0b54005f07b70017c0b4c005f07b90017c0094005f07590017c1ecc005f07550017c0b5c005f07770017c0b6c005f03fd0017c10b4005f042b0017c0034005f02f10017c2d24005f0f370017c006c005f03cd0017c1a24005f0b3b0017c1f74005f0dd30017c1ed4005f00430017c3a04005f002f0025c07f4009704490025c32840097005d057c4010e084e004385a28010e01da004381e38010e07820edc8020c0e3c008303b1047e400be150a002f83b0800be0eba002f83ac800be0eaa002f879b800be0eee002f8740800be03fa002f802c800be00da002f8650813da005b0a850016c1d84005b075d0016c0094005b07770016c2d24005b02d30016c0b44005b0bab0016c0b5c005b02df0016c0b6c005b02d50016c0ff4005b042d0016c10ac005b000d0016c0bc4005b08850016c00ec005b0f370016c006c005b03cd0016c1a24005b0e670016c3954005b00590016c00bc005b002d0020c33dc008307050020c2d14008304210020c0e840083039f0020c0f04008306ab0020c222c008308fd0020c36f40083040b0020c39c400830e530020c3d44008300390020c19fc008303df0020c26dc00830a270020c0d940083004b0020c0324008309e30020c0c2c008308df0020c0f840083096d0020c30241b81002d8017800b60eee002d800d800b61cce002d816b800b61caa002d802c800b6004a002d816f800b605a6002d816e800b605aa002d81fe800b6085a002d8215800b6001a002d8178800b60076002d85a4800b61e6e002d81e6800b60d12002d8708800b6155e002d81c0800b611ce002d85f1800b60802002d8182800b60602002d8783800b6082e002d8482800b613c6002d8466800b61c02002d8210800b60742002d833e800b6082a002d81c6800b61192002d872c800b605c6002d8423800b61ed2002d8090800b60082002d82ea800b6199a002d870c800b60eb6002d83a7800b60ebe002d83d0800b6163e002d857c800b614da002d8596800b60f1a002d80a1800b6005a004380b18010e0c2e0043843f8010e14520ae28020c2a14008307610020c1d74008300410021c2a5c0087052d0021c370418e9004182f9801060bf2004182ee801061ae2004186b680106019e00418789801061f2e004180f681482005f07770017c006c005f0e670017c0b5c005f0e550017c0164005f0a850017c1d84005f00250017c0b44005f02d30017c0b74005f02d50017c0ff4005f000d0017c00ec005f0b490017c3cdc005f042d0017c0f34005f048b0017c29d4005f05050017c156c005f05490017c1eb4005f05150017c15bc005f05690017c1d7c005f0e190017c17ac005f0ccd0017c1de4005f08470017c1e84005f074f0017c2104005f078d0017c00bc0083056d0020c384400830aaf0020c0e04008308e70020c1004008303010020c3c1c00830ad90020c3b2400830e010020c32240083007d0020c0e34008306150020c2f640a5d002f8420800be0fba002f809a83b22004b02d70012c0b44004b07770012c0b7c004b02d30012c0b6c004b02dd0012c0b54004b03fd0012c10b4004b042b0012c0034004b02f10012c2214004b003b0012c2d24004b0f370012c006c004b03cd0012c1a24004b0ce30012c0e1c004b0d6b0012c1084004b03a10012c0e7c004b03c70012c0f24004b0cb70012c33bc004b04070012c0d84004b03010012c0c24004b03650012c1aac004b0e010012c19e4004b03eb0012c2abc004b09210012c0fb4004b09cb0012c18a4004b06450012c225c004b0e970012c0c6c004b0a850012c099c004b02990012c1d84004b0cf70012c34d4004b023f0012c105c004b040b0012c0094005f0e670017c3954005f0e530017c3964005f06010017c172c005f002f0020c300c00830a3f0020c00540a5d002f8021800be0116002f85ea800be1836052c8012c1d74004b07590012c1d4c004b07b50012c1d5c004b07b90012c1edc004b07e90012c1eb4004b05eb0012c35c4004b00830012c033c130d000d801d800360eee000d85a4800361e6e000d8216800360036000d81e6800360d12000d876380036107e000d83ae800360eb2000d83aa80036004a000d873c80036001a002f8017801060082004f81fe8013e05aa004f816e8013e05b6004f816f8013e05a2004f816b8013e040a004f85d58013e176e004f87298013e1782004f83a98013e0eae004f83db8013e0f5a004f804f8013e0512004f8027802361966008d834c802360d66008d81658037a009f0e530027c1d4c009f07570027c1d6c009f0d790027c2c7c009f0ec70027c1d74009f07590027c1d54009f0b210027c385c009f079f0027c1e34009f07b90027c1774009f0bc10027c1edc009f00230027c027c009f05eb0027c10b4009f083f0027c1a24009f07b30027c2c14009f004f0046c1a64011b06390046c18d4011b067f0046c1c14011b0e810046c03a4011b07b50046c1764011b0d250046c3444011b0af70046c025416c1) (ReplayFast.packedGroup 3 0x9b7004ac0d94012b09e3004ac0c0c012b02ff019e402361296008d859d802360eca008d83b0802360eba008d8045802361cce008d804f80236015a05108045c1d64011707530045c1ecc0117009903db4013e120a004f84808013e06ba004f81da81aaa009707770025c2d240097003b0025c00b400970e0f0025c00340097042d0025c10ac009702f10025c3cdc0097072f0025c3a5c009702df0025c0b6c009708850025c0f34009706890025c0e84009703c10025c1aac009703110025c0cf400970ac10025c0bf400970e030025c278c009708cd0025c329c0097064b0025c194c0097067d0025c0c6c009708ef0481400be07020e488016c0094005b07770016c0b74005b02d50016c0034005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9981818026605fe0099870080266067a00998188802660dfa009983558026607420900804ac3cdc012b0777004ac2d24012b042d004ac10ac012b02f1004ac1cbc012b003b004ac383c012b0885004ac0f34012b0689004ac1c14012b0b45004ac0e84012b039f004ac1aac012b0e01004ac0c44012b0dbd004ac0104012b0f51004ac19fc012b) (ReplayFast.packedGroup 0 0x2660e5e009987078026606fa))))
def a14 : List (Nat × Nat) := [(6,0x7141fe0f9066032018204e), (18,0xe283fc1f20cc06082fc15204e), (22,0xe283fc1f20ce066030417e04e), (23,0x2000f907903c41a80cf0648314160084), (32,0x4001fe0fd07a03ac1780ad), (33,0x76b08003fc1fa0f907903501920bf05e02e015a092), (37,0x7141fe0f907b83ac1d00d0066030417e04e), (39,0x10007f83e41ec0f207703ac1d00de06a0324170092), (69,0xc6c5d105702a0082031), (70,0x1e00ae0540240082031), (74,0x7141fe0fd07c833c1920c105e02c815004e), (76,0x8003fc1f20f207483901a80cf064831412404e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf80378033e01be00cf80608033e09c600cf827a8033e019e0c18807fc1ddc01ff042b007fc154c01ff054f007fc14a401ff054d007fc07b41b9500df80378037e1df600df80608037e095600df824f8037e096600df8067833a2019304eb0064c156c019305490064c3bec094900bf842b80b12012b03cd004ac00ec012b0777004ac2d24012b0689004ac3cdc012b000d004ac10b4012b042b004ac0bc4012b0025004ac3a84012b002d004ac3804012b004b004ac0e84012b06ab004ac1b04012b02cb004ac1cc4012b0e85004ac389c012b0a85004ac1d84012b075d004ac1d64012b0755004ac006c012b0095005fc287c017f08cd005fc0e04017f030b005fc0264017f03e9005fc07f4017f0271046440256079a0095801d802560eee009585a4802560d120095879b80256001a009582168025608560095817880256004a0095875080256005a00958700802560096009581d0802560d56009583608025605960095836580256074600958398802561d0a0095871380256110a0095800d802560cee0095833d802560cfa009581d480256012a00bf805f80326019200df81fb8037e05620cf48064c1a24019302ef0064c32dc01930ae50064c247c01930e310064c231c01930e230064c192c127100bf83bb802fe007600bf8216802fe085600bf8006802fe05e200bf85a4802fe1e6e00bf8012802fe1c4e00bf8742802fe079a00bf8750802fe0e6200bf8025802fe074200bf8355802fe0d9600bf8360802fe012a00bf8344802fe005a00bf8700802fe059600bf81d1802fe003600bf804c802fe017e00c981fb803261b2a00c981c68032601a20d02805fc006c017f0777005fc00ec017f042d005fc10ac017f000d005fc0bc4017f0b49005fc3cdc017f0025005fc389c017f03cd005fc1a24017f0ea1005fc00b4017f0e01005fc012c017f03a1005fc1aac017f06c1005fc0b2c017f0e85005fc1cc4017f06cb005fc0254017f0099005fc107c017f066f005fc19dc017f0409005fc0efc017f03a3005fc1084017f0415005fc1034017f0885005fc02fc019302e70064c057c01930d950064c1004019304170064c1bd40193038d0064c0b34019300d10064c3564019300ad0064c0324003100d1837a80346106200d18416803460c8a09d28064c1ddc019305f10064c032401a30a670068c161401a3055f0068c14d401a305810068c15a401a306030068c176401a301ed0068c177401a301070068c3b4401a302650068c045c01a30a6d0068c182c181100c983bb80326019200d1829c803460a7a00d1806280346169a00d180ae803460e2e00d180ef81f6a019307770064c1fa4019300af0064c3064019300890064c3d4c019303db0064c20b4019300c70064c07b40193054f0064c008c09ed00c782a98031e004604f8800cc2a1400330761000cc1d7400330759000cc29ac0033051b000cc144c003304df000cc147400330521000cc1fa4003300190063c17ac018f00f30063c07b4018f0b770083402fe0eee00bf804a802fe0cde00bf833e802fe0cee00bf8206802fe150a00bf83b0802fe0eba00bf83ac802fe05de00bf849d802fe054600bf8155802fe1ab200bf8056802fe017e00c785358031e0a3600c782898031e0a3a00c782908031e0fd200c7800c8031e0bd600c780f68031e16ee0106805fc1ddc017f05f1005fc02fc018f0a690063c132c018f05350063c1d7c018f00150063c0964018f02c7053a402fe14fa00bf83bb802fe085a00bf8215802fe108e00bf8090802fe017e00c7807f8031e018a00c782ec8031e003200c78063803260a9e00c982ca80326159600c9827b803260ac200c980378032619d200c9801980326019e0d668063c17c4018f01ed0063c2b4c018f04d10063c154c018f05630063c13e4018f00770063c3c54018f00230063c2e4c018f04b30063c0f54119100c5829c8031603da053c805fc02bc017f0539005fc14a4017f053d005fc138c017f04c3005fc0574017f00230787402be0eee00af82f8802be085600af83f4802be1b9600af800c802be020e00af82ca802be02260ce88056c1ddc015b042b0056c11cc015b04590056c1144015b04690056c11b4015b01ed06e540266009e0cf6804ac19f4012b0677004ac0fa4012b093b01334013e009e0095805980256015e04508027c11bc009f00ad028f4012e0076004b83bb8012e1692004b83448012e079a004b879b8012e001a004b82168012e0856004b81788012e004a004b87508012e005a004b87008012e0e62004b87428012e1c4e004b85428012e0ec2004b83ae8012e0eb2004b800d8012e168a004b84a18012e11fe004b833b8012e0cf6004b833e8012e051e004b87a18012e0dfe004b83788012e120a004b835f8012e0702004b81858012e070e004b84708012e04de004b867b8012e07ee004b844e8012e1dda004b859a811ba005b039f0016c327c005b028f04a140096085a0025821580096001a00258178800960076002583bb8009616920025879b80096079a002583448009605b6002581698009605a2002585d580096004a002d80168012e1c1e004b83978012e012a004b80258013e1c02004f81cf8013e05f6004f864f8013e1202004f81808013e137e004f836680cf2009703cd0025c10b400970f370025c1ddc00970b490025c00ec0097000d0025c10ac009702f10025c00b4009700990025c006c009702d50025c0094009708850025c0b740097002f0025c0234009702db0025c0b4c009702d10025c2eac009700950025c3a04009701050025c04040097072f0025c383c009702d70025c0b7c009703fd0025c1a24009704150025c013c0097004b005fc1084017f03a1005fc1004017f0305005fc0c04017f0347005fc1aac017f08cd005fc1024017f067d005fc2324017f01fd005fc3eac017f0755005fc2a3c017f0847005fc0484017f0759005fc2a34017f0a8b005fc1d74017f0a89005fc01bc017f0761005fc35c4017f0765005fc0694017f0b3b005fc307417cd) (ReplayFast.packedGroup 3 0x3b000cc10b40033042b000cc0034003302f1000cc009400330f37000cc3a1400330e27000cc0f3400330ea1000cc1cc400330095000cc0d940033026f000cc0c0400330307000cc012c003303ab000cc1a240033002d000cc3804003303a1000cc1aac003306c1000cc0b2c003306cb000cc0efc003303a3000cc10840033040d000cc22140033001b000cc026400330aaf000cc0a8c00330a19000cc2394003303f7000cc3ea4003302e1000cc356400330f51000cc02b400330417000cc1bd4003300190057c17c4015f00bf0057c2eac015f067f0057c26dc015f080f0057c0f64015f00c90057c17e4015f00ff0057c033c015f052d0057c157c015f05630057c1584015f01ed00574033e0bba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xea1000cc1cc40033002d000cc38040033004b000cc0e84003303bf000cc1aac003306c1000cc1b1c003302cb000cc025400330307000cc0c0400330309000cc0d940033026f000cc0064015f00ad0057c2abc015f0f230057c2484015f0cf70057c224c015f02990057c2e64015f0297048b402b607ee00ad8158833d200330777000cc2d240033) (ReplayFast.packedGroup 1 0x33003b000cc10b40033042b000cc0034003302f1000cc1ddc00330b49000cc3cdc00330025000cc389c00330885000cc0f3400330689000cc3a140033))))
def a15 : List (Nat × Nat) := [(12,0x7141fe0f9077033018204e), (18,0x7141fe0f9066030417e04e), (39,0x3c019c0a80480138082031), (76,0x1f80f907803381820a80480138082020), (86,0x7e03e41820b10548248082020), (95,0x7141f40be05e02ec15409a), (98,0x7e038019c0ac040813808202c), (99,0x7e033815c09e03e013802200f), (104,0xee07683ac1cc0be05b02c015e0a8)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3230032c0db400cb06790032c228400cb0299074040156079a005583448015605de005581688015605a60055816a80156005a00558216801560856005580068015605e60055852a801560e3a0055801d801560eee005585a4801561e6e0055800d801561c1e005583978015600aa006587228019600ba006584d180196066e0065819e80196158200658701801960c960065840780196125a006581b6801960cf20065833e801961d020065867f80196011a006584e580196116a006586d38232a00bb0059002ec380c00bb07cb002ec0c34158100598187801660ca60336802ac3cdc00ab0777002ac2d2400ab042d002ac10ac00ab000d002ac0bcc00ab072f002ac00ec00ab0e0f002ac0f3400ab0689002ac0bbc00ab02d1002ac0b5400ab002d002ac295400ab071d002ac006c00ab0343002ac0c8400ab031f002ac0c7400ab0317002ac365c00ab0dd7002ac2d4c00ab0855002ac24bc00ab0e81002ac19e400ab008d002ac352400ab0aef002ac2d2c00ab0e01002ac245c00ab03c1002ac0ed400ab0909002ac1aac00ab07cb002ac1aec00ab06530406400b6085a002d8215800b6001a002d8179800b60e3a002d801d800b60eee002d85a4800b61e6e002d800d800b6079a002d8344800b607d2002d807e800b601f6002d8082800b6005a00558707801561cf20055873b801560e5e0055816a8015605ba0055816d8015605a20055816b8015600c20055802f8015600aa005982008016606860059819080166063a005986cb8016616a6005984978016607c6005980fe801660cf2005983aa801661a92005983ac80166151a00598545801661522005983ae80166151200598041801660ec20059869880166150e005982ee8016601c6005983b280166034e005984208016616460059859d801660fba0862802ac0fa400ab042d002ac10ac00ab02f3002ac295400ab0f37002ac1ddc00ab0059002ac015400bb006b002ec017400cb04350032c111c00cb042f0032c369c00cb0e150032c1d4400cb078f0032c3d1400cb086b0032c194c1c0500558733801560ea6005583ab801560eb6005581f48015614aa0055879b801560eee005582168015615f200558225801561e0a0055802a801960872006586d38019610d6006583298380a00b303e9002cc016400cb00670032c01b400cb0e5b0032c126c00cb0f450032c369c00cb086b0032c194c1c05006181a08324200bf005f0030c018400cb00590032c01b40979005f802f8019608820065802e810f200bf0d3b002fc01940895002d81f4800b6085a002d8215800b6001a002d8179800b60e3a002d801d800b60eee002d85a4800b61e6e002d800d800b6079a002d8542800b60ec2002d83ae800b60eb2002d83aa800b6005a005f82078017e1922005f84308017e1876005f85b38017e03fa005f83998017e0096005f806f8017e1782005f802f810da01bf0061006fc019c176900af843683a2a009706930025c08ec1b2d002d81f4800b60d12002d8064800b60032002d832d800b6004a002d868d83cfa004b00250016c1124005b005d02364009600b200258036813da00330a85000cc1d840033075d000cc1d6400330755000cc0064004b046d0012c01941781001980308006600da04cc8006c00ec001b07770006c2d24001b0f370006c10b4001b042b0006c006c001b03cd0006c1a24001b000d000cc2214003302f1000cc009400330e27000cc2a1400330761000cc1d7400330759000cc1d54003300190016c38ec005b0e110016c0254005b002d0025c0fa40097004b0057c0b84015f00af006fc327c01bf0e01006fc1bec01bf06f9006fc037c01ff06ef007fc1bdc01ff0923007fc03fc020300c90080c0404020709430081c368c020703a10081c0f14020706790081c196c020706ab0081c227c020708ef0081c209c0207064d04814040607d20101879b804060eee01018216804060cf60101833e80406113e01018464804061dde01018185804060c9601018104804060c9a010184828040604ce010181e2822ea01ff03e9007fc0f3401ff0689007fc218401ff0ca1007fc35a401ff08d5007fc230401ff01fd007fc0c0c01ff03a1007fc233401ff06ab007fc32a401ff067b007fc1b1401ff089f007fc22ec01ff064b04134037e0d1200df80068037e079a00df800d8037e0eee00df801d8037e085a00df82158037e05e200df85a48037e1e6e00df80128037e1c4e00df80168037e015e00df864f8037e07d200df800c8037e1c7600df85428037e0ec200df83ae8037e0eb200df83aa8037e070e00df84828037e143e00df81d08037e074600df81e28037e0cf600df833e8037e0d5600df80678037e03fa00df80648037e1a9a00df846a8037e0d8a00df81828037e002600df84e582f3a019f0203046440326150a00c983b0803260eba00c983ac803260eaa00c986bb8032608da00c98033812b2015f0a850057c1d84015f075d0057c1d64015f07550057c0d84015f03650057c35dc015f046d0057c019c0959002d83bb800b61692002d801d800b6001a002d800c800b6012a002d8708800b61c76002d8216800b60856002d8178800b61e6e002d8012800b61c4e002d800d800b61d02002d804c800b607ee002c804ac3844012b03cd004ac1a24012b0705004ac1a54012b0b45004ac3a94012b08fd004ac0e7c012b06ef004ac39c41121004b800c8012e0076004b82168012e0856004b80068012e05e2004b83bb8012e1692004b879b8012e004a004b87138012e079a004b83448012e07d2004b81778012e0cea004b833b8012e0d26004b86d18012e1286004b81a28012e078a004b81b08012e11aa004b818182332005b07770016c2d24005b003b0016c0064005b0e110016c38ec005b042d0016c10ac005b000d0016c0bc4005b0f370016c0094005b0e270016c0f34005b06890016c338c005b03870016c0e8c005b039f0016c3804005b0cb70016c33bc005b06ef0016c19cc005b02990016c34d4005b02ef0016c0fa419e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x71d0036c00ec00db07770036c2d2400db0f370036c006c00db03cd0036c1a2400db085d0036c250400db0f2f0036c24ac00db0dbd0036c108c00db03c10036c0a6400db0e010036c105c00db06ab0036c242400db090b0036c2bbc00db04070036c104c00db006b0036c1e8400db075f0036c29bc00db075b0036c29d400db0d1f0036c1d5c00db0a730036c333400db05f90036c177400db00dd0036c1d4c00db0a7f0036c039c00db0abf0733401ae1676006b857c801ae19ae006b80f9801ae0e22006b80d5801ae19a6006b84c8801ae131a006b830682a6a00cf0e1107224019600ca006781938019e064a0067810a8019e12760067814c8019e0cfa00678495833d200cb080f0032c24b400cb) (ReplayFast.packedGroup 2 0x1b607c6006d816a801b6005a006d8006801b614aa006d838e801b60eee006d85a4801b61e6e006d800d801b60cf2006d833e801b60cb6006d8123801b600da0099874080266013200dd814c8037615de0f288036c0b4400db02d30036c0b5400db002d0036c10b400db042b0036c003400db02f30036c295400db))))
def a16 : List (Nat × Nat) := [(6,0x38a0ff07c833018204e), (12,0x38019c09c0480138082021), (18,0x38019c09e0480138082021), (22,0x38a0ff07c830409c021), (37,0x6d834419a0c5060828013e09d), (42,0x7141fe0f906783041780b0050027813a04e), (44,0x7703781a00cf066826c11604e), (46,0x3b81bc0d0067833417409e04d824810804e), (47,0x4001c00c105e02e016009e04e0240082021), (48,0x2000ff07c83c81c20d40678334140092), (50,0x10007c83c019c0cd06283041780b0057028013a09a0490138082020), (51,0x10007f83e41e40f1072034019a0b0), (53,0xd620f0070035c19c0c804801b00d00580228104060020), (54,0x38a0ff07c83c01c00ce06082fc1780b004e826c12a04e), (74,0xff07e83e41e40ef07203301920c1), (87,0x7141fe0f907903901bc0d406082f816e092), (100,0x38019c0980480138082021), (103,0x3601920b80548280132094), (111,0xba409c04c0104042011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb80bf81fba013303ed004cc17c401330077004cc01bc01330b2d004cc2b4c013307a1004cc296401330603004cc07b40133075f004cc1ca40133075b004cc0f6c01330e87004cc259c0133010900834002e005a000b82168002e0856000b80068002e05e6000b838e8002e0076000b83bb8002e1692000b879b8002e0036000b81e68002e0d12000b80058026605be0099812f802661cee0099807180266013200fb871d803ee1cde00fb8206803ee045600fb806e803ee01f6010d867b8043605f2010d81348043600ce010d8072804361c02010d8200804360652010d819080436063a010d820a8043611ce010d82098043601fe010d808080436050e010d837f804361b3a010d847f804361272010d82108043607be010d8081804360242010d82f880436000a010d80878043607da010d83948043607b6010d84b380436006a010d803e80436021a013584c1804d600ee01358309804d60bb2013583f1804d6188201358628814c2024305190090c1474024305210090c1274024301ed0090c17cc1b61010f82f88043e000a010f847a8043e00fe010f80868043e020a010f82be8043e0b2a010f840d812ca021b055d0086c128c021b081b02b040416150a010583b080416020a010d87438043601d607ac8002c0024000b00050253404160c06010582f88041611ea0105867080416019a010580f6804161ae2056a8081c1124020704670081c2d640207046d0081c219c020704370081c11cc020704510081c07b40207014d0081c03cc1931010184168040611d2010183228274a01ff027f04a3403ee007600fb83bb803ee169200fb871d803ee001a00fb8216803ee003600fb81e6803ee01f600ff8027803fe00ce00ff8194803fe064200ff8473803fe1c9a00ff8052803fe04fe09468052c2a14014b07610052c1d74014b07590052c3bb4014b04590052c029408a100fb8006803ee14aa00fb838e803ee007600fb83bb803ee169200fb800d803ee01f600ff8072803fe01fa00ff8237803fe01560458807ec02cc01fb00a9029d40396079a00e580338039606520a1a804cc003401330777004cc2d2401330f37004cc10ac0133042d004cc002c013302df004cc39dc0133025f004cc0f9401330a55004cc1c740133003b004cc006c013303cd004cc1a24013300990072c039401fb00fb007ec0a6401fb0e11007ec019c01fb0329050d403ee0cc200fb857783ca201cb0a850072c1d8401cb075d0072c022c01cb0d030072c399c01cb0f550072c027c0f6d0099834480266079a00998216802661e6e009983bb8026616920099801d80266001a009982158026605e6009980058026605be0099807180266005a00998740802661c2200998033802661d42009981948026606420099818e8026614360099847380266013200e5872680396114600e5807480396050a00e585e6803960cf200e586ce824e201c707050071c278401c7085d0071c097401c700ed075340266001a0099852a802660e3a0099800d8026600160099812f802661172009983bb8026616920099879b802660856009982168026605be0099873b8026607ca009980168026605e60099801d80266079a00998740802661c2200998033802661d4200998200802660652009981158026611ce00998134802660826009987268026601ba009984eb8026601c60099804c801b201c708570071c0edc01c70c550071c23fc01c70e030071c249c01c703a10071c26ec01c707c9045b403760d1200dd843680376074600dd875880376144200dd8337803761e8600dd835f80ae201330603004cc103401330d59004cc015401330099006ec118401bb0449006ec11b401bb0465006ec10dc01bb0451006ec07b41e310099802a802660bd60099804c803760a3200dd8298803760a9600dd82b38037619260c76804cc2a1401330761004cc047c01330099006ec398c01bb0a93006ec128401bb0483006ec126401bb0cad06d540266150a009983b0802660eba009983ac80266000e0099804c803760f6600dd826f803760a3a00dd8287803761eae00dd80a68037600460c48804cc180c01330065004cc13dc013304e7004cc138c013301ed06c240196000e006582f5801960c0600658542801960ec2006583ae801960eb2006583aa8019600560065864d801961e2200658083801961c2e006580628019603da006583a8801960bb2006582a780196091a0065865683af200ab0a85002ac1d8400ab075d002ac13a400ab0867002ac157400ab04a3002ac158400ab0513002ac370418a1000b80168002e001a000b838e8002e0076000b83bb8002e1692000b82168002e0036000b81e68002e0d12000b81778002e07fa000b816a8002e05a6000b81688002e00aa000b85428002e0ec2000b83ae8002e00ca000b87088002e00ce000b82008002e0652000b81908002e063a000b818b8002e1b2e000b850d8002e11ce000b86eb8002e16a6000b842a8002e125e000b81f18002e0826000b87268002e0cf2000b81ef8002e1a92000b85a58002e1a06000b848b8002e0782000b84848002e080e000b80368002e0016009982748026610ce009982ae802660946009982b0802660a26009986e083142001707770005c180c001705eb0005c026400170f390005c13ac001705670005c1524001704650005c1454001704a50005c002c18d5009983018026602320099807280266020e009980f68026608da009982bc80266159e04ac8036c340c00db04730036c148400db05530036c14f400db05630036c15c400db00c70036c17c418ed006583bb801961692006581e6801960d12006581778019605a6006581688019617560065816a80196005a00658216801960856006580068019605e60065852a8019600760065879b80196003600658032801b600da0099804c8037619ea00dd8212803760e0a00dd812e803761b7a00dd861a803760cfe00dd835580376139200dd807683b6a0133008d004cc0a64013309ff004cc377401330215004cc0c8c10a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ed06704043e0eee010f80868043e0be2010f85428043e0ec2010f807d8043e157e010f80888043e01ce010f80758043e020e010f80f68043e09f2010f82b88043e09a2010f801c83ce2021b06030655403ae1d0e00eb807581eb201f70777007dc132401f704f1007dc159c01f7057d007dc214401f70161007dc00e401f700f3007dc07b401f70717007dc05f41e710077807d801de14de007782ae801de0af200778264801de0afa00778428801de0f420077803b8043602c2010d80f680436165a010d838b8043603be0d92807dc047401f700fb0086c1584021b007703f1403ee001200fb82f8803ee013200fb82ad803ee09d200fb82b1803ee098e00fb8077803ee03da00fb8699803ee02c2) (ReplayFast.packedGroup 2 0x77820a801de150a007783b0801de0eee00778216801de08560077803b8043e021a010f80778043e0af2010f82b08043e0ad6010f827b8043e099a010f855f8043e01d6010f801c8043e01ce0f388077c1ddc01df010d0077c043c01df055b0077c13a401df055d0077c158c01df00ef009ac0024026b))))
def a17 : List (Nat × Nat) := [(2,0x33819009802700a4022009), (5,0x38a0ff07c83801820bc058027813a04e), (42,0xe0067032016c0ae0540278130090034013806c030), (50,0x7e038019c0b605702b015009204801f40d0050027012408203e01b80c005202000f8064022004), (54,0xfc06702e816c0ae05602a013c09003e01a009c041), (59,0x7141f80ee07603ac1c00ce065032017c0ba05b02c013c09c03401780a004e01800a4040011), (76,0x7e03b819c0be05b02c013c06a03201840a004e02080dc0600290138080022008), (82,0x3381580a80480138082031), (110,0x7141fe0f9077037c1b00d406082f816e092), (113,0x10007f83f41f20f2072035019a0c505f02f0170092), (114,0x1fe0f907903c41dc0e406683041600a9), (117,0x19781740b604f010407e037), (119,0x38a0fc07703b01d60ce06503201740b604f02700d006102f014009c0300148098040011), (125,0x38a0fc07703b01d60ce065032017409e04e01840bc050027012006e020), (126,0x3c019c0ac0270104062011), (127,0x3c41d60cd06082bc15a08c), (128,0x77039817c0b605802bc1540a8), (129,0x7e038019c0c805d02d815009e04c02400d004e02080c0040010), (130,0x7003381740b604f01f40ec068027010406e0300148098040008), (134,0xfc05d027008203d), (144,0x7e038019c0c805402600bc04e02080a0028011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd47004fc2bcc013f0ac1004fc0cdc013f065507014025e01320097804f8025e01420097804b8116a013f0099004fc115c013f00ab023140266013e00998059802660152052a803fc20ec00cd000b80068002e0076000b83bb8002e1692000b82168002e0036000b81e68002e150a000b83b08002e0eba000b8005801fe1c22007f8033801fe01ca007f8194801fe0642007f8052801fe11ce007f84a3801fe1c9a007f813f801fe0116007f8733801fe013e007f83db82e020017042d0005c10ac0017000d0005c0bcc0017003b0005c1ddc00170b490005c3cdc0017001b0005c0f34001706890005c013c001700090005c0b54001700e30005c3354001700fd0005c11bc001700ab022c400260012000b82378002e014204608004c027c001300b302a84001e0016000780168001e085a000782158001e001a000781798001e14aa0007838e8001e0076000783bb8001e16920007879b8001e0036000781e68001e0d120007804c8001e07fa0007816a8001e05a6000781688001e1756000780048001e0e0a0007842e8001e04ba000780768001e1c82000781d98001e0762000781e08001e136e000783558001e1c02000784858001e1bb20007833f8001e1db60007867f8001e0826000781bc8001e080e000781f58001e1392000784a08001e06320007818e8001e067a0007802a8001e000e00658032801fe17d2007f85f88163a00cb04670032c11bc00cb013702364001e0bd6000780038019600ca007f8233801fe08de007f8236801fe087e007f821b801fe03e6007f83008326200cb0a850032c1d8400cb075d0032c1d6400cb07550032c001400cb09830032c044400cb007f0032c01f400cb0dff0032c256400cb05c10032c019401df0a950077c121401df04c50077c32b40975006583008019613f20065808380196095e006580f9812b2000f05190003c1144000f04df0003c1274000f04c10003c143c000f00070032c172c18d50009804c8002605a2000983bb8002605be000981698002605aa000981fe8002600160009801680026085a0009821580026001a000981798002614aa0009838e800260076000985a4800261e6e0009800d80026079a0009867b80026021a000987088002600ce00098072800260802000981a18002606520009819080026063a0009818b8002611ce00098209800261c9a000980048019601de006580368019601f60065848080196076a006580828019600aa006580818019600ca010f82f58043e0a32010f826f8043e0a3a010f824e8043e0982010f80f68043e029a0f1a8032c015400cb0a850032c1d8400cb075d0032c17c400cb00050032c0194021f01ed0087c041c021f0ce10087c0424021f0b050087c01bc021f09590087c394c021f001502944019600aa006582bc80196095a0065827b80196023e00648082c1a24020b0ac90082c376c020b067d0484403ee074200fb81e0803ee0d5600fb848b803ee169609028077c0f3401df09470077c0a1401df06ff0077c271401df09010077c240c01df03a10355400260eee000980168002619ee000985a48002600760009870880026079a000980068002600ce000981948002611ce000987268002608260009821680026062e000981a180026080200098072800260132000981688002605be000981698002605aa000981fe800260016000982158002605e60009852a800260e3a0009879b8002600360009834480026081a000981e480026018200098004803be00aa00ef8081803be167a00ef833d803be1a9200ef8036803be01de00fb82bc803ee095a00fb827b803ee023e00648077c1ddc01df05f10077c2a1401df07610077c1d7401df010d0077c03bc01f700f3007dc03ec020b0b050082c05341cb100098215800260eee00098060800260d1200098004804161bb60105833e82422001307770004c17c4001304150004c04340013042d0004c10ac001304070004c0d7c001300cd0004c0024020b05630082c1654020b05530082c01bc01dd000982f88002614fa000983e98002601e6000982bc8002614f6000982b0800260b22000983d2800260a9e0009808e80026023600098004804160f46010587ad8041600de010580da8041201e701ed0079c041c01e7017f04c84033608da00cd821f8033608e600cd87db8033603da00cd80bf834ca0133000b004cc00b40133042d004cc10ac0133000d004cc0bcc0133003b004cc1ddc01330b49004cc3cdc0133001b004cc0f3401330689004cc0bbc013300e3004cc231c01330cf7004cc384401330ea1004cc0264019b0a210066c0374019b06c90564402660eee009985a4802660076009981e680266085a0099821580266001a00998179802661e6e00998016802660d12009980718026619ee00998708802661d42009982068026601ca0099873b8026600160099838e80266003600998060802660be20099804c80336089200cd82338033608da00cd843380336087e00cd82398033601e600cd80b08033603da00cd83f78033602fe0d328060c1464018304df0060c1474018305210060c1304018305130060c03cc018301ed0060c0584018305eb0060c34cc0183017f03f7402660eee00998016802660d12009981e680266085a0099879b8026616920099801d80266001a009982158026605e6009980718026619ee009987088026600ce009981948026611ce0099872680266082a00998209802661d420099820680266062e0099819080266080200998072802661cee00998005802660e3a0099803b8026610ae009985e680266076e0099817c8026618aa0099848b8026611fe009986ac8026613ba009981f8802660842009981638026607f20099804c80306018200cd83018329201330a85004cc33340133075b004cc1d7c01330783004cc1e840133011d004cc002401330af9004cc2cb4013300990066c01cc0a8d00c182f880306019a00c180608043e098e010f8157814b2019b05f10066c045c019b00cd0087c041c021f09890087c17640189) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7e90039c17c400e7012b0039c042400e7007d0039c022400e7008f0039c041c00e70a350039c261c00e709690039c07b400e70073003fc186415a500718542801c60ec2007183ae801c60eb2007183aa801c6089200718218801c6089a00718233801c608da00718228801c608c20071822c801c608e60071870b801c6023e007180f6801c60be20071807a801c60fd2007182ec801c60ea200718083801c60f1e00718088801c6103a00718038828d2000f042d0003c10ac000f000d0003c0bcc000f0a550003c00ec000f07770003c2d24000f0f370003c006c000f03cd0003c001c00ff000b003fc383c00ff0e77003fc1cbc00ff02d5003fc01fc013f008d004fc025c013f0661004fc323c013f) (ReplayFast.packedGroup 2 0x15804480056002a0073803e801ce0bb20072800ac04e4002b07e9000ac0054013f0c6f004fc1794013f05d9004fc30c40a4100898266802260a3a008987868022601120f30803fc203c00ff092d003fc1b0400ff067d003fc08440d55007d8260801f61b4e007d8496801f607be01208039c04e400e7))))
def a18 : List (Nat × Nat) := [(3,0x1c507f83e41c00c105e02c013c04e), (4,0x3c019c0ae0480138082031), (5,0x1c507f83e419c0c105e02c009c031), (10,0x1f80e006703341900c506082f01500a004e026811806402f013809204101f00c005e02d015008002200e), (50,0x3c01c00ce06402400a204e), (56,0x1f80e0067032018a0ae05602a013c092048013808a041018008002000a), (63,0x10007f83e41e40df06a02f01700a004e826812408c), (75,0x1e00ae0560240082031), (76,0x1e00ae0560104062011), (96,0x3f01c00ce06402d815009e04e017809c04502080c0050020), (102,0xfc070033813809002f016009c04101f00e0060010), (121,0x1f40c205e02c014008203e01e00e0060020), (125,0x7f83e41ee0f207703b01d60de06e03501940bf05d02b8158092), (130,0x10007c83d81e40da06403041500a004c8248120084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158462800560452001583128005605860015877980056057e0015814a827520017076f0005c3cb400170b1d0005c1dcc0017068b0005c0f3400170a4f0005c3c94001703a30005c35fc001707e70005c2164001706890005c002c002b0709000ac250c002b0eab000ac242c002b0a5d000ac09e4002b08b1000ac1b9c002b06e9000ac2314002b024f015f4002e1e5a000b81d18002e079a000b83448002e0e62000b87128002e1182000b862c8002e0772000b87008002e0d56000b83768002e045202be8003c0f34000f06890003c10ac000f042d0003c1ddc000f0f370003c2d24000f003b0003c0034000f02f30003c00b4000f00150003c001c001702d70005c1cc400170e770005c389400170e6f0005c38440017000b0038c3a0400e30695012e40056005a00158216800560856001580068005605e60015801d800560eee001585a4800561e6e001581e6800560d120015800a801c600de0071867a801c60e0a0071834a801c606d6007184fa801c601c600718495801c60e660071816f8266a00df03cd0037c384400df034d0037c3a1400df02dd003340056085600158216800560eee0015879b8005616920015800680056002a006f8179801be10c2006f801d801be079a006f81fb801be0016006f81a68019a002b02f3000ac0f34002b0e77000ac0b7c00c1000b81fb8002e085a000b82158002e001a000b81798002e0076000b83bb8002e1692000b879b8002e0036000b80058005600120015816d839ba000f000d0003c00ec000f07770003c2d24000f0f370003c10b4000f042b0003c006c000f0007000ac1a44002b02e1000ac0b6c002b0e77000ac005400df00a50037c015400df00fd0037c11bc00df00ab022c401561c2200e4800ac0034002b0777000ac2d24002b0f37000ac10ac002b042d000ac001c002b02db000ac39dc002b0695000ac0b84002b0693000ac20bc002b068b000ac19dc002b0675000ac00b4002b02f3000ac2954002b071d000ac00ec002b001b000ac0f34002b0689000ac33dc002b0e11000ac019c002b00e5000ac3a84002b0401000ac0ca4002b0317000ac1034002b0073000ac0844002b08e7000ac0304002b0f43000ac104c002b0e4d000ac23fc002b0077000ac0eb4002b0ddb00814001e005a000782168001e0856000780068001e05e60007838e8001e0076000783bb8001e16920007879b8001e0036000781e68001e0d12000780038005607ee0015816e8005610b60015873b8005601c60015867b80056015a0015870880056055600158151800561d42001582068005600e6001586ac8005601120015802a800560d92001583638005611fe001581cf800561c02001581c580056122e001581f88005600e20015803e8005613a200158200800560642001586cb8005610ae0015806080056058e001582f8800560cde001586f480056080e0015806680056002a006f82a7801be0aa6006d8301803ca00ab0007002ac1ddc00ab002d002ac0fdc00ab0689002ac0f3400ab042d002ac3cdc00ab0b49002ac00ec00ab000d002ac10ac00ab02f3002ac0b7400ab00e3002ac33dc00ab02a3002ac384400ab0ea1002ac1c7400ab0073002ac356400ab040d002ac0aac00ab00ad002ac39dc00ab085b002ac295400ab001b002ac1aac00ab0405002ac0e8400ab06b9002ac084400ab0905002ac23fc00ab0105002ac107c00ab0413002ac393400ab0423002ac0edc00ab0103002ac015400db006d0037c01fc00df006f0041c152c0107054f0041c29640107011b0041c04e4010701ed0041c31841569006f8301801be00de0083828e8020e0a1a008380f68321a00df05dd0037c001400df006f0041c3384010708f50041c0314010700e70041c020c01c100898003802260eee008980168022607ee0089834480226079a00898216802261e6e008985a480226007600898006802260856008981798022605ba008980718022619ee00898151802261c2200898750802260e3a00898039802261ab20089815580226015a0089873b8022610b60089852a802260036008981f1802260d96008983558022607420089835c80226120a0089847f80226020a00898209802261c9a008981ce802260dfa008981db8022602060089802a8022600da008982f5802260c060089803f802261e720089808c8022601ce008980838022603da008982bc802260a3a0089860a8153a00ff04eb003fc159c00ff0549003fc145400ff056b003fc129400ff00230628401f60eee007d85a4801f60076007d81e6801f6085a007d8215801f6001a007d8179801f61e6e007d8003801f605ba007d8016801f607ee007d8344801f601c6007d867b801f61c22007d8750801f60546007d8155801f610b6007d852a801f60036007d8529801f600e2007d84e8801f614ae007d84e7801f610ae007d837f801f611fe007d81d0801f60d56007d8365801f60d82007d8163801f6121a007d8336801f6127608988038c0fc400e300070038c1ddc00e3002d0038c0fdc00e306890038c0f3400e3042d0038c3cdc00e30b490038c00ec00e3000d0038c10ac00e302f30038c0b7400e300e30038c33dc00e302a30038c384400e30ea10038c1c7400e300730038c356400e3040d0038c0aac00e300ad0038c39dc00e3085b0038c006c00e303d70038c193c00e306570038c01c400fb007f003ec030400fb05f1003ec005400fb054b003ec153c00fb0a59003ec131400fb0553003ec046c00fb0139003ec07b400fb0d33003ec05fc1aad00158060800560be20015800a801f60a5a007d829e801f609c6007d8062801f600de007d8301801f60046007d8083801f6022a096a8039c288400e700dd0039c1b2400e70ac90115400560fd20015800a801ce0a32007382bc801ce0992007382be801ce0be200738786801ce03da007380898041a002b0a85000ac1d84002b075d000ac1d64002b0755000ac047c002b011d000ac005400e700230039c2b3400e704870039c136c00e7078d0039c384c0e9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b8344800ee0746003b8485800ee0d16003b8796800ee1bf2003b838d800ee1c56003b8118800ee167a003b8712800ee1cde003b8460800ee0dce003b862c824d2002b03a3000ac0f34002b0689000ac1c1c002b0737000ac250c002b0eab000ac242c002b06e1000ac1b74002b071b000ac08c4002b08c7000ac0924002b024b000ac243c002b091b000ac0c541261000b83b78002e1e5a000b85938002e0ee6000b83458002e079a000b85278002e1e4a000b81d18002e1afe000b83f38002e10b2000b83b88002e0d12000b84f88002e04a6000b8005800560da200158383800561792001584a1800561d5600158485800560dc2001586fc800560e36001583988005611f6001584db800561182) (ReplayFast.packedGroup 2 0x770015001dc1a2c00770f2d001dc0e8c007703cd001dc1a2400770943001dc242c0077003b0038c19e400e302790038c22c400e306e70038c1ba400e30a210038c231400e302bf0038c0b0c00e302c10038c084400e30f430038c08b400e309b50038c20a400e306ad0038c231c00e30fa50491400ee079a))))
def a19 : List (Nat × Nat) := [(3,0x1c507f83e418204e), (5,0x3880ff07c83c818209f), (10,0x7f83e41e00e507003341820bb05b828413c090), (29,0x1fe0f907a03c81e00e006c83341820be05d82dc1640b1050827812003b), (42,0xff07c83c81e20e406683041600a9), (54,0xfa06102f01600a004101f00e0060020), (55,0x3fc1f20f207883901c20d40668304124041), (57,0x1c507f83e41e40ee070037c1a80c806082f816e092)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5387018014e1472005383328014e0c5a005382298014e08ba005384648014e0312005380ca8014e080e005383ed8014e03c60d4a8026c013400a705ad0029c016c0a05004d8527801360ee6004d8345801360fce004d83b7801360d02004d81f48013605da004d8405801360d4e004d8351801360d3e004d854c801361002004d836d801360db2004d836a801360ee2004d83b68013600fa004d827e801360f4a004d82d5801360b52004d802980136009a007f8310801fe16ea007f825b801fe09aa007f82ab801fe102e007f85ad801fe0536007f814e801fe07d6007f8401801fe0a82007f8292801fe07fe007f843a801fe1706007f87cc8322a00fb0771003ec17f400fb03e9003ec204400fb0765003ec1d8400fb075d003ec1d6400fb0755003ec1b6c00fb06d9003ec1b5400fb0773003ec1dbc00fb076d003ec016c00fb0ee5003ec018c00fb0069003ec1fc400fb04dd003ec140400fb04ff003ec122400fb04bf003ec2ee400fb0753003ec384c00fb05ef003ec188400fb0aff003ec26a400fb0b5b003ec196c00fb0757003ec1d3c00fb03eb003ec200c00fb0217003ec2b1c00fb075b003ec1e3400fb0e03003ec28e400fb075f003ec199400fb04e1003ec1d8c00fb04e5003ec31a400fb0b83003ec1fac00fb087506454006e002a001b81de8006e081a001b81e78006e07a2001b81e58006e0852001b84008006e1022001b83b98006e0d16001b83b78006e1e5a001b83f38006e0ee2001b83b68006e000e001b81f38006e1d82001b853e8006e08e2001b82ce8006e0f42001b82cf8006e0b26001b82cc8006e0bde001b83af8006e027a001b83ad8006e0eae001b83a98006e0036007d803b801f600c6007d8034801f61ca6007d87d7812c200ef0621003bc1fac00ef06db003bc1b6400ef06d5003bc318400ef003b003bc051c1ed9003b8310800ee1322003b85c7800ee03be003b80c2800ee0302003b851d8322a00370621000dc17bc003703e9000dc397c00370e5d000dc05840037014f000dc172c003707ed000dc02f415a10015840080056102200158381800560e02001583b9800560d16001583b7800560d02001583f380056149e0015842c80056000e001586bf800561e4a00158447800560e76001584608005607d2001581fb8005614fa00158238800561012001582ce800560f42001582068005604a20015812780056049a001583f58005613e200158129800560ebe001582c980056057e001581668005615860015825880056099e001583ff800560eb600158146800560e8e001583b480056029e001583ab8005614e20015850b800560562001580f48005614fe001585408005618720b7a8003c0f34000f001b0003c001c002b076f000ac293c002b07e7000ac35fc002b03a3000ac002c002b0703000ac277c002b07fd000ac223c002b08c1000ac0dcc002b0743000ac095c1011000b83b98002e0d16000b83b78002e079a000b85278002e1e4a000b87968002e0746000b86bf8002e0fce000b83b88002e0d12000b85938002e00160015801d80056002a00778510801de118a00778038801de0d9200778161801de0d7200778485801de1592007787a1801de118e0077852e801de0d5a00778358801de127200778370801de04f200778319801de051609c8800ac00ec002b0015003bc002c00ef076f003bc3cb400ef0b1d003bc2c9c00ef0773003bc1a2c00ef03cd003bc293c00ef0f25003bc0e8c00ef0d7f003bc1f9c00ef0859003bc1dc400ef0689003bc01dc00fb0707003ec2f2400fb0943003ec242c00fb06e1003ec1b7400fb0df9003ec1c6c00fb0231003ec231c00fb0b3d003ec23ec00fb0249003ec230400fb06bd003ec0b0400fb02bf003ec227c00fb02930491401de1f36007783b7801de1e5a0077858e801de164e007781d1801de10b2007783b9801de1c1e00778456801de00ee007d83e3801f60dee007d803e801fe1c02007f8384801fe0dce090a803bc383c00ef0859003bc1dcc00ef076f003bc230400ef06b9003bc1f3400ef069d003bc1b2c00ef02cd003bc1bec00ef088d003bc380400ef06eb003bc1bb400ef02bf003bc08b400ef0833003bc3abc00ef022b003bc189400ef0ef10489400ee002a003b83b7800ee1e5a003b858e800ee164e003b83b9800ee0d16003b81e6800ee149e003b8792800ee0746003b83f3800ee10b2003b8344800ee1d62003b8482800ee0e12003b8383800ee1c56003b8456800ee00760077871d801de0dce00778700801de0dee007787b5801de04ee00778594801de13aa0077831f801de11620077848a801de0c4a0077841e81a5a00770eb1001dc1c1c00770709001dc1a24007703cd001dc0e8c00770905001dc3cb400770a21001dc2314007703b7001dc3d0c00770e01001dc1afc007706e9015f400560016001583b7800561e5a0015858e80056164e001583b9800560d16001581e680056149e00158792800560746001586bf800560fce0015842c800560ee20015834480056002a003b801d801de1d6200778482801de0e120077803b801fe1442007f8462801fe076e007f87a1801fe1c02007f835f801fe0dd202be803bc19ec00ef076f003bc3cb400ef0b1d003bc0e8c00ef0859003bc1dcc00ef0e3b003bc1b9c00ef088d003bc380400ef06f7003bc1bbc00ef0f6b003bc230400ef02cd003bc09dc00ef09d5003bc1b2c00ef0923003bc18a400ef089f003bc08541381003b800a800ee13c2003b8345800ee1e5a003b81d1800ee079a003b8344800ee00760077833e801de0e1200778715801de00e20077871d801de00fa007783e3801de0d72007783e6801de00ee007f8365801fe118e007f8166801fe045a007f837d801fe057e007f83768380200fb0f2d003ec0e8c00fb08c1003ec316400fb03b9003ec380400fb06ab003ec1bb400fb06bd015f401de0f8e0077835c801de03e2007783e6801de0d9600778573801de059a007787d2801de04160077837d8273a00e307090038c0a3c1189) (ReplayFast.packedGroup 3 0x53843a8014e032a005385c18014e0fb6005386458014e03ae005380f182e3200a306db0028c1b6400a306d50028c1dcc00a3076f0028c2bfc00a309a90028c2d6c00a3065b0028c085c00a30ac70028c380c00a30a390028c18e400a306650028c18b400a308b30028c244c00a308950028c0cc41239004d8408801360eca004d83b0801360eba004d83ac801360eaa004d8400801360ee6004d8345801360ede004d8340801360fce004d83b8801360eda004d81f480136009a0051823e8014608ee005185de8014608fe0051823d801460bde005183108014600a20053802b8014e0bfa005385e08014e08760053857f8014e1352005385ad8014e0cb6005382058014e10060053810b8014e158e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b801c8016e00ae005b80e98016e03aa005b85138016e1a7a005b84ba8016e0e32005b82e78016e0b92005b82e28207200af076d002bc188400af0c4b002bc1dc400af05fd002bc17bc00af0bf9002bc28ec00af0f95002bc29e400af0f5b002bc1e8c00af01ad002bc051c0fd9005383b88014e0bfa005383108014e0ede005383b68014e0bb2) (ReplayFast.packedGroup 0 0x5b83b88016e0eda005b807c8016e02c2))))
def a20 : List (Nat × Nat) := [(3,0x7f83e418204e), (5,0x3880ff07c83c8182090), (10,0x38810007f83cc18204e), (13,0x7101fe0f306f830413e04e), (29,0x1c0c1d40e607202000fa07903881840bc05802800ec070020), (38,0x7101f80f807983c01c00c104f0248100021), (40,0x1c407e03e01e60f006f834019e0cd06482f81780b80500274132092), (41,0x7030e203a81cc0e404001f40f207102e00c005a029), (43,0x3819abc38817c06d03581a808003e81e40e407103081780b8020), (45,0x70335795503880da06b035010007d03c81c80e206102f008003e01d), (56,0x10007f83e41ec0f5077036417c092), (59,0x6af079838010007d03c81c40c205e02800ec070020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77f0015c2b0c005707eb0015c1d8c0057075f0015c1d6c005707570015c1d4c005707710015c1db4005700f90015c17f40057076f0015c1a04005700330015c00ac007f00b7001fc02e4007f0ab9001fc3964007f0ee3001fc291c007f0db7001fc2bfc007f065b001fc0654007f001d001fc0fac007f0c5f0402400ee0efe003b8561800ee0fd6003b83b1800ee0ebe003b83ad800ee027a003b83b8800ee0eda003b807c800ee0ee6003b83b7800ee18c2003b8552800ee1556003b85fd800ee161a003b82f0800ee0bce003b805c800ee003a003b8011800ee032a003b82c5800ee18be0aea801cc1dfc00730ac3001cc1fac00730763001cc1d7c0073075b001cc1d5c00730753001cc16bc0073013d001cc1dc40073076d001cc1404007300f9001cc10340073076f001cc1a0400730407001cc00e400770155001dc00fc007701cb001dc2a9400770717001dc30a4007703e1001dc00ac007704d7001dc398c00770e59001dc196c10d100398203800e60efe00398561800e60fd6003983b1800e60b5e0039809e800e6149e00398404800e60076003980b8800e602e6003980ba800e6011200398537800e6007200a180a48028602860ab88044c04fc01130145055c400e60efe00398561800e60fd6003983b1800e60ebe003983ad800e60eae003983a9800e61cb20039824a800e60a160039870c800e60e9e003983c6800e60ee2003983b6800e60a020039807c800e6149e003983b9800e6101600398404800e6081a003983b7800e6007200898531802260e32008984ba8022615720089805b8022601720089843f802261dc6008985b180226140a0a7e801cc1dfc00730ac3001cc1fac00730763001cc1d7c0073075b001cc1d5c00730753001cc16bc00730771001cc17f40073040d001cc1dcc007300390044c036c011300510044c26b40b15003b83bf800ee1586003b83f5800ee0ec6003b83af800ee0eb6003b83ab800ee0ea6003b8206800ee1d9e003b838b800ee1572003b80ae800ee02c2003b809f800ee0286003b82c5800ee00a20a6e8013c00f4004f004d0013c293c004f08090013c1034004f07710013c1db4004f05ef0013c1884004f00570013c1d8c004f075f0013c1d6c004f07570013c1d4c004f0e550013c0224004f01d30013c0754004f01df0013c078c004f0bf70013c027c004f014b0013c053c004f0a6f0013c009c0077003b0050c3dc40105002783b88009e0eda0027807c8009e0ec6002783af8009e0eb6002783ab8009e0ea6002782068009e02aa002785558009e007e002786308009e004e00a18099802861a7a00a1802882a0a013f0991004fc263c013f013d004fc0554013f0159004fc3dc4157100898310802260ee2008985fc802260ec6008983b6802260bde008982fe80226149e0089840480226081a008983b9802260ede0089807c802260076008987b8802260106008980448027e1572009f80ac8027e1632009f83f68027e131e009f806d8027e017a009f80b981c62011304930044c1d7c0113075b0044c1d5c011307530044c142401130e190044c1d3c0113078d0044c18840113076d0044c17bc0113040d0044c1dc401130bfd0044c312c011300330044c06ec011301bd0044c07140113015d0044c058401130b6b0044c3ec4011305890044c21fc01130a6f0044c2d0400a1008380a38020e02820ab8801dc1d8c0077075f001dc1d6c00770757001dc1d4c00770621001dc1db4007705ef001dc1dc4007705fd001dc293c00770809001dc10340077013d001dc2db400770a83001dc00ec010701730041c06f4010707170041c264401070c050041c05840107014f0041c014414dd003b809e800ee0ee2003b83b6800ee01f2003b83af800ee0eb6003b83ab800ee0ea6003b82fe800ee149e003b83b9800ee1016003b8404800ee081a003b820e800ee0076008380a58020e028e008380a08020e029e008385378020e1572008385d38020e00a2008380b08020e0072008385bc8020e1f1e008386dc8020e003a09aa8028c0cfc00a30e590028c1dcc00a3068b0028c1dbc00a306810028c1f9c00a30e630028c01441ca5007f83b8801fe0c42007f851d801fe0eda007f807c801fe0bfa007f83b9801fe0ede007f80d6801fe017a007f8645801fe0e32007f806d81f5a0077013d001dc1dc40077076d001dc03e400770757001dc1884007705ef001dc2004007706db001dc1b64007706d5001dc1dbc00770681001dc1f9c00770991001dc2e3c007709b3001dc00ec00ff0171003fc05e400ff0189003fc06bc00ff0ab9003fc3b5400ff0a7f003fc3b9c00ff0cdf05384015e0d4e005783518015e0d3e005786828015e027a0076801ec0134007b0a4f001ec2024007b040d001ec2044007b0765001ec1d84007b075d001ec1d64007b0755001ec2004007b06a7001ec1a8c007b041d001ec1a7c007b0773001ec1a2c007b076f001ec1a04007b07e7001ec1dc4007b076d001ec11f4007b0477001ec399c007b0b01001ec2ef4007b047f001ec11ec007b044f001ec10cc007b05ef001ec1884007b0753001ec03e4007b05fd001ec2db4007b0e17001ec1d5c007b046b001ec1d44007b075b001ec1e3c007b075f001ec1d8c007b07eb001ec01dc007b0401001ec04dc007b0783001ec016c007b0bc1001ec01fc007b025f001ec1e74007b014f001ec00ac007b007d001ec2fe4007b0057001ec29e4007b0159001ec1e8c007b0bfd001ec378c007b01af001ec06f4007b0a2d001ec1734007b09b1001ec2dac007b05c7001ec00f41039007f83f5801fe0ee2007f83b6801fe01f2007f8310801fe081a007f8353801fe0d46007f820e801fe0d3e007f8028801fe0f3a007f80a7801fe00fa007f85fc801fe00ae007f853c801fe0816007f80ac801fe0f46007f85fe801fe1bc6007f80de801fe07be007f84d8801fe07c6093a803ec1db400fb002b003ec1dc400fb00f9003ec074400fb01d5003ec078c00fb0a61003ec1c7c00fb0b5d003ec29e40f45) (ReplayFast.packedGroup 3 0x94d001dc149400770541001dc362c00770189001dc2dc418ad00398381800e60ee6003983b8800e607c6003985cd800e61f9205408015c17bc005708770015c269c0fbd0027801e8009e009a002785278009e0ee6002784058009e081a002783538009e0d460027834f8009e0ee2002783b68009e004e002b83bf800ae0a02002b82d7800ae0a16002b824a800ae1586002b807c800ae027a002b83f5800ae0ec6002b83af800ae0eb6002b83ab800ae0ea6002b870c800ae0e9e002b83c6800ae0072002b84c8800ae02e2002b80b9800ae02da002b80ba800ae02ee002b80ef800ae0056003b838c800ee16d6003b85cd800ee07b6003b8011800ee1502003b84a681f92005705010015c00ec0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76d000ec17bc003b0771000ec03e4003b0491000ec1a9c003b06a3000ec1a7c003b0a99000ec1e94003b0701000ec1b6c003b041d000ec1b64003b06d5000ec1f9c003b0773000ec1dbc003b007f000ec28ec003b002b000ec06fc003b01c1000ec00e4003b0719000ec25d4003b0871000ec0f84003b00b9000ec0f6c003b001d001dc3be40077) (ReplayFast.packedGroup 0 0xec2dd4003b0557000ec1884003b))))
def a21 : List (Nat × Nat) := [(14,0x1c40be04781e60ee070030410007d03c81c40c005e018008003e011), (19,0x3880fc07c03cc1e00ee070037c18209e04902000fa061), (21,0x5e01e60e004001e40ec07403881a80c0037), (30,0xe203f01f00f307803801be0c104f0248100010), (40,0xba01c407e03e01e60f006f833c19a0c90608248038018), (43,0xd5e0f3078038012408003e81e40c205e01d80e0040011), (62,0xd5e1c40be83681ac0d404001f40f205e02c008003e019), (65,0xe040f303c81840b4059), (68,0xe040f303081680b2049), (79,0x5801e60f004001f40c205e02c0158040011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x238011800fe11ee003f8093827ba004307530010c1db4004307710010c03dc004307030010c1a7c004307730010c1a2c0043076f0010c1a04004307e70010c216400430a450010c01ec00430c3f0010c264c004303f10010c0f6c004300230010c2b3400430021001fc0b34007f07f1001fc0f4c007f0f7d001fc08e4007f09f3001fc26dc1009003d83bf800f61586003d83f5800f60ec6003d83af800f60eb6003d83ab800f60b6e003d8353800f60d46003d834f800f61532003d836d800f60db2003d836a800f612de003d86f0800f6082e003d80ca800f6031a003d83ca800f60a86003d83c5800f60f2e003d860e800f6187e003d853f800f607e20cec801dc00d40077096f001dc25c400770de1001dc00e400770181001dc2d1c00770757001dc1fac0077075b001dc1d8c0ebd00358310800d60eda003582f7800d60ee20035807b800d60bfa0035836d800d60db20035836a800d60ee6003583b7800d6038e003580f0800d6006a003b843b800ee1476003b8645800ee0fae003b84d3800ee01b2003b805d81c520073096f001cc25c400730dd1001cc065400730413001cc29fc00730a81001cc0a941edd00358310800d60eda003583b8800d601ee003582fe800d60ee6003583b7800d6038e003580f0800d617ee003585fc800d6157200358041800d616320035806c81d12004f07e70013c006c004f082b0013c1064004f00150013c0f3c004f03d10013c0f2c004f04290013c2004004f076f0013c3cb4004f08590013c1dcc004f07710013c1db4004f00070013c11fc004f04970013c16c4004f08230013c1da4004f059f0013c16cc004f013d0013c1d3c004f05b70013c2b0c004f03990013c1e34004f07eb0013c1564004f07630013c028c004f075f0013c1d6c004f07570013c009c006b0039001ac068c006b0035001dc0fa400770063001dc01a400770de7001dc1364007704b9001dc34340077062b05ef400e60ed200398561800e60fd6003983b1800e60ebe003983ad800e60eae003982db800e60d4e00398351800e60d3e0039854c800e60db60039836c800e60daa003984b7800e612e2003986f0800e61ba200398209800e60302003983ca800e614fe003983cb800e60f16003980c7800e60a8a0039815283dba006b03e7001ac1d4c006b00a3001ac03dc006b06a7001ac1a8c006b069f001ac2a64006b0801001ac1c0c006b0701001ac1b6c006b06d9001ac1b54006b068b001ac00d400730715001cc264c0073099f001cc0fc4007300d7001cc034c007303db001cc2b3400730021001cc201c007302cd001cc27cc00730de7001cc381400730e5f001cc27ec00730a33001cc02041bf5003581f3800d601460035807b800d60bde00358340800d607da0035805c800d600f60035803c800d601760035815f800d61bbe00358111800d60f2a0035872c800d60f2e003583c5800d616e60035800f800d6159a00358403800d615d2003585a0800d61bce0035801a800e6162a0e5e8013c2004004f047f0013c16c4004f00a30013c1db4004f07710013c03dc004f04970013c208c004f074f0013c1e34004f07690013c2b0c004f013d0013c16cc004f041d0013c0134004f05030013c008c004f0027001cc011c00730093001cc067400730ac5001cc25a400730993001cc2dcc00730de1001cc02141715002780118009e0146002783b68009e0ee20027807b8009e0fd60027809e8009e0ee6002783b78009e1556002780418009e003a002784c88009e131a002780b18009e08160027855c8009e02b600278013800e6173a0039806b825a2004f07630013c1d7c004f075b0013c1d5c004f07530013c0244004f008f0013c35f4004f0b7d0013c0f641d31001d8011800760eda001d83b88007601ee001d80b68007602f2001d856283b3200370015000dc0f3c003703d1000dc0f2c00370429000dc20040037076f000dc3cb400370681000dc1f9c00370a4f000dc216400370773000dc1dc40037076d000dc001c0037040d000dc0ef40037001b000ec2024003b080b000ec0134003b003d000ec0074004f05ad0013c125c004f05b10013c208c004f07690013c140c004f05b30013c04f4004f074f0013c2b0c004f00f90013c1e34004f0027001cc05c400730173001cc05d400730177001cc05e4007301c5001cc00e400770033001dc06bc007700bd001dc3b5400770ab9001dc1c6400770b6b001dc156400770ee7001dc0354007700d7001dc21fc0077094d001dc28dc0a89003383b6800ce038a00338041800ce10e6003380bd800ce02e6003382f7800ce0ee20033807c800ce027a003382ee800ce153e00338479800ce1572003380c3800ce031200338019800ee1456003b85b5800ee0186003b82e3800ee1222003b8011800ee024609ec801cc1da400730ac3001cc1fac00730763001cc1d7c0073075b001cc1d5c007305ef001cc03e400730701001cc2a8c00730aab001cc0f84007300bd001cc02e400730023001cc0afc00730c71001cc15640073026b053f4009e0ed2002785618009e0fd6002783b18009e0ebe002783ad8009e0eae002783a98009e0b66002782068009e13220027838b8009e0296002780a78009e0106002785378009e02ae002780a98009e00a2058c800ec00f4003b004d000ec293c003b0773000ec202c003b040d000ec1dc4003b076d000ec17f4003b0027000ec13f4003b05ab000ec16a4003b05ef000ec1884003b001d001cc06f4007301d5001cc21dc00730a3b001cc00ac007307df001cc06bc00730f95001cc1f5c00730185001cc183c00730d4b001cc18141041001d85ba800760aae001d83b8800760eda001d807c800760bfa001d8381800760fce001d83b9800760ede001d800e800e603b20039801c800ee0e32003b85b5800ee07c6003b806b800ee07b6003b87e4800ee19be003b82a0800ee19960524801cc078c007301d7001cc1db4007305ef001cc1c040073076f001cc0f84007300bd001cc02e400730ef9001cc31c40a49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d9000fc00ec003f077f000fc1254003f05b7000fc2b0c003f07eb000fc1d8c003f075f000fc1d6c003f0757000fc1d4c003f0e19000fc1d3c003f078d000fc00f4003f019b000fc067c003f01a1000fc0784003f0021000fc007c0047078b0011c1e5c004707950011c0644004706230011c3e54004707d70011c1f5400470f790011c291c00470c2d0011c102c004701610011c0364004705430011c2ae40047058b0011c135c00470b090011c1c54004702150011c2014004700b90011c02d400470e990011c0f7c004700690011c050c12bd001f80f08007e034e001f82fe8007e154e001f80438007e0392001f85b98007e031a001f85178007e02ba001f80aa8007e02c2001f83958007e003e) (ReplayFast.packedGroup 2 0x21836d800860db2002183bf800860a86002182db800860f16002183cb80086183a0021829380086054a0f6e800fc1db4003f0771000fc03dc003f013d000fc17f4003f06a7000fc1a8c003f069f000fc2a64003f06db000fc1b64003f06d5000fc1dbc003f0681000fc1dcc003f))))
def a22 : List (Nat × Nat) := [(13,0x3880ff079837c18204e), (14,0xaa81c40b084780a0030017808003e011), (15,0x1c409703f01f00f306f030412408003e81c40dc06102700c005e011), (16,0x1c5c38817007c03cc1d00c104902000f0071035014005e02c), (19,0x7101fe0f306081f00c204e), (25,0x1c0838816107982000f207603881840bc05a027008003e011), (26,0x1c40b884b81f00f304001f40f2071037018406002f), (28,0x5f80e205c01e60c104902000fa07903881b80a0030), (29,0xe204b81f80f8079830412408003e81e40e206e030814006002f)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x763001ec29f4007b075f001ec0e64007b075b0538400e60d460039820e800e60d3e003983f5800e60f46003987ad800e603220a468011c1a9c004706a30011c1a7c0047059d0011c0e640fc9002183f3800860036002184158008608320021800a800860852002186f08008612e2002184b780086079600218408800860eca002183b0800860eba002183b7800861e5a0021801c800860302002183db80086168e002181cc800860fd60a7c800fc04f4003f06a7000fc1a8c003f069f000fc2a64003f06d5000fc007c004301a30010c25bc004309710010c3784004301950010c0634004304130010c1e54004300210011c00e4004701810011c1d5c00470b470011c1d6c004707eb0011c1d8c0ebd) (ReplayFast.packedGroup 2 0x2180e28352a003f013d000fc1dc4003f0027000fc17f4003f07e7000fc006c003f082b000fc1064003f0015000fc0f2c003f0429000fc1a9c003f076f000fc3cb4003f076d000fc001c003f001f0010c008c004306210010c0084007301c7001cc078400730bf7001cc21dc00730a3b001cc2fe400730a79001cc00e4007b))
def a23 : List (Nat × Nat) := [(15,0x1c407f83cc1820710308138060011), (16,0x58410007d03c81a00b0038), (17,0x3fc1f00f307781e009c02e)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2026 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2026 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2026 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2026 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2026 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2026 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2026 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2026 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2026 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2026 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2026 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2026 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2026 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2026 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2026 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2026 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2026 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2026 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2026 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2026 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2026 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2026 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2026 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2026 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2026 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2026 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2026 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2026 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2026 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2026 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2026 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2026 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2026 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2026 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2026 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2026 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2026 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2026 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2026 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2026 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2026 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2026 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2026 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2026 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2026 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2026 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2026 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2026 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2026 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2026 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2026 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2026 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2026 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2026 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2026 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2026 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2026 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2026 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2026 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2026 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2026 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2026 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2026 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2026 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2026 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2026 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2026 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2026 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2026 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2026 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2026 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2026 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2026 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2026 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2026 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2026 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2026 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2026 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2026 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2026 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2026 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2026 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2026 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2026 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2026 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2026 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2026 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2026 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2026 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2026 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2026 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2026 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2026 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2026 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2026 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2026 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2026 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2026 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2026 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2026 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2026 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2026 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2026 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2026 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2026 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2026 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2026 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2026 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2026 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2026 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2026 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2026 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2026 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2026 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2026 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2026 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2026 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2026 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2026 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2026 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2026 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2026 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2026 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2026 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2026 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2026 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2026 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2026 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2026 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2026 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2026 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2026 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2026 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2026 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2026 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2026 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2026 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2026 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2026 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2026 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2026 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2026 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2026 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2026 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2026 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2026 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2026 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2026 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2026 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2026 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2026 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 6, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2026 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9670) : outRef i%2≠0 → outRef i/2<2026 ∧ newAt (outRef i/2)=i := by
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
      · by_cases he133_142 : i<9088
        · by_cases he133_137 : i<8768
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
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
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
        · by_cases he142_147 : i<9408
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
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9670 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9670 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9670 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9670 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9670 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9670 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9670 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9670 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9670 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9670 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9670 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9670 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9670 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9670 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9670 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9670 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9670 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9670 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9670 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9670 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9670 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9670 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9670 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9670 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9670 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9670 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9670 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9670 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9670 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9670 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<9670 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 42, newAt (1984+i.val)<9670 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2026) : newAt i<9670 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
