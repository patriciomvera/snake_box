import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3f4c65943510d33ed246b90ba41390482e7410103b40de41109ccf060670efe06681993becdaf18f89da17ac5ea2dd860e18349891724c8718749a726985d62d48b51180242b9040c86210240f0b542d4294640e20f418d20e418c18f446811843730db42a6096826a096c2550950162 else (if page < 2 then 0x59d869b5b6e419115045c1168498125c2f20bc56965a5427757e8124048d60e047d606581249a924a48891f646e914e4319058cf747f0db749654ec4924c93328132132651aa46f4c954cf0c9b46b543a327d320408248691b24512020ee0207c85421306633fa86623f206523f1d19e else 0x93aa4aa90754635159462519e4f393a64a9923647390da41c4d293524d518c393a24d292a249e9232458906d1d15dd11d2474d7735dd510244416f2635a4dd4019005403d68c403100b93464a7922e471915e44990d241a32d0cb560a4b935ba16e3283ca015a08a0a1a8869f1a61677)) else (if page < 4 then 0x7f6e1597f2a1528849fd3855940d50494754be60c4759e11e82b20ab75c614e75460b5758e1148531c92724dc977099c2283e60f0811606a7e11fc07de1fdc7239c8271f9c1e7039b2656815a156b1879568987a56c187e64655ae61ed5b156d591b93e24f793d64eb92ae48f916e41e else (if page < 5 then 0x7fa1fe78cbdf9e8c59f357cd22e98c3dd8f8b822df8c21c785e157945e0d7905e11c2c70ae2b270aa2b08abe2ac8bd62ea6d162ab8aa22a18afe2a77fbd579563558055e95df576a01357a95db80595e580415dc80615e6864601157b55dd80655e780495e987e15eb86422617f51fcf else 0x63118ad620d84660c18115ebd6f35a3950952dd3a24a151f2444d04f4040f153b10dd53338ba21dac6aa126838f09fa28e8a3e2938a422948e662968a462958e6a2978a6239d8f462658e523c888ca2348dc63748ef23b685a617084ca13e84ee3c0836a0d98bc60e08bc23b0807e01d))) else (if page < 9 then (if page < 7 then 0x3168c553148c4d310cc2d3090c142fe8bec2cd0b302cb4b2a2c98b1a2c24afb2bacad12b08ab425549502534948250092c249091523d48e423588b0227087e16945a3168059d165858c160857915c453b14b050a137c4c6564a29e57e197c65b1959655993b64d991e63dd8e763718d0 else (if page < 8 then 0x4e7d2964a50eb337f47d30ba82d8059c0f2039e53564fd865618185d61616d25b3d6cc5b196be59a5667598965b5929552553554855115314b992e44b852db4b452c04ae12ae4625183460117a45c515544fd122431d0c142ed0b34285097422d0734188e6e39ace5f3948e4338c4e25 else 0x79859fa7e2a24a7e5a127883df908839f1d87ea0cc86ddf24831a1b67a02052893e04e87fa04d87de0468111e527801df577d1b8c6a81a2664cd927413904c635cf143c48ebf585d616585485958450f82e0d4a32e310f750acb8943c94293fdc9ea3fd931f3fcc7e81f794b51f8cebe)) else (if page < 11 then (if page < 10 then 0x57093f18951e647995c07781d5bf8c7d91d8bb859965b596169795c0571216a56f8fa37878d137808cf01fd9e6073b5e207129e26799db2d7125dfc816119a8b78d75351cd6f35c522f7a95cf5563227f8f6a1048c061028f0608081fa3b1813e05181422b98eca3a68e89e66798de62 else 0x43e626246111f75db8ca463c1e065dbd1d84739e9f7dcdfb46daa35c4c4118c433158e61dc95d627989d00218d400c5921564626e883142286d131565a652b94aa529949e5269496524948e5229486520947e51e50d200369f61d58c09bde738610e5539e587965c6a797d962213cdbe) else (if page < 12 then 0x469553994d89b03742161575188c7909e41597091d62e12606451888652d88a781004c78dde157820a1016a136415014764e251953f8200485f55b236e1910655153455b197b78e842e729500e836de235bb589070222026808fad2cf895f7b58b796f21c71666598d8c8e0594c95be8 else 0x608e38b8981ee17b762d37b702295ff9f6d7dba303714a05a863633d7ed600f6c51ae46b8dac96eda006802a186862a18887b197e72c5cb7896a25b713dc506bde2d6824597d730e3058431bed666a1127841cf06d91bf047f49d9082596304f8c68657de1272a461f3fc5c7979a5955)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x78362857391ce986c9a7769e5b6069ea1b0882620633d83103fe5e2e3510b6f25e09cf183c25d05f1e467ffd5877145655525842c39ec348088d37f06d54d353543fc109122e48c443a07581b10bf01bb7105d788632229714da5f850200c6f362436be9b056c0606483a9c0187be1ed else (if page < 15 then 0x94d1f7f18ed77294dd8850bec3877e0c36006ea009535deec87998b05d5e34a44996d943395904c4918e59c1e0f4e5996e45998736110c195f08c47319d3728c2808677f9ce3852d57b57ba1297aa5bb33b2c1fe0a5617a835618b6225dfa65e20658c61ff375ac1fb56115850d59ce6 else 0x3f0520747e843847e041610a44530bd548406b4d36789cce2075c2c80fcd3390f4840311204110ef0d430f901d055ddffe8954b3902c09be08e85c17e3d77a43a530143841cc1799fc7878dd9236042de4cdc43662dc1c03609cf884a85a908acf0e16ac34080c19c179a164c593421f)) else (if page < 18 then (if page < 17 then 0x8e41cf27143a73fe81dc06a861719bc30f196c65a084c9c3406c9e94c881ff177480c18405f11954e8448c0991562134e0fd53747865d452cddf7e8cc89794d09eee65755401389eeb15844f836244c9227c9422a108848295188462d9095ed215d77ed960644cb3a4b5617739dc1c2 else 0x699d5834bd80874bdc04332c1caa78757e50c24b8526801de4bb9e2d785d1d54141e09262de1b107c12b4150d1c027121535692d20d5d42c83052134850f30829cec93c58d1b7fba2d978b05df2fec5f0877440a625039e0eb81e1078822708b839d0d3820e072039710f41c40e401bd) else (if page < 19 then 0x467098704a89b350194a944194f853f147e50f926b4e00fee49a194a256e03a73c526a70e90ca2ce0fed169cfeb6d499118094fef4979e443fb1269643525d529c8e9499925f02f1df6781587250097515331cac1795e187859ca8794223779446bd567d89c3f85ca60e6439c0e81e3c else 0x19461137ff22d136c93ff025195201f498d374d53e7884dc132294ab2c1959685f0951336d43d1391e1f6258ee150ede243224af256ede43791597671e9bc910cc441471976901e83d00181e255da174f022d11162b8fe45d4140770e51c752fc6a047c23ae4bcd55548801cb4929405))) else (if page < 23 then (if page < 21 then 0x43155133114960239895961acc6e2cfcaee8edc6b20fe19f8860616c85ad98a37e8dfb2ea2336859639f0765aff7ef0cec19ac683190d9040e51e840e7c45107d4fb53f983f0076d26f33583b07b8c19627d078017305b208a0064018e1750ebca0749ca1791af00651a8444448a0e8d else (if page < 22 then 0xec83c15a34c7b4dd8af1502c218364d1bc64a54a64f84d0113ec91726f42341784fe5170c1dd52943b53068af00c30563305c6122749211497215e5742283433cfb2856e3ac08d43a8175d59a47d86b01ac54b978a91d026d035934109bc4808dc053c54f084e8b362f75c7016b0864 else 0x72b4cbb79595667889e0a5d8cd765d2180a2a186962a009c435a919845d23333b555bc559ddf8713421232e03e727353f271201406fdc69078e5e5e7489c362719cee7929cdf551ccb978386ad22853cb4f7de5d19e0d790f517640f595a40efd59779015a50f54d640f3de2b712dbca)) else (if page < 25 then (if page < 24 then 0x5379426782de132e8540a6f2d947361a0343b1479973060816fd573482192718498d1a36e441c0ef90c97a89dfd47e41eb375201483a13730d0c34c7fc81fd33aa292645c1254875b0c6c11887814c3c385415c763a19a556049a1103040813e9cf328ec34678c57304fc13f636c5cab else 0x36286283fa462a336956878f9586794cc654ca8fe378e0d7f2730d5742014e85364ba652a94c636cd5af01a9397574d20f03191fb49555aa52a15bd780c21e77e43ed4fe453f0161e5b48004355744dbf6114da0336520d3f74067025d08d1594cba729c05e016c3a97cdde4f046e34d) else (if page < 26 then 0x880de4978fd40056e53fd26703f778eddff50e408d65e95c33244ceb0734ac6352c1ca0f1853e4fdde355eb500747f922479515305104d3a4005b4a34e4b452e921aa10f8c6411f040665c988031e8b462a1de5711e4c66085d5597131bcc4a95e4777dd56a4ff841931a5e480244985 else 0x253c49955cf4831e2f33fd5ce370800078d0c79792d3c73534d0578d94b82e29431171c05a8359e017850d73070445255a4ca8105d45c51291b278a5cf435e0b714fcc48b10bc9e6)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8e823a064f63a08e823a0448e3a047de3a08e823a08e823a013363a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e81cb3000117604806616e703d65ae45bd4a402cc3978b996e68d257325cc0 else (if page < 2 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a074e63a08e823a08e823a00e263a08e811498e823a0794a3a08e823a016823a08e80f2f8e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e80c5c8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a051b8ca38e823a08e823a08e809628e823a08e823a08e823a0)) else (if page < 4 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a00e8a3a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else (if page < 5 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0))) else (if page < 9 then (if page < 7 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else (if page < 8 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0)) else (if page < 11 then (if page < 10 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0) else (if page < 12 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else (if page < 15 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0)) else (if page < 18 then (if page < 17 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0) else (if page < 19 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0))) else (if page < 23 then (if page < 21 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else (if page < 22 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0)) else (if page < 25 then (if page < 24 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0) else (if page < 26 then 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0 else 0x8e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a08e823a0)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0xe203101780a7101780a4023c406202f016c101880bc05b880bc05a0299784a65e1199784465a111d602f015802f580ec05e02bd603b01680afb01780b405729088e901880a40139c06e02f013ee02f013801f380dc052027dc052027003de029013801f701780a404f02061020808708104042011c20410108067080840320118202100c80470810404201dc202100e80460808403a011c202100e8066100e80640238408202100fc1010807c0238404201f00cc1010807c0330807c032011c202100f80760808403e01d8403e01d008c7c2331f088c101f808403ff807c0360178e8446d807403600bec03a01b005f601f00e806e32111ae03700c805f700c805c00fb807c032017f806402e007820310108046780bc02200f9e01f008803e680b402200db403a011006cd0088034017880a40220099202900c8026480a4022009920190088026900c804401348044012007,0xa940a660a390a0b09dd09b0099a0984096e0958092a08fc08ce08a1088b085d082f080207d407a7077a074d071e06f006c2069406660638060a05dc05ae05810553052504f704c9049c046e0440041303fd03e703b9038c03760348031b02ee02d802aa027d0250022401f601c8019a016c013f011100e400b60088005a002d0000) else (if page < 2 then (0x1840a204f024d10278134023c40a204f026d3c2234e03701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d9e06f027803f3c0be04f007eb027812c0176c09e04b005eb02781340976c09e04d025d9024811401364092047022e2819408a005c502a811400b8a055026811714092045002e28194092045c502a812408b4109dd0426f41097d0425b41094d0423f4108cd0422340040010407c03c01c00c004140060020008203e01e00e006182081020808704102041018e0820408203fc102080fc063f80dc05e01ffe03f01d807ff80fc076037fc07603700ffe03b01b80bff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80de740ba03d00f807803b01900aa6e12f9b84a66e11f9b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016ee03f01b805ff01b809c02fc4062029008f102080c405304062029008f101880b4053880b40520118203101680a78810406202f,0xc4d0c1f0bf10bc30bad0b490ae50a810a520a2309f509c70999096b093d090f08e008b108820853082407f507df07c907b3079d07870771075b074506e1067d064e061f05f005c1059405660538050b04de04b004820454042603f803ca039c036e030a02f402de02c802640200019c016e0141011300e500b70089005c002e0000) else (0x17d0b0df42837d088ff03d81ac077f40f605b01dfd03d81ac077fc0fa07b01dde42e3790b0de428379097de42537908cde4223fc0ee05701bff03b819c06ffc0f207701bff03c81dc0cf710b0dc429f710a0dc427771097dc423f71088ef033813c05ffc0de067027ef035813c05fc40de04f017f1037819c09fc40de06b027f1036813405bf40e206d016fd03881b409bf40e206d035da42b3e40d2049014f10348124053e40e2069014f903881a4093e40d2067014f1034819c053610a7d8428361097d842536108fd8423b6108cd842237c0ae04f00fdf02d813c03f0207d03081770817409a01dfa06102e8137081740b604df206102c806708164092019f206102c8127081640ae019e206102880478814409e011a204f02480478814409e049,0x91108fb08e508cf08a1087308450817080107eb07d507bf07a90793077d074f072106f306c506af06990683066d06570641062b05fd05cf05a105730545051704e904bb048d045f0449041b03ed03bf039103630335031f030902f302dd02c702b1029b02850257022901fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x1fe0c105f827ffc1820bf057e082fc15e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afbe05e02ec1640aa04d00ebe817c0bc05d82c813403afb05f82ec077ec0b805b82c814c09601b7883041620a9f105882b4123e20c105882b7c41620ad054e082c415a0a9f105882bc123e20c105882bec415e0a9048e082c415e0a9b105782b4123820b105782b70417e0b1057d782ac14e08fb1057829c11f620af055823fb415a0ab046d682ac14a08deb05d82bc157760af05682afa41620a9052f382bc1520a7e1060828413bc20c1050827f0414209f04eff837c17e09fdf050827c11f9e0af048823f3c13e091047e682b413a08dcd04e824411b920990488226040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0e20418103f81c40c30207f03c8106040fe07d020c081fc0fa071bf85f6fe179bf85c6fe161bf8506fe12fbf847efe111,0xb6d0b3e0b0f0ae00ab10a820a530a2409ce0978094908f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d010e00df00b0009a0084006e00580042002c00160000) else (if page < 5 then (0xff06f833c13fc20df067827ffc1c20df067fe837419a09dfd070837419bf20d90648267841b20c904cfc83841b20c9f1070834419bc20d10678247c41a20cf064f0834419e0c9e1068833c19bdc0de068033c1940c60476f833c11e04fef06f833c09f9e0cb047813f7c19e0cb027e8833c11e04fed066831411bba0cd0628237b41ba0cd062e8833418a08ded068833418bba0d106683174419a0cb062f5833c19a0cbf90748364193b20c90628227a41b20c9062ec83441920c5d9064831c18bce0cf064831f9419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e01400408003041780b80580280081010608284083820b10508106020c10588286020c105c8107041720a1020c041820b9050e082e4162041c105c82c4143820bd0508106020c105e82870417a0b1020c041820bd058e082f41620a180830417e041c105f82840830106082fc143820bf05881070417e0b1050e082fc17204180830417e0b9c105f82f4083820bf05e82c6020ff06082fffc17e0bb04fdf82ec16e09f,0xcb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a840a5509ff09d009a109720943091408e508b608870858082907fa07cb079c076d073e070f06e006b10682065305fc05a6054f04f804a104710442041203e203b303830354032502f602c6029702670238020801d901a9017a014b011c00ec00bd008e005e002f0000) else (0xe7033f28197840c3be05fdd02eec8167440a39a04dc9024df80fef407b72039b1018d780beb405b5602ba9014d3809e9404b420219f00fce80764c027220118f007c68036240130107883841830107c83841830107c83c41830107e83841830107e83c41830107e83c41c30107e83e41830107f83841830107f83c41830107f83c41c30107f83e41830107f83f41830107f83f41c30107f83f41e3fe0fb06f82fffc1f60f706ffe83ec1ea0edff07d83ac177fe0fd07d82efe41ea0e906cfc83dc1ea0d9f907b83d41d3fe0f907b839ffc1de0cf057ff83c41de0aff1076833415bfa0f107682b7c41da0eb056fe83c41da0ebf90748324153e20e906482a7e41e20e9064fc83a41ce0a9f9074839c193f20f1074839f841ba0d9050f0837c1a20a1,0x91008fb08e608d108bc08a70892087d08680853083e0829081407ff07ea07d507c007ab07960781076c07570742072d0718070306ee06d906a906790649061905e905b905890559052904f904c9049904690439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x7e027812607c00f7c027812607800f4f024c0e601ef004f024c0e001ee004f024c0c001ecc04f024c09801ec804f024c09001ec004f024c08001eb604f024c06c01eae04f024c05c01efe04e024c0fc01cfc04e024c0f801cf804e024c0f001c9c04981cc039e009c04981c0039c009c04981800399809c04981300399009c04981200398009c04981000396c09c04980d80395c09c04980b80395809c04980b0039f809804981f0031f009804981e0031300930398063c01300930380063801300930300063301300930260063201300930240063001300930200062d813009301b0062b81300930170062b013009301600626012602300c4f026012601e00c4e026012601c00c7f024c12007e0087e024c12007c0087c024c1200780084982400e6010f004982400e0010e004982400c0010ce049824009c010cc0498240098010c80498240090010ae049824005c010ac049824005801093048008c0213809304800700213009304800600219e0c5060813c08a041e283138a044808207f40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069,0xcc70c8b0c4f0c200be40ba80b6c0b300af40ab80a7c0a400a0409c80999095d092108e508a9086d083107f507b9077d0741071206d6069a065e062205e605aa056e0532050304c7048b044f041303d703a8036c033002f402b8027c0240020401d50199015d011400fe00e800d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x1d4073e80cfb01b80ced01480967011f40320159602b005d601b005ce009003c500680162802400bc58e07f80f804981f00f1f80e004981f00c1f00e004981e00c1c00930398183c01c00930380183f019809303e0133e019809303c0133301260730267803301260700267003301260600267e032012607c0247c032012607802478032012607002470032012606002466032012604c0247f030012607e0207e030012607c0207c030012607802060024c0e6040e0060024c0c0040fe05b024c0fc036fc05b024c0f8036f805b024c0f0036f005b024c0e0036e005b024c0c0036cc05b024c098036c805b024c090036c005b024c080036fe057024c0fc02ef8057024c0f002eae04981cc05de00ae04981c005dc00ae049818005d980ae049813005d800ae049810005d6c0ae04980d805dfc0ac04981f8059f00ac04981e0059e00ac04981c0059c00ac0498180059980ac0498130059900ac0498120059800ac04981000596c0ac04980d80595c0ac04980b8059f809303e008fe0126078011f0024c0c0023cc049813004780093020008ed8126036011d7024c05c023,0xcf50ce10cce0cae0c8e0c7b0c5c0c3b0c1b0bfb0bda0bb90ba10b650b290aed0abe0a820a460a0a09db099f0963092708eb08af0873083707fb07bf07830754071806dc06a00664062805ec05b00574053804fc04c004910455041903dd03a10365032902ed02b10275023901fd01c101850149011a00eb00bc008d005e002f0000) else (0x354127c80d4066032018a084bd0568277f41820bdc105e82770417a0adfd05e82eef417609dc105e82eee4152099f906082e7041720a9f905c82dee416e099b905b82a7041720b7f405e02e01640a404a7a8297d417b7a0a5f505cdc8296f4173ca0a9052d682a414b660939b049cb824e541272608b93043c98217e81e40ebec0e7ec0d602bda06b015fb03681afb819c04fa40ce027ca045012f503281176819408ba40ca045b205700bd902a8117e80f405be80b403bf408203d8203d00ec101e80b7e80f4077e80ec03be80ec05b0407a03bf2039014f202900cc101c80a7c80e406fc80dc053d402b28057a80f7d00afa025,0x7a2078d07440722070006de06bc069a067806560634061205f005ce05ac058a0568051f050a04f504e004cb04b604a1047f045d04480433041e040903f403df03ca03a90395037403530332031102f002cf02ae028d026c024b022a020901e901c801a70186016501450125010400e300c300a200810061004d003a002600130000))) else (if page < 11 then (if page < 10 then (0x1fc0f8078024c102041fc07682f01760aa04980ea000ff07b039c1c20cf05f7f83c41de0e4049fe03e01ea0e4049d60270126090046ee02f014009d049ff03e01c009304081078a0e5066fc038018009304081c78a0e5064fe03e012609004081c4021c507f033019009303f7141f80cc064024c0f99c09e048023c114086fe07e0380126081020ff03f01f00930408106000f107603a01a00affc07c0380126081020d4024c051fe0cf057827c12740060020008203e0180083f41c209f04e824e800c0040010407803801780823c04f01f008003e01a00b7883bc1c80cf049e782ec16e0a004f824c123fe0e1060827c127bc0a004f824c11d8a0ac0540294127550127900a804c024c113fe0cf050027c12608ed805c0280132093f507402c01520a6b802000e206c030813c06002fe283341936004001840bc05c0280082000fe07a03b01840bc05802800f80416003081780b80580280082c007903881840bc0580280082e008003881b00d00500186f02f814009f04d025aa414009904b0250123c20c105f02f01700b00207083781b80d80680307f41f20f5fb07582afec1d60cbed07582afec1da0ebf7073829fa41ce0a7f7074839f9418a0a5ed0728297a41ca0a5e90728317ac1cfd60e5e7072f9824f6c127ae093,0xed10e880e320ddb0d9f0d630d270ceb0ca20c7f0c360c130bbd0b730b290ae00a970a4e0a0409bb0999095d090608ca0866080f07d3077d0741070506c906b10675062c05f005b40550052d04d604590402039e034702fe02b5025f021601f401d201b0018e016c014a0128010600e400c200a0007e00690054003f002a00150000) else (0xce01e80b7880c105ffc03681ac0d405701e005d40060020008203e01d80e0061d58e06071037819009f7e04001fc0fa06e02f00ec03fd58e2e0e503f81c40df9a0bc0500274127d58e060e403f81bc0c804fe80717037813c05fd58e060e4037819009e02fd805c027c13a09904b7e03801ba0da06a0273801be0da06b033813dd40da066032c115fc0f807b83981ad8d8bf20b601b6362fc82b805d7e8ba20ac01665e31a8300081c08dda0e00305a82bf8260031cb0e060e403271637683900c960012008a043021002000a0030013ab1cb41d406aafc08a043021001400600275707901cb8a0ce02071419c0c0e202eb8803ae202db88036ed60fc03e6b0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da82c0da62bfdf810007f03e81b80bc03e01dc001fe0e106e033c19a0a0e606b032018e0868003e41ca0d806282e2000fc07083781b40d806a0340199b80b904e8268119b00b704c824c123f80ed0738330159f80f104981f0081ca0c505e02e0127d20e505e02e0127dc0be05802bc14c08efc0700374198093e283f01ca09303e56027813009301b80b002f3c09c04c024c082021,0xda40d820d5f0d090ca50c590bf50ba90b6d0b140ad50a7c0a3309ea09a10965092908f708c508930861082f07fd07cb0799072606f4069b067606530630061a060405ee05d805b3059b0583056b0553053b0523050b04f304db04c304ab0493047b041703c00384033a02c9028d0251021501d9019d0161011800dc009f00490000)) else (if page < 12 then (0x2b012609003880c405ff809303e01c0081d00e07fc0f206102800dc03e0199e04c024c120061010f101fa0f106082bf88093020eaf04981a80cc064e203f41d60af049f101f20e7057824ed007803801a40cc0640247c83801b20930300120031c0c1f009303e81d40cd8d015c0930480104063d041e00930387c024c0f006a0330193a083e0126078fe04981f80d40660326682ec14009d049f2035019006e0290138048014004f907502f81780b705782b4127fc0e005f02bc14009f049fe03801780a004e824f8019009303c8164033c5072824c120010e282dc06f6c09001b00438a0bb01dde010007d03c81d80d0038eac7030b802000e206c028011406002feac7030b802000e20640278134060029ff07883841bc0dc0668282000f1077039418a0b0c004982040f20419c04c024c120041010f141e00cc064024c0e1fc0c004982040f3c5060024c0ca040e28394180093020710126081ff07582f81760ad049cb807c03701800bc0540290077082dc1500a004c824c121d58e060e403c81a80d20298003c41dc0ec06802a7f41f20bb05c0290127c50328137a01bb40d40660326602b0126090046ff83d81dc0e706f036817c0baf107203501a20cf06282125c06e01f00dc06002f01500a6d302700396981300188003e01c20dc06a03401900a004c60027812609001080777017809d0498233b817c0b005782a811d9809c0480234114084d006602801380910470228110084fe070037c1b40d60676782f81600af055029bf81f40f204f02680ec06f780b005682a814808c,0x11f211a9116d1155110010b7107a105710180fdb0f9e0f470ef10ea50e590e270dde0dac0d630d270cb80c550bff0bb60b6d0b300b0d0ade0abb0a6409e40964090e08c40888083f07f507b9077c073f071c06d3066f061905c00576052d050a04cb048f042c03d60372034d032802b7026e023201e901a0013000e7009e00490000) else (0x2f808003e81e80d805c8003fc1f40f6077037a000ff07d03d81dc0bef807003641ac0d404c7c03641ac0d40640263e01c00d906b0350191c00d906b03501900989401a00600290130022f008003c81d80d0058e006e83681a80cc04e7e03741b40d40660273f01c00dd06d0350199bc0be04f826812c08eee05f02c015e0aa0534001e20ee07603a01610007883b81d80e80687f037c1b40d6067027a000e106f03701b00a0e806c03401920c60446c02e013209604a02236014009904b0250111a00a00488238118088d0058028012208e0467083781b80d80680282000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8c804c024011208604270028413c09c04c0243801800a104f02701210007f83d81dc0de05f4001fe0fa077037817d7c0a004f826812c08ede050027c1340960475c02c01520a60520223e01e00e90730390191f00e907303901900a8a804c024011208604270034419c0cc0640243f01e00ed0750390199f80ed07503901980acec05e02c015a0a40466602b012008d0450213f01e00ed0750390159fa0e10608274127c20cf04f824c123d40ba05602ac115d80c105682a4119978c6a140060020007c03c01c00c38809301000663006102b80dc04001900474107e024c0f95f812601d008803400d69c13c09300f7101c20c9060024c0f9c404e824eec1580a004e824c121c0098049808403e011f0056024c120031014d70278126090047eb1049f10126079,0x1186113c10f210a8105f10160fcd0f840f3a0ef00ea70e5e0e150dcc0d830d390cef0ca60c5c0c130bca0b810b380aef0aa60a5c0a1209c8097e093408eb08a20859080f07c5077c073306ea06a10658060f05c6057d053404eb04a20459041d03e103a5036902f602c6026f023d01f101bf01750152010900c00077003b00230000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x1c20cd0568274127fa0f90740360183f20e104c824c123c20cd04e824c123fc0f807b835816d6c0ae054029c10dcc0b6054029c10d740ae05602ac115cc0b6057029c10df00f7073035816dfc0fc07d8368175f80fb07503681750007f03d01b80bc04101f00f00700300106102f01700b004901800a40400110066002000e206e028012408203e01e00a6000fd07a037019a0bc05c02a0127f40f4071030817809a03c010580100071030817809a02000edd01e809e03b01b807c03a019b002000c205e027812404001996010405a02a0120074023c20c805c024c052011004c6006e02000c8050022007f907883841920b8058024e000ed070836019a0c505070830417c0b805782b4081fe0cf05f027c1340960475600f006002c81580a8048be02000fa07a03a01b00792e03700f806002f013003a5006801c00c00520260124b007803001680a804800c9401a007003001480900117804001e40e806802c00e220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00d003a5c06e01800bc0540260075c00e206e03601a00a0030b802000e206e03401400612e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191002800c00400110060023b419a0c5058028012208e8003c41d80cf0578246000f707883b01ce0b08003f41e80ec06e02ef8417c09f04d025811d9c0ae048023c114086fe06002fc1740b60574001c20de06e0340141780a004e826812808c8003f41e80ec06e02f3a01700a90530290111d00b805802a414c088e805c02c01520a40447b03b81d00e7063029be81dc0ec0758328155d80dc068033419408c8003e41ec0f406c02e2000f907b03a01b00b8,0x1459141d13e113a51369132d12f112b51279123d120111c5118910ff108310060f950f330ecf0e6c0e080db10d5b0d040cae0c570c010bab0b540afd0aa60a4f09f809a1094a08f3089c084507ee0797074006e90692063b05e4058d053604e00496044c040203b90370032702dd0294024a020101b8016f012600dd0094004a0000) else (if page < 15 then (0x1cf8ddb0007083601a00cf04f8276c008003e81840b004d0100047a01bb40fe06f032013fb51c0f8183900e406a0330192000c205e02e014006002000880380197c04001f40e804d02280f001bfe0f1070837819a0a004edfa2e884b01580a803e813407803000644009e0300100044018008fd07083781b00d00505f810007f039817807db00b704f8274133fa0f907403841b00b8d5c1c5032eaf04981fc0be054027eec06d03581a98d816c0ae01b00bb5703300997e015802ccb80c002063405b00db1a02b805da18190048e1066830413a093b604c024c082039e820fe04981fb8a0ae049815405dabc1c0093030687070033812607f02fff027812604100f6af04981fc0c205f02a71413c093032807b8a0e504f024c03d7804001e40ec05502280e2000fd07083781b00cf066c9824009e01f0078013841920a904c824f841920990498246000f1076034019e0b0057c001820be0580280081c40608106000f1077034019a0c1056f141820b705902bc14c096e106782c013209104702325006803280e00600290134600b0037010007c03200888812805401a007003001700078839419e0c50584001f20f406c0324153e20ee07603a01c20b0fc04981f00d40660327c03801520a004c824ff01f00f0060024c103ec0f1073833c1920a6fd07883b81d00e1066f102000c105e02e01410007883b819a0ad048c600b004100e8064011c20c105d82bc1520408003041760af05481025803b01780b405200cad0500274126091,0x114d113510de107a102e10160fca0f4d0ee90e930e130dbc0d730d290ced0ca40c7f0c330c010bc20b9d0b780b530b2e0b090ae40aa80a6c0a3a09fd09cb097f094308f708ba087d082607cf0786074a070e06b7066d064a05f3059c054604ef0498044103f703ad0364031b02d20289024001f701ad0163011900d00086003c0000) else (0x5c41a00ac050024411c06c03400f007003001680a7f018008003f81f40f406e02f017008203e0186002000fe076037017808203e01e00e006180080037010407c03c01c00c005e02a0076002000e206e036014008203e01e00e006180080037010407c030017809804000e8003881b80d004d01f00c005e02600758419c08003f819c0bc05002780f801d40078030010007403401400880380190007d03d01d00e206e03601a00a003ce0060029013009004001100700300110007903a01a00c205e02c01400700208003f41f40e605f02ec15e0a5049dd02000f404101d80dc06002a0104400e2061018008002200e0044b807c03b01800bc04c011005c780ae04f01f008003e0190075f80fe07903881b80bc03e01bcb80dc04101f00bc0540110074780bc03e01d808003e01d0074b80e206b01f00ec06002f0074b80dc03701800bc05201f00744009e04901800a40400110077d03a01c40c205e02680f00411e02f00ec04001f00b003a20050016808002200e0047c83841820be05e027c0810007083781b00cd0628283fc1f20f6077038419e0beafe09c04980735784781a809e04982400a804f01f00ec04001f00c8013c015008003881b809204502080f8078030014808003318057027013009302c010405c0089e04902280e006002d014808003a019008c001c20c105f02e016009de2832015c09303881bc09f7004001f40e206802780c005b8d01ec0be05c02c812c036f006002000e206e028013408203e01c00c005bb80a003e01800bc04c020008803801110027812406002f01000640230007083041780b805802bc13ffe0fd07c83d81920b8e203e4123c407e026012607c0104b0076030016809003a00bbf02000fe071033817807c0379701c40dc03e01b80bc05200eeac70303e81c40da066a0038018008003201600a004401c008e201fc0fa020fc07003681a80bc0500274134094048f101f20f106082b7880f804982400217e8ba212805602a006e03001300231b174415c0a801b809ebf02400210006102a814009203c01000740199a0bc05802b41540a4f907383201600a90520260120084e046af049eb032e8714098048d5c1c502601225003801800a4046008,0x1943189e1807177d16f3166915ec156f14f1147513f8137d1300128f121f11bb115710f3108f102b0fc70f630eff0e9b0e390de20d8b0d350cde0c880c560ba20af10a8009f709a0094908e5088c07f50779071506b10668064505fb05a4054004dc0490041403e40367032a02ed027a022e02090199015000e000bb007c004a0000))) else (if page < 18 then (if page < 17 then (0x12808003e41b00b803a80c0052008e204f01f00bc05402000880380110007903081780a0049014808003350068030812406002900c804401d8007903881b80a004101f00f0053780b003e010007c0320160070022800ec06002d012004401c00b00444009e04901800a404001f008c4410007d030813406002d008f102480dc05a02901000440192e03f813c07c03701780a40232e037013c07c03701780a4023e40e206102f01240400190044001e40e204901800a40400199701c40ce03e01b80c005e02a8003c819c0ae04f01780a4033fc0fa07902f012408203b01bcbc0b0030014809804001900444009e049018007c0320119b02d808203b01b809802d2c03600c005a02400e80465003701780b4052019008cb00d804d01e00b405201194012406e03001780a40497003e81c40dc06802800c23809c030816c07601d00cfc83c41820be05e02bc0817804001fc0f207402c00de3c05e02080dc03e0190075e00fa0790388160092038ff07883841b80a004f824fc419a0bb05682901236a0aaa0fe04e01f8039fe0f1070833413e09dff07883b01d00e1067c600b003700f80740337803f81f40f204901be682ec13e09d04cf3f07f03f00fc07ce820f006001c008174813809000e00432416e09f04e82672f03001200400085d204f024003c010e203001300930105d204c0240030010ba409e04c00780315541c00980300062e9027813801e00e5d204e0260038018cd05d82bc15a0a9aaa0fc05701f005d5541fc0ae03f00bb9f83f01e007c0386af04981680ac054e203c41c20c1057e482e0140099049c041e20c104981f35783c0126070e2030012601cb6049819406dc40708304161c0c047c009003081780b0050026811404001900b004401c008,0x141913a8133912c9125911e9117a110b10a710430fe10f7d0f190eb70e540df00d8d0d2b0cc70c700c190bc20b6b0b140abd0a660a0f09b90962090b08b4085e081507c90780073706ed06a30667062805e905aa056e052f04f004b30474043503f603b70378033c02fd02be027f0240020301c7018a0158012800f900c900b10000) else (0x1da0eb05b02c015e0a8047021a000c105f02b4152040fe07c02f81700b704980dabf024c09e01f00780131a03fc1f20c105c024c06d5f812605001b8080032014008803801800a0026af049817c0a804f00fe082f01580a004e824c121c20cf06082bc13e093d6065d0e281562005002080c0052019008803280080030810407c03801800763007902a80dc04001f00cfc03b01b80c005e02d0148038011820b705702a013e09301b7141820be05b82b8150093e283841820bb05c02c014009f049f1707f024c0de04f017e5c05d02b815802bcd060828013a093f204902080c005202400e80678a0c105d82a813e093d003e01b80c005e02a014809001dab838a005cb80be05c826807402e0167e03e41e00c102080c00415f825c08a04302100dc03e01800bc04c01100275638185c010007d03881900a004f02480c357858012608003e81840bc0540280124041fe0f9070030412606001b4b00fa04d01e00c005a0290064001fc0fa074037017809a03e01dc001f20f606483141700b0054dc0100071032814008a030b802000e206e03281140617e8ba20ec06082a8058028fc07c83c81e00e4066830415e0ad054ca00ca04501c00c0052026c680b605702a004ff80f907803841820410180082000c105f02e015a0a90504001fe0fc07083681b00d40678330193c505f02e016e0ae054024f8813407802d0148080032011ff070830416c09301b007b7013c07c03701780b4052019008c001fe0f907383601920b88003f81b80bc04101f00ec070030017808003e00eeac70307303900cc06490037014007c03701780a4040019008803a400dc05001f00ec05e02d010007402200ea004f01c00dc06001f00c8050022008f0076038016807c03a01900b00440113609402d80ec03e01b80c00520260047802000fa07103701a007002d0148022a00d005001800a404802000c804401d0007103701b00a003c01800b404800c8003c81a00c205e02800e00400190044800e005a029013008003a0110070023c8140092037018008003e019008803a000fa071037014007c03b01780b401d8409e03e018007c02c0110070023e814009a03001000740280110077d03881a007003001680a4018008,0x195918f618ac1856180a17b1171716cb1675162c15fa1596153214db146d141713c0134f130312c41288122611dc116d114810ef10990fff0f720ee50e8f0e2b0dbb0d570d000ca90c500bd30b7c0b3d0ada0a830a0509ae094c08f608870830078c074006b6062c05b0053504b7043a03bd034002c3024601ca014d00de006f0000)) else (if page < 19 then (0x1d58e066b032e87142e00e404001e40e206e02800c005fc20cf060024c08002100e806758197438a005cba1c50b0024c10007f030813c03e019fe07e02f817809301d7e02f81780af049810407babc1e009303681980c802ddf05b02b808203fc6c5f905b02b808203fbe02000fa07a03c813408a03cc6c0b6057010407e03bf106682fc126041018de010007d03c81a00b0038ae056024c082031014df82bc126041018f141f00cc064024c0f1c5066032013009300c68833418a0bc05802b4149c5078834019e0c905b02c015e0ac054024c1237e0b80498104063c506803341600ad054024c12208ee283301900ac04980b2f00fc07c03c019009c04c024c10001cf00498240082031014de01fc0fc07c032016c0930480042b012609002080c4053dc0e907382c015e0ac047022b8a0f0072824c0e1920c505c02c01520a60527802b812604101880a7c0158093048010406300078833c18a0c105e02e0160093ae0498240082031014df82dc126041018f141a20cf04982440e15c0ac0498240082031ac04e024c08203dae05602601260410188063c015c0ac0498104063e00ae0498240082031d5e5d008f027813809302f015009e03e0100012000f907a03c01c00c806282e0150098049fe03801760a004e824f8a0e5070024c0c17409301d6af04981840be054027eaf0bf039012608003f81e40e406e03201780a803efe07003381820a004f824c1210006102f013c0920300178080032011cf05f028013e093cf06082bc14009f049fe83c41c80c5060827c13a0930484001f20f107703901a00c5058024e000fd07a03c41a20cd06282f2000fd07883b81c80d006282c0127c0c2fc17c0bc03900fe07d03c81c80c805e02a010407c0220095f010007d03c81b00b8041eac70331a039015209303f81e40ee064eac703358197438a17004001c40c805002780c00538a0b805402801320930485401c40d005002780e006e02900f806402200e8801c40a002900f806402200e8801c40a0029010006402200e8003c41c80cf062830415a093,0x178d16d91676164415c4157b152514cc1490144413e01394134b12f412ab126f122511db118510ed10b110400ff60f780f2f0ebe0e750e120dd50d7f0d360ced0c7c0c330bf70bad0b640b280ad20a890a4009a6091b08d20895087308270780071d06a00664061b05ab053a04d604650397034002c0021901c3012c00c800640000) else (0x4001c40d806802680f006002d0148047f01e00ed07382b388100060828358197438a0cc0645d204c02400c2041010ff83ac17c0af04980eb57847813c09302a013c07c03b00f8064022004f8072038419e0cd064031418009304081e6bf024c09e0110078012000c205e028013405a01d00cff027013009304801f8043fc0f0057024c0e00408003e41e80e006402e01620a90528280127c009e04e024c082021e004e024c08202100ff0830416009302080f7841980c104981f009801ce1060824c09a0418003c41ca0d006282c30417209303c0063c016c0ac04c024c12004d01e00d8052020fe05b024c08203f01df1416c09804982400bc03e01d807c03a010e106f030417c09f049ff03e016c09303b81a80c93605b01d807c03b01c00dc04d6c09e049810407e03bfc07c03141780b8052024ee90260120041010807fe01e009c049820408201cfc0780304126081020c001fe0f107203841980c505f02d81600938003fc1e20e106603141780b8058024ff41e20cf06282c0126081be0570280126090047f0833018209d04982338b84b81fc09302780f806e03001780a401dd58e0612e038819007c03b01b80c005e00e9303f810005f97438a09303f817c09f2609002780bc02000f0025d008802e01380980498140060022008803abf071425c0c105b82a012606e01f00bc02200e0027e83e41820b8052024f8a0cf04982440fe05f027f141c0093038814409f5f812604f017803c009abc1f80f004981b405bac0cba1c5032e5d0e285c012608003881b809e030014eb032e87140e2051027ff03f01820be04980eb8a0cf06682c015a0a8049824411d8009303f810005fabc2fc0e404982000fe07d03701900a804f01f6b032e87140a204f008c981fc0de02fd5c1c5072df905f02bc15209301b7e83e01e00c00498200081d58e0617007202000f2071037013c09a03088014006001d0088038011c5066830015a0a804981c4080031fa05f02f012603a,0x168b160e15d215a21563151714ce143413aa135e12fb12a5125c11d11188113f10f610a01064101a0fde0f540f0b0e800e370de10d7d0d340cde0c920c3c0bf30b680aea0a940a4b0a02097508e808b9086d0817078a06e3069a064305f905ad0561052f04af0463041a03a9036d02d302870258023301e70191010400ad003c0000)))) else (if page < 23 then (if page < 21 then (0x55507e02b00f802caaa0c806001200815541c009e030007ae8026003155415c0980170062aa83f813007e00c55507f03800fc060ba009e00f5d004e0072aa830013804000e7c83c81e20ea074ff03f01f20c0008dd008f02780ae04f01f00880400190074001e40f1074035019e0c50580212000f907903c41dc0e40680334161fe0f2077839015fe40f1077839015fdc0ed073039017c0b0057829810c084ba05a70115d22d4808ae9169c13c02200f7f83c81de0e4067f903bc1c80cf057f903a81cc0e4ba411004e02600a0041018004401c008f807803901900b805802a41480888003041760b8058028013fa1c19c07f03e817808a04101d80e006002f0105702000fa07102780f807603001780b4023ac03880f807903c019c0ac04e026010007f03e81c40c0030008dd004e0260042011e7e0f807903c00f0070a003c01800b403a01a00c804401de80c105c02c815a0a904a6af07f02000f2071028013c08a029010006402200ecb812e05d02b815806e01f00c001d1803c818404001900b00237013408a03e01d80dc05e02d014dc010007903881b80a0030014ee02f00f806e03001780a404001f00c803af00f807002000f806402c0140070022fc02b0150041018c001840bc04d022810407c03001680a404110028010405a02000e804401dc20dc05e02741340999701b807c03001780a403e007d5c1c504001fc0fa07902780f807603700ce102f01700ae05001c008003e01900a4001f40c205e02780b403a019008c001840bc04901c0064028011fa07103701a00a003001480980115c07f03901b80c804901b80bc05a02900900380095c07203701a00c803e01b80c005e02d014804801c004ff07883b01a00cf06082c3e813c09a030016808003a01100758010006102f01700a0019c680ae05401040630007883b81d80c906282c2fc17804001fc0fa07903901b80c805e02a00f80700220096002b8100072037019008203e01b80c005e02d0090038009ab838a05102780471a02d815c0ac05401a007603801800bc01dab838a17004001c40dc06c02780c28208003e81e409204501c00c0052024,0x185f182017e117a2177d173e16ff16c0169b1676163715fb15bf153f14ce145d142113e513681343131e12df12a31267123811b8114810f110570fcd0eff0ec00e740e050daf0d080c950c3e0bcf0b6b0ae20a660a27099d093908f0088c07ff0783071306b00641059d04ec0496042703d00391033a027b01bd017e00f1007e0000) else (if page < 22 then (0x880330158093028013c082030010007402200e8803341900c5060824c0a004f02400c005a020008803b8a0f0070033812609004081c4093c508f03f81f00cd06082f8138093048017809e04801f008003f78070026012607d03c81c4092038fc07c03801900ac04e024c0e204100e7f83f418209301d5041f00c804e024c10005801c00c005201c0047082b813c093048813008202e010e082d812606002080fc05fabc126073bf00a0049824408203dd5e0ff05f02f012607c01d78032015009804982000f207001c00c0041900a804c024c12008003c80e006002000866030413009303001040315008003c812407003001480800336104001e40b004901c00c0052008d5e16004982000f2071030811405202000c804757858412608003c81c40c805802800c00538409a041014808003a019008db01e40bc04101f00f0070037018008003e0190070022f81780af050024c12004101ec001840bc05c02680c004001d008803b0417e0af049810403d980c104e024c0c004100e4401300930280114082029010007c02200ccc060824c12006002080433018209e049818008201e96010405a02a0148074023abc2c009304001fc0c205402801340400198083e41e00c10498104061f20f007203041560a90498240082031f907883b81d80e806082bfe81820bc05d82bc126041ff07c83a01ce0d8060eb032e974438a0b605401b807c03b01800bc05bac0cba1c503700f807603701800bc05a029e202fc15fac0cba1c5072f563818444100071027813407003001480222006102480c00320110074a023009801b80c005202600f8064023800bf03f01840aa041a003000c204101f00ec0700308083e41e20c0008ff03e41ea0c0008e002b815009004001f40e206e02e014009a04101f7b83a818a0bc05b829c127d58e0606f032013c05f97438a160070024c10007f027807c0330007103701b00a003c01680a40194003c818408203e01e00c004174012006e028013c07c03701780a4040019cb80ba05702b013c09c04801e808203b0185d004e0260126041010e3405b027808203fc680ae04f010407ffa0f2076839815b5541fc09c03f0072aa82b013c02c00f4001fe0f207203781820be05782a411d740120010ba40c10508078038018,0x19ec195418a21831176516f41677163b15a3153314dd14b8146c1413138912ff12a9123911c8112e10a1103f0f8e0f2b0eae0e650e0f0d840d2e0cd80c810bf40b9d0b200aca0a740a2b0991090408e108af082207cb074d070406a0066306270583052d04e1046103f1038d03000273022701e801a9016d012e00ef0071004c0000) else (0x19c0c105b82b813e093048702361824c0be04f00fff82dc1278009d0498102000ff07203841b80cf0628280127fa0e10500274127c504f024c0c205f027eaf0b0033019009304001e40c205e02800838a09304801840a204fc804c024c0f206102cc001f00cc06082f816009303c81840bc05002080f807803001000732e87141f00e406082f813e093040018409e041008ff83f41c20c104980780396107e024c12008003c81d80c204101c00a4040019cba1c50b0024c100079030813c0417004001e40e204f02480c005fc5057024c0d40660177f83e81f20f6077038419fc506002b813c09304001c409e04001f00a404df80f0070024c102041ba009d04981036019a0a004e826412700078839019e0c806282c015e0930477e03e012607c03081780920400100064011c507f033012605f027807e3c0fe07e030412605e010007c02c00eb003e019809304001840bc05002280800337c0bc055024c075bc0c104f827412608eba01c508f024c0ac05402780f807602000f806c01c0068003f41d80eb05e02c015a08cf005702b0126031008c001e20ee072034018a0af056824ffc1f80f9070833c1980c9049f2035019e0cc064831415e0a904e8247c01c80cf06002b814009d04c824c12208eeac65d0e2839012608003881b80c205e02780c005a02000cff833c14009f0498247f41e20ee072034018a0c1058024ea413a0990498247f81f00ae04981e0081c5070024c0be04f00ffe833415a09d049ff032018a0c005c02b41520a004e824c0236007c038019009e04c024c10004f0100063ab1cb4c6817e07f02f815e09304001fc0fa0790370178075d58e5a0be05d82bc13407f03e81ec075fe0fc07883841b00cf0660324127d0438a0ff077038419e0c004980c405e011e2858019c09304001840be0500107142c00f106702a0126080030814002200ee046c304981840be04fcba1c5067024c0c201100776b3a083c41c80c506082a012608103081072e87142200c1057024c0a004f02080a40400110076af0bf04041c80e0067030412609004001c00c80540278107f41f20f107203141820af049eaf07203141820af04982040c2041ba21c507c0338138093030804401d97438a16004982000f2061028013c04197438a11004e0260126050018008002200eff07d83e01d40e406282f01700ac05582a01270007f83e01c80c105f02bc1560a9053824c11df80cc060827412608c,0x1bbd1b671b1b1af91aca1a591a1d19d3194618fc18b317da173316dd163815c51561151714c1142913e013ae136512e7125d1206118810fd10c110780fc40f600f170ea60e430dc60d3c0c7b0c320bc20b860b3d0af30ab70a2d09a208e1086107f1076406f30668061c05c30536048f03ce036b02f802850205017800e100490000))) else (if page < 25 then (if page < 24 then (0x65d0e285f81c809304001fc0fa03ee285041fc0fc07c03c016c09304001c007803bfa05d82a813a093c005f82e815c09e049eaf07e038012605d00eff83c41c20cd05f824c075fa0dc04e824c119cfc1fc0f807901f80f1c407f026012607e0107602f01760b005782b41497e8ba20ac05400963804d01d808003e01d00a7101fe0f90790304121dc0e605f02d81600af05502a3c41d60cd06082bc15a08ce283fc1f20cc060813bb81da0eb07302f816c0b005782a31b174415c0a802080c6000ff07e83d01d60bc056f141f80f906082f81760b60578104060020ba409e04c02400820219700f806002f011803a200500248104052020008803a000f207883901a00cd06082b411802cf206002f816e0a004f826412df00e005c0280132093c003e81e40ec05802080f80780380184a006e02f0148090022008ba409e04e0260120021e283381620a1fd07703b01d60ca05d82aaf008003c81d80ca04501c4001840b005502800f004001d0064001c40d006102680f006002d0120033880c105802823007902480dc04001f00c8023e81e40c205e027813405a020fd07c83d81d00c1e060f003871409a005b802000e206e035813c09a030f107282e01600a90446082e015a0a905302238181c80d40660326483141700b005682a414d10028013406002d010004401d0007c83c81e20ef07403141700b6057f6b07f03f0102041d5c0ce05d02b815809c04801bb901a80cf06603141600a9050024411c084fd070830417c0b805001032e871423c0d4049824007c03b010007c033e00c805b02b0138098049824009e03f01e00ec04001f0077141900b6056027013009304801d80bc05c01f00f0076026010007c01dc505b0270130093048017807c03b00f80438a0e106682bc152093048f142740ee07603ac1940ba01f00f007603700d7141900b604f027013009302f00f807603600f8033fc1e20ee070833c18a0b0054824f8a0930274041fe0e4067832417c0bc05602a412603ac105f02b815809301d7c038018a0c104982400c2041010fc038418a0c10548274126090,0x17df176c16d41698164f160315ad1571152514db1485144613ef13a5134212ec12a2123211e6118f110410b8106e100a0f8c0f290ee00e630e0c0dc00d900d3a0ce30c730bf60bc60b620b000ac40a9f0a7c0a1809cf0986094708f1088d080f07d0076a06e0068a05fd053f045903ce037702df023a01ca01a7011c00d300630000) else (0x7102020fe078038018209804980838a0fc056027013009303e01c407603001480800230006082f817809304801e00e204001880a7f81c00c804c024c10007e03c8178052020008f141f00ac04e026012609003c01c40600290107e83e41c80c105f02bc1500930207141f00c105b82bc1270006082f81780af0548102000fe07e83e41c80e106282f01740b805b024f8a10107e03c41820af04f024c03d97438a0e004982000fe07d03c8184076037eac703358197438a17004001e40e206402780c0053fe0f1072038419e0c505782b412797438a16007c024c1000610105801f009304001840bc04f0268114040019e285801f00e504982000c205e0240083f816c0ac049810407e02cfe07c02d812607802080ff8a17e07f03e01c00b604982000c003eff07083781800a904f024c120080037010407c038010807afc02f815e09302080f6fc08003f81e80d605e02780fb3c15209303081040439e0a904981e00835f8282093037017807c030017808003e01900700133c12604101cfc833c126041cba17007e024c0e204101874038b95f825c093032013c07c03701800bc00940060018408203e01e00e0061ab819e0930388104063fc0f9067824c0e0041fc04e024c08203dfe0780380126081020e403141780b80500274127fc0f00640300138093030810407c0300148084011f20e104f8264127c08d8611e06d03580bc04f01f008003e01d00c803a000ff07e83d015809301d71425c0ff057027c12609003880f80600108f024c12005e02a00f806e02000f804001c004ff07e03e41c80e1067833018a093e284b82500e505b02b815009e04980e00612e033813c07c03001780a401df20f1070033c126041e004e0260126041010f141fc0e0049817ff81c00c005b02b813c093040010407c021bf014108003e41e80f10560270126090028010406002901070033c1740b605702b015009e04982000e00410187003001740ae04982000c004101e00c0053d58e066b02fc871425c0b605701c809e03e01800bc05a0120070012bf0440114086042014009e03001680a40400110027e03801580930408104059fc0e004982401020410086c307f024c0be04f00fc001f20f4078838416e09904982435795f822209303701500a004f01f008003e01100700132e95f838a09301f00c004001f00e804401c004cba09c04c024c082037018008003e01c008803a000f907a03c4192099fd07883b81c80e10680314160093e285f81fc0f8066024c10005e02780f800bb0838a0d4,0x1ccb1c5a1bb51b2a1a9319fb198b194118ea185217e1175416ad163d15d7154c14ce1478142213a412e6129a123611ed11b1110a10db10ac10530fb90f550f090ec00e840e3b0de50d410d050c5e0c070b7c0ae40a7409e90985093c08f308b6082c076b06c7063d056204bb0465040f03c30352029e0204016a012000b000250000)) else (if page < 26 then (0x4001fc0fd07c83701b40c105d7c83c41dc0e406803141820b0049f141fc0fc06082ec15e093fe075830415e09301d7f03801820a40498204083820af056824c075ab838a09c02f013c08203b01b808003e019e284781c009302080dc03e0190077883901c20cf062830415a093c104c824f2e03f01c00b805b02b815809c049824010203e01de5c08882e815c0ac032013c07603700e8048022004d5e0fc0780380126081d5e0f8078024c102041e283c01c80b604e024c12007001f00ec06002f00ff0033015c09e04e024c12005e02780f807602e0104400a002f014808002200e0047802b813809304800c4039f80f9078030415c09304801040410005002080f8078038018007402200e0047e02b013809304801f00dc05001f00ec05e020008803bf01e00c805b02b815809304802000a003b0178043fc1820ae056024c075fe0f1072033c1820a9049f141c00930480146e008003881b80d8050014c001e40e807103701b00b004902280e00610007903b01c40d806802c013c061c506082ec1700b7049ff038015c0930300102d815c09e04980fc077e00e006602b815809e04e024c12006002780f8076020f004981e40d406902280a6f01740b005702b414808c0457803801900ae0560278138093048018009e03e01d80838a0f0070032015c09304802000d805e02800f8076030010007c03bfe0f0070033c1900be05b02b815809e04e024c12003b010007a000ff07d03e01bc0d605f02db8a0ce057024c120061017003bf815c09e049807ab8126090027807c01ff00c105f82d812608002f010407601f00e803ba083f01f009304081ff57839018a0c105f02f01700af04982040f2061e283f01f00e006602d8138093048012007602000ff1412609004001f40c205e01f00ec04001f00ef141fc0f807002d813809301f0080039c406403141780b8049e40314126090027811403e00fe283f815e09e049807b8a0cc064030417c0b005782a813c09304801f408203e01e00b403a01a0044001fe0ee06f030417c0b805802ac114040ee05f02e816c0b005782b01500930476e03401900c505d02b01560930465b02b812607f01f80dbf41f20f107203141820ba058024f8a0fe078033c1820af04c024ff41f20e406082ec15e0930207141fc0c105b82bc12603a8003c01820be057824c12007002481000740200076782bc12601ef9078833c18a0c1058024ebf058412603b01b808003a019008801357824c10006102f01500a003b01b808003a019,0x1c8b1c271bb71b601b171ac11a8519f8198719241902185b17b41768171c167715d3156f151914a9141f136e12ca1281122b11ee1197110d109d1053100a0fc10f100eba0e570da60ccd0c020b9e0b3a0afe0ab50a1e09d20938089307fb077d073306d0068605930508048b041b03d2036202fe029b0244019f0170011a009a0000) else (0x3e41e20e406082a4127c00c1054824c082031f00700304152093020fc03801820a904982000c20410187c030415a0a9049c441f00b60560278126080030810407003001070030415209f0498107041520930208087f81820a9049c001e20ee07083141600a9049f142000c105e02e01600af050027012608003f817808203c01d808003fc407f03f01820b0049e5d2e807141fc0fc072030413809304001fc0fa05401d62830415c0ad054824c082020e283f81f00e006082f812608002080f80780300107e8304152093ff07e83c01dc0e106082e013809302000fb2e84001fe0e106082f017009c04981c408003e01d80771a04001fe0ee06f02d813c09c04c024009e03e01dd7e08f824c09e03b01b80c004001d00c8046e802e01380980498140076037018008803a01900880380090007c83d01c20c9054e082f015809f04e824ff41c00c105f02e01600af050027c127c50b0033812608003081600a0020b005001c00c004001900a004401c008e2833816c093048018406c00ebf20fe057024c081c507f030415e09302080fc03fabc38a09304001fc0e206102f014009a03e01800bc04000ee283e01e00e4066030416c0ae056027813809303080ef57071416c0ac04f027013005e02400ef2e87141c80c104f024c0f207103080f807602fff06f02f81740ae053824f04126091d5e0fc07c03c01900b6056027013009303081780a0020fa07a03881b00c205e028008003bfe0c1055024c075c5064027812602f007cb80dc03e01780a805200ed5e0ba05b024c0fc06e02280f807603701780b4052019,0x124211f911b0116710f710bb10230fda0f9e0f6f0f0b0e250ddb0d270cc40c1f0bf00b660ab20a0b097e08bd0873082a07ad073c06c0065c061d05b904f8044603c6032c02d602b4020001910155010b00b40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1705 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9532 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x202001000000002000002000008000000000000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9533 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9533 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9533 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9533 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9533 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9533 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9533 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9533 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9533 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9533 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9533 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9533 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9533 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9533 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9533 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9533 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9533 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9533 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9533 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9533 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9533 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9533 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9533 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9533 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9533 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9533 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 41, refAt (1664+i.val)<9533 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1705) : refAt i<9533 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9533, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1705) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9533, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1705
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ab83c280aae0a6e02ab83c380aae101602ab867380aae0bf602ab83dc80aae0d5e02ab830a80aae02b608c68103c1214040f0d410103c2dec040f053f0103c07a4040f05470103c1234040f0a550103c3434040f04c90103c09ec040f02670103c181404c9015186a08054616f60151829f8054603d2015182a38054608820151823f805460632015182468054608fa01518242805460d16015181448054614a20151812580546088601518240805460a36015180ec8054614aa0151868680546043201518103805461376015180a880aae04f602ab81338099202a301510155c3504055701e10155c076405570cd30155c2dec0557053f0155c07a4055705470155c0864055702070155c247405570cc30155c11dc055706030155c14e4055705350155c14c40557052d0155c14a405570d0d0155c33b405570bc70155c116c0557068b0155c123405570cd10155c0a24055706350155c0ad4055703010155c0b9c055704850155c295405570b890155c34cc055704690155c12040557047f0155c333c05570cbb0155c19cc05570cb70155c2dcc055706830155c32bc05570b930155c1a3c055702ab0358c1ee40d630d2d0358c14bc0d6305330358c2c1c0d6305370358c053c0d630ce70357405461a82015180f08054603b2015186698054616f60151829f8054603d2015182a38054604320151810380546123a015186618054608ee01518301805460a720151829a805460a6201518296805460a52015186868054619da015185e3805460d16015182468054619a201518144805460c6a0151815a8054608820151823f8054606320151823e80546090a015185288054604960151818080546088a015182e4805460de2015181738054614aa015185c4805460d0e0151831e80546060a0151817c8054604f60151866780546196e0151865780546172601518347805460f72015183588054602a2081580a7820560fb2074b819c81d2e10b6035c8347c14fc0d1f0ce301d44124e199e049382568124e197203628144c350405130b7b0144c14fc051301e10144c076405130cd30144c1724051304850144c07a4051305470144c123405130a550144c0c6405130d330144c11a4051304830144c122c051302890249c1254092706e90249c124c1391068b822181a2e19da068b822081a2e1a1a068b832281a2e1a82068b85bd81a2e0a7e068b80f081a2e03b2068b866981a2e0b92068b824281a2e03d2068b82a381a2e091a068b852a81a2e0632068b869981a2e08d2068b824181a2e0902068b823f81a2e0d1e068b837781a2e0916068b824c81a2e0dd2068b824981a2e1392068b855c81a2e16ba06728249c086c09270207033d412361a82048d85bd812360a7e048d818c8123608d2048d86868123619da048d8221812360882048d82438123609d6048d824981236091a068b832281a2e0d16074b834781d2e03b206ee80f4c350403d30b7b00f4c14fc03d3031900f4c11a403d30d0d00f4c33b403d3044300f4c110403d301e903a5c13ac0e97049303a5c12340e97050d03a5c19140e97021d0345407a61a6601e986a2807a603d2074b84e181d2e1a86074b867681d2e1a82074b85bd81d2e0e960815829f82056171208158686820560c060815829c820560a6a081582988205609060815823f820560902081583ae820560efe081582618205610c6081581738205603b2081580f082056043a0815811782056119a081586698205612d60815847882056082a081580628205602ae0815845d82056066a0815840c82056102a08db80828236e002a08db80a38335a10c70d450431c07a410c70d0d0431c111410c704430431c350410c70b7b0431c14fc10c703190431c2e2410c703170431c0c6c10c704c90431c138c10c70d430431c34cc10c709e10431c218c11b708db0549c336c152708b10549c07f415270abf02c64236e1a8a08db84f08236e1a6608db80f48236e138608db86a18236e19da08db86a08236e16f608db83a58236e0a7e08db85c48236e063208db86868236e0c0608db829c8236e0a6a08db82988236e090608db823f8236e090208db83ae8236e0efe08db82618236e170208db86a48236e128608db846d82a4e19a60a9384b582a4e018a0a9380ab82a4e11760a93819a82a4e10320a93840a82a4e020a0a93800a82a4e028e0cd6846dc351411b709e1046dc218c11b70d0d046dc111411b70443046dc350411b70b7b046dc14fc11b70319046dc2e2411b70317046dc0c6c11b704c9046dc138c11b702bb046dc07f411b7058d046dc2c0c0a1108bb8686822ee1a8a08bb80f4822ee1a9208bb84a1822ee1a8208bb85bd822ee0a7e08bb818c822ee170208bb8699822ee138608bb8264822ee171208bb8669822ee117608db81d48236e19c60378845dc31241177052f045dc14ac11770751045dc149c11770757045dc291c1505086386998218e1a8a086380f48218e1386086386a08218e0992086386a18218e19da086385bd8218e0e960863829f8218e0632086385c48218e062e0863818d8218e1a1a086383018218e0a720863829a8218e0a62086382428218e060e086385308218e1a6e086386698218e12d60863866d8218e1262086382e48218e1702086380628218e173e086380688218e02ae086383c38218e15d6086384058218e18920863845d8218e0bf6086382978218e15260863846d8218e0c2a086383a98218e0ea2086380ba8218e10c6077480f4c350403d302bb00f4c2dec03d3053f00f4c0c6403d301e905d6c2eb41a7f04f9069f435161a860d458676835161a820d4585bd835160e960d45829f8351617120d458699835161a1a0d458261835161a8a0d4b86a68352e1a9e0d4b85d68352e1aa20d4b826d8352e1a960d5381f28354e076e0d5384108354e065a0d53853d8354e08420d5380548354e00260d5380628354e01960cf085d6c07a4175b0d4105d6c2dec175b053f05d6c11a4175b0d0d05d6c33b4175b044305d6c1104175b04eb05d6c19141759) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x68382a381a0e05560683813f81a0e19860683822081a0e08fe0683818c81a0e091a0683823e81a0e08860683824081a0e0d160683814481a0e0a360683824281a0e14a20683812581a0e040e0683830181a0e0a720683829a81a0e0a620683829681a0e0a520683868681a0e19da068385e381a0e19a20683865d81a0e05f20683866781a0e05e2068382e481a0e05ce0683869981a0e08d2068380a781a0e02a6068380ad81a0e0d06068f829781a3e19d6068f834781ac60a5606b183a881ac601e206b1829381ac619aa06b185ea826b20d0705330341c14dc0d070ce70341c1a0c0969068f829781a3e1472068f868281d420d070b890341c180c0d0705390341c14d40d0705310341c14b40d0705290341c14cc0d0707850341c14dc0d0706d90341c2fdc103902ab868680aae1a8202ab85bd80aae0a7e02ab80ec80aae088202ab823f80aae063202ab824680aae08fa02ab822180aae090202ab834580aae051202ab828d80aae03d202ab82a380aae090a02ab852880aae049602ab810380aae199e02ab866880aae0c6a02ab823480aae088e02ab822680aae02a202ab822f80aae053e02ab815a80aae060202ab817880aae03c202ab866980aae05ce02ab852a80aae171202ab869980aae19da02ab830180aae0a7202ab829a80aae0a6202ab829680aae0a5202ab831f80aae05da02ab80ff80aae041e02ab82e980aae1a5a02ab85e380aae197602ab829780aae16e602ab829980aae11da) (ReplayFast.packedGroup 0 0x68380ec81a0e1a82068380f081a0e19a6068385bd81a0e0a7e068385c481a0e03d2))))
def a0 : List (Nat × Nat) := [(168,0x3201820bd05882a4148093), (244,0x6082a4126041), (259,0x7083341940c606082b8152093), (324,0x3a41ce0c105882a4148093), (341,0x3781900c105882a4148093), (582,0x728304152093), (585,0x38a17007803801900ae04e024c12008003601a00bc03e01d80c004001f), (833,0xb883201820b10548290138093), (837,0x3a01900c105882a4148093), (933,0x2200c804e026012604f018007c038011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d984938076619a601d980fb807660b5e01d9831681872038701e900e1c2d5c03870d0d00e1c2a0c0387009f00e1c350403870b7b00e1c14fc0387054700e1c123403870cd100e1c34cc0387046900e1c33b40387044500e1c17240387015100e1c2d040387047500e1c113c19790151853c8054614de015181fa8054614860151844180546071a0d28804fc3504013f0b7b004fc14fc013f01e9004fc151c013f048d004fc3344013f0485004fc2954013f0b89004fc34cc013f0d0d004fc1124013f0445004fc0b4c013f0441004fc112c013f02e7004fc0764013f01e1004fc334c013f05c9004fc027c02a304b700a8c189c02a30b0100a8c054403870ccf00e1c070c040f01ff0103c09fc040f04ab0103c1b2c040f02d90103c08b4040f02cf0103c18f4040f03110103c081c049705370125c2344049707610125c1d64049705330125c14bc0497052b0125c1d4c049705270125c1d5c04970a830125c29bc04970ce905d24081e0a7e020785c48081e0f0e020784058081e19ce020783a28081e0bf60207830a8081e0836020781078081e076a020781d28081e016202068107c2e24041f03190107c0c5c041f00dd0107c24940dbd020781948081e074a0207852380e5a03870d0d00e1c350403870b7b00e1c14fc0387015100e1c333c03870d3300e1c027c038704b700e1c11140387044100e1c07840387062700e1c2c04038702ef00e1c076403870cd300e1c0b9c038701e900e1c151c0387048d00e1c334403870b8900e1c33b40387060300e1c14e40387053500e1c14c40387052d00e1c14a403870cc300e1c2f1c03870cc100e1c2dcc03870ce100e1c344c0387078700e1c202c03870ce700e1c17ec0387061500e1c05540387037500e1c329406bd0155808980556027a0155825a8055602b604b880a8c34cc02a3047f00a8c120c02a30d4100a8c2dec02a3053f00a8c027c02a304b700a8c111402a3044100a8c343402a301e100a8c189c02a30b0100a8c19ac02a301d900a8c121402a301e900a8c151c02a3048d00a8c295402a3031900a8c132402a302bb00a8c09ec02a308ad00a8c09a402a30b7700a8c181402a3024100a8c083c02a3026500a8c18f402a3049f02b14027e1a82009f80f08027e03b2009f86698027e05ce009f85bd8027e0a7e009f80f48027e0a8e009f82468027e19a2009f82428027e14aa009f85c48027e0632009f82348027e1a1a009f86768027e0c06009f829c8027e0a6a009f82988027e0a5a009f82948027e0882009f823f8027e08fa009f804f8054608b2015180a88055609920155815d8055604f6015583a6805561986015585e3805561a5a01558297805560a66015584bd8055611da0155829b805561016015583dc805561a5e015584cd805560f8a0155818f80556103e015584f780556181a0b0680a8c027c02a301c300a8c117402a3045900a8c110402a3047f00a8c350402a30b7b00a8c14fc02a3031900a8c123402a3047d00a8c078402a301d900a8c334c02a305c900a8c07a402a3054700a8c2e2402a30d3300a8c11a402a30d0d00a8c33b402a3048300a8c120402a3044900a8c112c02a3067300a8c054402ab01ff00aac09fc02ab0d2500aac12ac02ab06cb00aac13d402ab056700aac08b402ab025f00aac096c02ab064700aac32d402ab068500aac126c0dd1015182408054608fe01518676805460ce601518686805461a82015185bd805460a7e0151866780546013e01518220805460632015182468054608fa015181788054603c2015180ec8054619a6015181738054603d2015182a38054619a2015185c4805461a6601518234805460c060151829c805460a6a01518298805460a5a01518294805461986015180a8805560c86015585e3805561976015585b98055602aa020786858081e0a6e020783c18081e0a66020782978081e19d6020782958081e0ea2020782938081e19aa0207848f829e202ab009f00aac117402ab0d4100aac11a402ab02b504f3405461a82015180f08054603b2015186698054616f6015186618054603860151822e8054608b20151829f8054603d2015182a380546091a015186688054608d201518686805460c060151829c805460a6a015182988054616ae01518478805460a4e01518116805460a56015182ae805460c8e01518297805460a660151829b805460f0e01518405805460e8a015182fd805461a2205de804fc1104013f047f004fc3504013f0b7b004fc14fc013f0319004fc1234013f047d004fc1114013f01e1004fc0764013f0cd3004fc1724013f06f1004fc0b9c013f01e9004fc151c013f0cd1004fc1214013f0a55004fc0c5c013f0d33004fc11a4013f02df004fc3434013f0ced004fc180c013f0539004fc14d4013f0531004fc14b4013f0481004fc1134013f0443004fc111c013f068b004fc0a24013f0a51004fc146c013f0635004fc092c013f02b5004fc0544013f045f004fc0a7c013f0207004fc333c013f02ab004fc09fc013f0cc3004fc0ab4013f0235004fc19ec013f0643004fc0c44013f049b004fc2d5c013f0527004fc22e4013f052b004fc157c013f055d004fc105c013f052f004fc0fec013f0067004fc14cc013f009f00aac14dc02ab01550249c1e1c09270aeb0249c202c09270ce70249c26840927054902e240ab61a8202ad80f080ab603b202ad866980ab616f602ad829f80ab603d202ad82a380ab6055602ad813f80ab6198602ad817c80ab6088202ad823f80ab6063202ad824680ab608fa02ad822180ab6090202ad834580ab6051202ad828d80ab6090a02ad852880ab6049602ad810380ab602a202ad818080ab6088a02ad82e480ab60de202ad817380ab619a202ad852a80ab61a6602ad823480ab61a1a02ad867680ab60c0602ad829c80ab60a6a02ad829880ab60a5a02ad829480ab6041e02ad81568124e0ba6049383438124e178e049381828124e0d060493824981a3e19ce068f867581a3e0a6e05328249c333c092704930347c12b406f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20782218081e040e022d868a808b603fe022d813f808b6046e022d8687808b608b209468103c14fc040f03190103c22fc040f028f0103c0a74040f06ef0103c1a34040f04bb0103c091c0e3501e1804f807861a8201e185bd807860a7e01e1818c8078608d201e18221807861a9201e185d380786056a01e1845f80786053a06ee80ecc07a403b30d4100ecc249c03b30cd300ecc07dc03b308fd00ecc0ad41a9101c386a08070e16f601c3829f8070e03d201c382a38070e091a01c386688070e171201c386998070e1a1a01c382228070e088201c3829b8070e11a201c383ac8070e0a6601c382978070e0a5601c383a98070e0ea201c382938070e150601c385ab8070e002a01c382c58070e0386) (ReplayFast.packedGroup 2 0x45b0b890116c0c64045b03170116c0374045b092503e84081e1a66020782228081e0882020786868081e08fe020786a08081e16f60207829f8081e0632020782468081e08fa020780f08081e0c4e020785808081e03b2020782e48081e013e020780f48081e0a8e020786688081e08d2))))
def a1 : List (Nat × Nat) := [(79,0x6082c4152093), (168,0xba00fc05c02701300930280134076037018004401c004), (170,0x2000fa07103081780a004f02680c005e020), (225,0x1ab81980c105702a4126050), (236,0xc105702a412603a), (240,0x1920c105702b4152093), (259,0x4001980c105702a4126061), (263,0xd5e1c504981f40f40710308134078020), (278,0xd5e1c504981f40e80710308134078020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb57003dc349400f70527003dc156c00f70cc3003dc157400f7007b00e1c291c19a901c18002807060e8a01c186a08070616f601c1829f8070603d201c182a380706091a01c18668807061a6601c186738070602ee01c1868680706199e01c185c48070619da01c18301807060a7201c1829a807060a6201c1826180706038201c383a38070e064a01c3853b8070e0eb601c381ab8070e124a01c380278320203830d3300e0c00140383078700e0c17ec0383061500e0c350403830b7b00e0c14fc0383012100e0c12dc03830b8900e0c07a40383054700e0c123403830cd100e0c202c038307b900e0c1d1403830ce700e0c05dc03830d0d00e0c333c03830ced00e0c17fc03830cd500e0c0054038301c100e1c0ecc0387039500e1c02c4110d01c182428070615d601c182a4807060f0e01c185c480706063201c1818b807060c0601c1829c807060a6a01c18298807060a5a01c182948070601b201c1806b80706119201c1849280706029e01c180ad80706155a01c18463807060092081c8002c3504000b0b7b0002c14fc000b01770002c1724000b01210002c0bc4000b0d0d0002c333c000b01e90002c151c000b048d0002c3344000b0b890002c33b4000b02d30002c14dc000b08d10002c1d84000b07830002c14cc000b052f0002c14ac000b07530002c1d44000b05270002c29e4000b0a830002c2d5c000b0a6f0002c00140383001500e0c33a403830b4104c2403be1a8200ef85bd803be0a7e00ef80bb803be0b9200ef8221803be19da00ef8220803be1a1a00ef8090803be096e00ef8322803be05e200ef8667803be013e00ef80f4803be0a8e00ef8246803be19a200ef85c4803be1a6600ef8234803be05a600ef818a803be056a00ef8102803be149a00ef822c803be047200ef816c803be038200ef80778070e0a6e01c384688070e0ec201c383c18070e0a6601c382978070e0a5601c383a98070e0ea201c382938070e19aa01c3853c8070e16ae01c385378070e19d201c385a081eba01df01c10077c027c01df04690077c07a401df0d410077c081401df0b7b0077c14fc01df01210077c12dc01df04430077c33b401df04410077c343401df06450077c151c01df048d0077c334401df02b50077c293401df04590077c08e401df02d90077c0c5401df01770077c333c01df0b890077c0c6401df03170077c34cc01df07870077c202c01df07450077c17ec01df07b90077c185401df05df0077c070c01df0d0b0077c03bc038f092500e3c035c038f074700e3c0ecc038f039500e3c02c4110d01c382468070e03d201c386a08070e16f601c3829f8070e0c0601c3829c8070e0a6a01c382988070e16ae01c386928070e0a4e01c386618070e0a5601c382ae8070e1a22052e80e0c027c0383046900e0c07a403830d4100e0c081403830b7b00e0c14fc0383012100e0c12dc0383044300e0c33b40383044100e0c34340383064500e0c151c0383048d00e0c3344038302b500e0c29340383045900e0c08e4038302d900e0c0c54038302f100e0c34cc0383060300e0c135c0383064300e0c2d5c0383052700e0c14ac0383098b00e0c14bc0383053300e0c1e140383053700e0c1e1c0383080b00e0c1d14038305fb00e0c31940383061500e0c177c0383016f00e0c103415ed01778221805de19da01778220805de1a1a017786a0805de16f60177829f805de02420177825b805de0c8a01778667805de013e017780f4805de0a8e01778246805de19a2017785c4805de08d201778301805de0a720177829a805de0a6201778296805de090a01778493805de1a0e017780ec805de08de017780fb805de103601778382805de038e0177826b805de0472017784c0805de062a0177815a805de14a201778321805de06220177817f805de0382017785ab805de0d1a01778293805de0ab601778180805de0a5601778297805de0a66017784cf805de0a6e017782f8805de12e6017783c3805de101601778573805de0286017782f3805de084a07ec8090c123402430d410090c2dec0243053f0090c07a4024305470090c0c64024304410090c11fc0243047d0090c070c024301fd0090c048402ef092700bbc33d402ef046f00bbc2e1c0e09012186a08048616f60121829f804861712012180f4804860a8e012180e180486190e012185968048609ae012180fe8048608820121823f804860632012182468048608fa01218177804861a6601218234804861a1a012186768048602420177829b805de0a6601778297805de0a5601778293805de1506017785ab805de148601778321805de194e01778689805de056a08ae8090c350402430b7b0090c14fc02430b890090c07a4024305470090c070c02430c870090c2cb4024304d70090c11040243047f0090c0c640243048d0090c11f4024302ef0090c343402430ccf0090c3344024303170090c34cc024304690090c33b4024306030090c14e4024305350090c14c40243052d0090c14a40243044d0090c1114024304470090c1e1c0243080b0090c339c024307450090c17ec024305f70090c18540243041b0090c0784024300dd0090c044c024307d10090c083c024304b50090c0ffc024304090090c0c2c024301770090c0484040f0a3d0103c204c040f0be90103c189c040f0a210103c2c04103901e1829f807860c0601e181da807860f0a01e18059807860a5e01e18652807860a5601e181af807860a4e0b5680e1c11040387047f00e1c350403870b7b00e1c14fc0387031900e1c12340387047d00e1c343403870ccf00e1c07a40387054700e1c334403870b8900e1c34cc0387046900e1c1114038701c300f0c1e1c03c3080b00f0c339c03c3074500f0c17ec03c3061500f0c076403c3041b00f0c0784040f06270103c2c04040f0207010fc0ad4043f0205010fc3454043f05df010fc2474043f043f010fc0b64043f021f0116c2724045b02db0116c08b4049703290125c0e94049703970125c0d7c04970b410125c051c0497000f0125c2684111d) (ReplayFast.packedGroup 4 0x77c350401df0b7b0077c14fc01df06030077c33b401df0d0d0077c121401df01e90077c151c01df048d0077c295401df00050077c09ec01df04c90077c076401df0b890077c0aec01df0cc30077c110401df047f0077c0c6401df047d0077c1d3401df0d2d0077c14bc01df0cd10077c14cc01df05370077c202c01df099b0077c1ee401df08ed0077c25ec01df05390077c14d401df05310077c14b401df05290077c2f1c01df03570077c207c01df0cdd0077c1f1401df031f0077c1d2c01df0d050606401ee0886007b8676801ee0882007b8686801ee0c8a007b804f801ee1a82007b85bd801ee08d2007b83c4801ee0dde06368002c027c000b0d410002c2dec000b053f0002c07a4000b05470002c1234000b0cd10002c34cc000b04690002c3434000b0ced0002c1214000b04430002c1104000b01210002c12dc000b06450002c001400f7044f003dc352400f708b7003dc2eac00f70789037740016013e000586a08001616f60005829f8001603d2000582a3800161a1a000586768001601de00058002801ee03fa007b826b801ee18e2007b8396801ee08ee06428002c05dc000b0d410002c2dec000b053f0002c0484000b04b70002c3434000b0ccf0002c07a4000b05470002c1234000b0cd10002c2e24000b0d330002c180c000b05390002c14d4000b05310002c14b4000b0005003dc1e1c00f7080b003dc339c00f705fb003dc185400f701c1003dc11dc00f7))
def a2 : List (Nat × Nat) := [(2,0x700304152093), (61,0x3e41900c105702a4148093), (119,0x1900c105702a412601c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0d0090c33b4024306030090c14e4024305350090c14c40243052d0090c14a4024304850090c2f1c024301c10090c04840387092700e1c2bcc038709f500e1c11bc038709c900e1c1434038708b100e1c29440387054700e1c0a7409f501c18301807060a7201c1829a807060a6201c18296807060a5201c186868070619da01c185e3807060a7e01c185c480706062e01c180028070609b201c1826180706103e01c181b780706150e01c181b980706105201c1819d80706081607bc8090c03bc024301d50090c05dc024306030090c14e4024305350090c14c40243052d0090c14a402430d0d0090c33b402430bc70090c0774024302e70090c2dec0243053f0090c2e24024303190090c0c5c024301fd0090c121402430c9f0090c046c02430a610090c0484038305cb00e0c0d0c0383035900e0c0e44038303b300e0c040c03830023051f405de08320177820b80d52024304410090c11fc02430b7b0090c14fc024303190090c0b9c024306030090c14e4024305350090c14c40243052d0090c14a402430d0d0090c33b402430bc70090c2e24024303170090c327c0243011b0090c11f40243012100bbc02cc02ef000500bbc136402ef040b00bbc131402ef048100bbc05dc03830d3100e0c09dc038309a900e0c08bc0383067700e0c164c0383065d00e0c0bcc038302f900e0c2e4c0383011900e0c1b5403830ce500e0c293c038300c70062405de000a017785bd805de0a7e0177818c805de098a01778223805de089a0177822f805de016601778220805de08fe01778301805de0a720177829a805de0a6201778296805de0a5201778686805de19da017785e3805de17120177818b805de193e0177808d805de08fa017782e4805de09b201778241805de139201778458805de0a8e0177813d805de04ce017783e3805de0c7a01778696805de061a01778150805de0dd201778297805de094a01778181805de0a66017784cf805de11da0177817b805de0a6e01778479805de0be20177802e82e52024300b30090c2dec0243053f0090c2e24024303170090c0c6402430d0d0090c327c024305c90090c180c024305390090c14d4024305310090c14b4024305290090c33b402430bc70090c0014024304d90090c120c024302eb0090c11e40243021d0090c0864024305470090c14740243027b0090c0bdc0243063d0090c18fc02430d2d0090c1ba40243030d0090c14bc024303030090c14cc0243099f0090c23b4024305370090c23cc024305f10090c01741729011b85c48046e0632011b80028046e09b2011b86868046e19da011b82778046e0b9e011b82868046e1292011b84af8046e12aa011b81758046e08f2011b863e8046e1152011b80828046e1206011b809f8046e07f2011b81af8046e00de08568077c2dec01df053f0077c0c6401df01fd0077c001401df04d90077c343401df0ced0077c180c01df04410077c11fc01df07bb0077c03bc0237047d008dc27e40237095f008dc173c0237050d008dc1cec0237052f008dc104402370003008dc0bac02370475008dc11bc0237052b008dc1d4c02370955008dc249c02370527008dc006c023708970537403be0c0600ef829c803be0a6a00ef8298803be0a5a00ef8294803be1a1a00ef8676803be03fa00ef83dd803be178e00ef85bd803be0a7e00ef85c4803be000a00ef826c803be090a00ef8222803be088600ef8277803be14c200ef804f803be05f200ef813d803be0a8e00ef8271803be0b1a00ef8284803be05c200ef8379803be00f600ef8245803be092e00ef833d803be062200ef80778046e08f2011b85798046e04ee011b83878046e054a011b85da8046e1396011b83708046e12a2011b830f8046e08ba011b81548046e0c52011b81668046e0232011b86728046e0fca011b85c68229a0233053f008cc14dc02330533008cc14bc0233052b008cc1d4c02330527008cc29e402330cf30538403be16f600ef829f803be04f600ef82a3803be090a00ef8530803be063200ef80fe803be000a00ef826c803be1a1a00ef8241803be0dd200ef8237803be038a00ef811d803be160a00ef84a6803be050200ef848b822c2013f0b7b004fc14fc013f0b89004fc0c64013f0317004fc07f4013f0005004fc3434013f0445004fc110c013f063f004fc01ec013f0509004fc1994013f04e3004fc0c6c1931007b824c81bca000b0d0d0002c33b4000b06030002c14e4000b05350002c14c4000b052d0002c14a4000b04850002c120c000b04810002c1114000b04690002c34cc000b0d410002c2dec000b053f0002c0c64000b0b890002c07a4000b05470002c1234000b0a550002c3344000b009f0002c001400f704c9003dc0aec00f7027b003dc01ec01df01fd0077c321c01df07070077c2a1401df04a70077c1eec01df06cd0077c326401df063d0077c18fc01df09270077c0b3c01df025f0077c096c01df045b0077c0bac01df04f50077c2f1c01df05850077c1ba401df049b0077c0c3401df04990077c0b7401df06ed0077c30b401df0d270077c1a1401df0b970077c0bdc01df0d2d0077c2e5401df052f0077c046c01df01190077c14cc01df08ed0077c204c0a6d007b86a0801ee16f6007b829f801ee03d2007b82a3801ee000a007b813d801ee0576007b8264801ee013e007b8242801ee091a007b852a801ee0632007b8699801ee08d2007b8686801ee0906007b8222801ee0886007b823f801ee0c0a007b803d803be096e00ef8456803be04d200ef8122803be048200ef8123803be0d1a00ef8132803be0dde00ef82458158a00f701d9003dc350400f70b7b003dc001400f704c9003dc330c00f7053f003dc07a400f70547003dc09ec00f702bb003dc027c00f7048d003dc334400f70485003dc295400f70b89003dc0c6400f70469003dc343400f70ced003dc110c00f70441003dc11fc00f70645003dc11f400f7074d003dc34b400f7052f003dc14cc00f70537003dc202c00f700ef003dc34bc00f70459003dc01ec1499) (ReplayFast.packedGroup 3 0x1c182208070608fe01c1838680706063201c182868070608fa01c1860080706171201c1807780706193a01c1860880706062e01c18301807060a7201c1829a807060a6201c18296807060a5201c186868070619da01c1809080706178e01c1824180706090201c1867a8070603aa01c182e480706047601c181198070603f201c1818d8070613c201c1808c807060cbe01c183c3807060f9201c182fd807060eee01c1833b807060e9201c186378070617420d3c8090c1834024304770090c06fc02430c3b018c403be1a1a00ef80778048603aa012180908070608ee01c180df823c2024300050090c2dec0243053f0090c0c64024300ef0090c0754024304c50090c0774024302e70090c07f40243))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31900e1c14340387047d00e1c2e240387031700e1c03bc0387060300e1c14e40387053500e1c14c40387052d00e1c14a403870d0d00e1c33b40387012100e1c2f1c0387048500e1c120c0387048100e1c08ec0387023300e1c07cc038701f900e1c25640387031b00e1c197c038707c900e1c19dc03870c6f00e1c22c403870a5f00e1c09bc14c5) (ReplayFast.packedGroup 0 0xe1c11040387047f00e1c1c340387))))
def a3 : List (Nat × Nat) := [(2,0x304152093), (61,0xf705b02a014e086), (79,0x2000ff07703781820b805802bc13c093), (119,0x10007f83841900c105c02bc13c093), (140,0xd5c0b604f027013005e0278104076020), (141,0x1c507803941900c105c02b013809301d80c004000e), (144,0x1c20c806082e013a093), (187,0xac04e024c07a03b), (224,0x4001c20c806082f01700af056828013c093), (225,0x4001c20c806082f01700b0057828013c093)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ef0034c073400d305470034c001400d304d90034c343400d301c10034c077400d302c90034c1eb400d304750034c253400d304790034c06f400d308df0034c249c00d309e10034c048400d30ced0034c16ec00d309dd0034c103c00d30b890034c112400d3044b0034c07ec00d3069b0034c0b3c00d304ab0034c0be400d304c90034c130c00d306d50034c073c00d300c70034c060400d300650034c01bc00d301d30034c01a403b30a8900ecc0da403b300a500ecc064c018901d382618074e0eae01d381cb8074e073e01d3853f8074e0a5601d382778074e014a01d380c98074e17fe052e8034c077400d300050034c136400d3040f0034c0c5c00d30d0d0034c120c00d3047f0034c120400d3075d0034c121400d3044d0034c112400d303f90034c2b1400d3088b0034c215c00d306bf0034c0b8400d3006900e9c0b7403a7042d00e9c0c0403a7043300e9c1c9c03a7066500e9c177403a7071700e9c168403a70ba300e9c275403a7030700e9c32ac0a3d01cf83e98073e0d5201cf81ae8073e001e039480e6c150c039b046f06504070601de01c1822480706089601c180fd807060d3601c1816780706099201c1847780706024201c180028070609b201c186868070619da01c185c4807060a8e01c18207807060b7601c184a880706038201cd81758073608de01cd823c80736124e01cd846680736138601cd86398073613aa01cd80628073602da01cd85fe8073612a601cd84a780736020a01cd836a833620383000500e0c136403830d0d00e0c03bc038308ef00e0c151c0383095100e0c048403830ced00e0c16ec0383040f00e0c11240383044b00e0c07ec0383069b00e0c0b3c038301bd00e0c13240383044d00e0c11040383047f00e0c143403830ad300e0c11f4038301c100e6c1eb4039b01d500e6c0734039f01cf00e9c131403a70b4900e9c1c9c03a709d500e9c074c03b3027700ecc26a403b3059300ecc13fc03b302f300ecc031403b300c700ecc076403c30ae3019940766024201d980028076609b201d98676807660c0601d9829c807660a6a01d98298807660a5a01d98294807660daa0a4e80e9c001403a704d900e9c343403a7095100e9c2334139101c180028070609b201c186868070601de01c18477807060a8e01c184a880706024201c18676807060b7601c1820780706171201c1822480706089601c180fd807060d3601c1816780706099201c1818a80706058601c1816380706133201c186398070613aa01c180628070602da01c185fe8070612a601c184a780706020a01c1836a8336201df01210077c343401df0ced0077c180c01df05390077c14d401df05310077c14b401df05290077c110401df047f0077c2f1c01df01c70077c0c5c01df03190077c2e2401df00ef00e0c0aec038302c300e0c0b2403830c9d00e0c33ec03830c8f00e0c076403830c9f00e0c249c0383054700e0c14340383041500e0c085c038301d3023e403be0c0600ef829c803be0a6a00ef8298803be0a5a00ef8294803be1a1a00ef8676803be024200ef85e3803be038e00ef818c803be01de01c1864e80706038201e180ec8078603d201e182a380786041201e080f4c077403d30b8900f4c0c6403d30ced00f4c121403d3048100f4c110403d3047f00f4c1c7403d30a5300f4c321403d3059b00f4c2d4c03d3047d00f4c19dc03d3064b00f4c098c03d30255025240786024201e18301807860a7201e1829a807860a6201e18296807860a5201e186868078619da01e185e380786038e01e1807780786193a01e1818c80786038201e180ec8078603ba01e1823780786124e01e1823c8078608ea01e1817580786171201e1818b8078605f601e180028078609b201e1824180786090201e1822280786063601e18110807861a3201e1832f8078603c201e98244807a609de01e982e7807a60a0a01e9830f807a612aa01e98566807a60daa01e980118326a03c3048500f0c120403c3044100f0c11fc03c3047d00f0c297c03c3026f00f0c1f2403c30917033b4076608de01d984938076608f201d9823a8076605d601d985c480766062e01d9818c807661a1a01d9864f80766000a01d9826c8076619da01d982208076608fe01d98647807660c0e01d9808d807660a8e01d9823e80766041201d280e3c0484038f000500e3c1364038f0d0d00e3c33b4038f060300e3c14e4038f053500e3c14c4038f052d00e3c14a4038f053d00e3c1cac038f057d00e3c2044038f061900e3c1b34038f082500e3c2074038f033f00e3c0d34038f034700e3c003c10d901c180e08071e01de01c783018071e0a7201c7829a8071e0a6201c782968071e0a5201c786868071e19da01c780908071e178e01c780028071e09b201c782208071e08fe01c786508071e0a1a01c7818b8071e171201c786008071e193a01c7823e8071e182201c7864f8071e038601c780e28071e0a8e01c782078071e13c201c7868c8071e042a01c780e38076612a201d980e98076604ee01d9837080766094601d986398076609fe01d9806280766018e01d980658076615f201d9806b8076601b601d9843880766185e05ca80e9c001403a704d900e9c343403a7095100e9c346403a7040f00e9c11fc03a70c0100e9c2e2403a70c1100e9c33b403a708cd00e9c270c03a7099900e9c31cc03a700c500e9c2e4c03a700c700e9c032c03a707d3057c4071e0a1a01c780028071e090a01c7852f8071e04de01c783948071e122601c7848b8071e098a09c880e2c33b4038b094106474070e19da01c380ee8070e191e0bc480e0c03bc0383060300e0c14e40383053500e0c14c40383052d00e0c14a403830d0d00e0c33b40383012100e0c2f1c0383000500e0c120c0383048100e0c11340383044700e0c11040383047f00e0c1c340383031900e0c14340383047d00e0c0704038704c500e1c117c038701c300e2c0b9c038b01d300e2c0774038b023500e2c323c038b065f00e2c1f24038b067700e2c0a8c038b02a100e2c2ed41161) (ReplayFast.packedGroup 3 0x698225801a601de006980fd801a60892006980de801a609560069817c801a6099200698477801a602420069817d801a6000a0069826c801a61a1a00698676801a60c060069829c801a60a6a00698298801a60a5a00698294801a609060069823f801a60902006983ae801a6090a006980e6801a6062e006985c4801a60a8e006980e0801a6081e006982dd801a603ba00698164801a613c20069846f801a60f5a00698493801a608ea0069823c801a6129a00698034805ce063a017382e7805ce15060173819a805ce15920173819b805ce105e01738193805ce14be017385f5805ce04de01738052805ce02e6019380c98073e0dce01cf806c8073e11ae01cf848b8073e0bbe07788034c03bc00d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xced0034c120c00d3047f0034c120400d3075d0034c1dfc00d306030034c121400d302fb0034c048400d300ef0034c23bc00d304c90034c06f400d301fb0034c01a402e7031900b9c180402e705b100b9c1cac02e70bbb00b9c204402e709fb00b9c071c02e70b9b00b9c1b3402e702e700b9c0b1c02e709eb00b9c0f9c02e7079500b9c29141481) (ReplayFast.packedGroup 0 0x34c343400d3))))
def a4 : List (Nat × Nat) := [(52,0x1c20c806082e015e093), (225,0x7141fc0c105882bc142093), (226,0x7142000fe06783141820bc05c02c015e093), (230,0x3880c80628304170093), (233,0x38a17e07f03f0158093026010407602c), (244,0x1c508003c41c20cf064030415e093)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c581e68071606ba01c5869080716023e070880dbc0014036f04d900dbc3434036f095100dbc103c036f031900dbc33b4036f098d00dbc13bc036f05cf00dbc1434036f094900dbc24a4036f0ce500dbc257c036f096100dbc11d4036f047900dbc2bd4036f0ad700dbc2b7c0795009f80348027e0902009f823f8027e19da009f83398027e0242009f818c8027e1a1a009f80ee8027e038a009f804f806de09de01b7838e818ba013f01c5004fc0774013f0193004fc3434013f0069004fc1204013f047f004fc33b4013f0673004fc0484013f0ccf004fc0c64013f0005004fc1364013f0485004fc1104013f047d004fc297c013f059b004fc0944013f0663004fc151c013f0301004fc18cc013f048b004fc125c013f069f004fc027c036f01fb00dbc1424036f02cf00dbc06dc038f0c2300e3c13c4038f01c700ecc022403b3031d00ecc0cb403b3032700ecc21ec066501b780fd806de090601b7831f806de0cf601b780db807661a4601d9852581ba2038f000500e3c1364038f040f00e3c01a4038f048100e3c11fc038f0ced00e3c19cc038f012100e3c31cc038f01b100e3c064c038f0d0d00e3c333c038f0c2300e3c13c4038f01c700ecc33d403b3093700ecc34d403b30c5d00ecc317c03b30ae300ecc0fe403b30c7900ecc224403b300ab01a14071e09e201c7820a8071e13aa0d34804fc0014013f0633004fc125c013f0069004fc1204013f047f004fc33b4013f0673004fc0484013f0547004fc31cc013f01b1004fc064c013f0b89004fc0c64013f0317004fc3434013f0483004fc1114013f0443004fc138c013f0565004fc1424013f094b004fc027c038f02ed00e3c2b3c038f0cf500e3c308c038f04f100e3c328c038f0c9f06564071603ba01c5803480716090201c5823f8071619da01c5833980716024201c5863980716036201c580c9807161a1a01c5866780716171201c5818c80716000a01c5826c80716090a01c5824180716089a01c5822280716088e01c582208071613b601c5823e8071614be01c58489807160c9601c5859f807160c9201c582b38071609ee01c5812c80716098a01c583198071608be01c5824b80716129601c5823780716059e01c5849380716192a01c583328071605da01c580fd8071603fa01c5861180716193a01c58651807160fb201c585c980716006201c5801780716038601c584c28071610e201c5800180d1a0387000500e1c136403870ced00e1c02140387000b00e1c0cfc0387039500e1c0e7403870bb901c8406c6032601b18034806c6090201b1823f806c619da01b18339806c6024201b185c4806c6063201b1818b806c6000a01b1826c806c61a1a01b18242806c6090601b18220806c608ee01b18286806c6187601b1823e806c6037601b180e1806c6063601b18117806c6042a01b18118806c60aca01b1804f806c6193a01b1868c806c6038a01b18270806c612ea01b180e3806c603b201b184e4806c61a6a01b18262806c612a201b18041806c603620bd080ecc121403b301cf00ecc297c122d01cf80028073e09b201cf86868073e12a208cc80e3c093c038f025302c74071600d201c582408071608fe01c58676807160ce601c5809080716063201c5823b807160a1a01c5861d80716037601c580e180716045e01c5811880716090601c585c480716062e01c5818d807160aca01c5804f80716193a01c5868c80716042a01c582208071608fa01c5816a80716032601c5868680716199e01c580028071609b201c585958071604f201c5826280716129a01c582c780716135201c581668071618e601c5867b80716038a01c7869a8071e0afe039c804fc1214013f0a61004f40716000a01c5826c807161a1a01c584a680716081e01c586768071615c601c580e28071e023a01c786a38071e164e01c7856f80f32038b000500e2c1364038b0ced00e2c180c038b053900e2c14d4038b053100e2c14b4038b052900e2c23ac038b0acb05404070e088201c3823f8070e00d201c382408070e19da01c383398070e024201c3818c8070e08ee01c382868070e08fa01c381788070e187601c380c98070e1a1a01c386678070e171201c380028070e09b201c383018070e0a7201c3829a8070e0a6201c382a38070e16ae01c386438070e0a4e01c385968070e0a5601c382978070e0a6601c384cf8070e11da01c383c28070e0a6e01c383c38070e0e8a01c382fd8070e038201c385bd8070e03fa01c382af8070e081601c380e18071618ea01c5813c80716056601c582ef807160dc201c585b680716026e01c5865480716061607e880e1c07f40387048500e1c2bac0387054900e1c1e1c038705fb00e1c01a40387074500e1c12040387047f00e1c33b40387067300e1c048403870b8900e1c151c03870c8700e1c2cb40387019300e1c343403870ccf00e1c0014038704d900e1c1854038701c300e2c177c038b084b00e2c0ad4038b080b00e2c339c038b0c7b00e2c2324038b015b04634070e000a01c3826c8070e19da01c380ce8070e087e01c385b68070e026e07e880e0c14ac0383052f00e0c14cc0383053700e0c1e1c038305fb00e0c1d140383031900e0c33b40383060300e0c14e40383053500e0c14c4038301c300e0c323c0383074900e0c071403830c8500e0c0c540383080d00e0c0b040383021300e0c31cc038305df00e0c266403830c6b02af4064e00d2019382408064e08fe019386768064e0ce6019380908064e06320193816c8064e02e60193823b830ea02e702d900b9c343402e70ced00b9c180c02e7053900b9c14d402e7053100b9c14b402e7052900b9c16ec02e70bc700b9c246c0a8d012186868048619da01218301804860a720121829a804860a6201218296804860a520121829f804860c1a012182be8048616f6012180778048605b2012182ea82f1a01df05430077c11bc01df053f0077c2dec01df072b0077c180401df0ced0077c2fbc01df06190077c1e6c01df03510077c1e9c01df0c8d0077c142c0df9) (ReplayFast.packedGroup 3 0x1b7826c806de1a1a01b78241806de08fe01b78240806de0eba01b783bf806de090a01b78220806de0a8e01b784a8806de036e01c7823e8071e05e201c780e28071e19ca01c783c18071e15f601c781ef8071e03520a4080e2c0014038b04d900e2c151c038b040f00e2c3434038b0ced00e2c0714038f0ae3019940716000a01c5826c807160a8e01c58207807161a1a01c586678071619da01c580e28071e069601c781a38071e06a201c785b68071e000e01c7856e83482038b04d900e2c151c038b040f00e2c11fc038b0c0100e2c2e24038b000300e2c0714038f036700e3c177c038f03e300e3c0f44038f03f500e3c17ec038f0b19050e4071609b201c582a380716081e01c5856f807160ba2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11b816b8046e165a011b864f8046e03fa011b83218046e046a011b83968046e05d6011b823a8046e08de011b823c8046e05ce011b84938046e172e011b808d80766172601d9823e8076605e201d980e3807661a16074480e3c14dc038f078300e3c14cc038f087100e3c14bc038f002f00e3c14ac038f07d900e3c149c14dd01b7818c806de000a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f86398027e0362009f80c98027e1a1a009f86678027e1712009f818c8027e062e009f80028027e09b2009f82208027e013e011b80db8046e0636011b86438046e191e) (ReplayFast.packedGroup 0 0x9f80348027e0902009f823f8027e19da009f83398027e0242))))))
def a5 : List (Nat × Nat) := [(79,0x4001f00c806082e015e093), (119,0x7101b00c105c02bc126020), (144,0x7101c00d806082e015e093), (185,0x38a0c10578270126021), (201,0x1900c105c02bc126021), (216,0x1900c105c02bc13a093), (219,0x7141f00f007003381900c105c0270126020), (224,0x17e438a0fe070033c1820bc05c02bc142093), (225,0x4601f00c806082d8158093018808003e011), (226,0x7141f00e0067032018209c0498200060020), (227,0xd5c1c504e017809e04c01f00ec060029010007c02200e), (231,0x3f01f20f0060824c082020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318230800c60a7e003185c4800c608d600318229800c61a1a00318676800c60c060031829c800c60a6a00318298800c60a5a00318294800c6098600318018801a6062a00698105801a6057200698160801a6101a00698113801a61332006982e9801a6016e006985e3801a603c2006983a2801a6076e00698410801a607c600698511829ca006301dd0018c0094006304610018c14fc00630b890018c0c5c006303190018c343400630c870018c327c00630b2d0018c0b5c0063031b0018c333c0063046b0018c0014006304d90018c33b4006306030018c14e4006305350018c14c40063052d0018c14a4006304410018c11fc0063044b0018c1c740063047d0018c166c006309010018c1cbc006302550018c0964006305150018c2f1c006306430018c1cb4006302ed0018c07cc006301fd0018c328c006309270018c1f6400630b930018c00c400d3002f0034c070c00d308710034c2bf40729002586768009609020025823f8009600d2002583398009602420025818c80096013e002580128034e01a600d580ee8321201a70d0d0069c33b401a701b10069c01a401a700250069c321c01a702d70069c190c01a704810069c11fc01a706730069c048401a703190069c2e2401a703170069c0c6c01a7009f0069c001401a70c8f0069c07f401a702b50069c08d401a7045b049640096013e002580c98009600d2002582408009608fe00258676800960ce60025809080096063200258002800960a8e002580128034e039e00d3815e8034e0946092c8012c01a4004b04810012c11fc004b0ced0012c19cc004b01210012c151c004b009f0012c06c4004b01930012c3434004b0ccf0012c0c64004b00050012c1364004b04850012c1104004b01dd0012c0b14004b05190012c11f4004b0a5f0012c2c3c004b0a630012c30fc004b024d0012c0944004b02530012c2af4004b03010012c0a14004b0a6b0012c2f8c004b094d0012c060c004b0b7b0012c07f4004b0bd90012c325c004b0be50012c27d4004b02cf0012c0b84004b04a10012c06dc004b067b0012c0c34004b029f0012c068c004b00250069c028401a70d1d046240096000a0025826c800961a1a002584a68009606060025816280096081e00258301800960a720025829a800960a620025816980096018a002580698009601aa0025860f800960a56002582af800960a5e002583f280096139a002585c78009612f6002584cf80096087a00258012817620347000500d1c136403470d0d00d1c3054034701a300e8c2b1403a3006f05144068e065a01a380d180cd20307006900c1c12040307047f00c1c33b40307067300c1c04840307054700c1c0014030704d900c1c34340307031900c1c11040307009f00c1c0b140307051900c1c11f40307048500c1c077403070a5f00c1c298c0307025300c1c094403070abd00c1c29ac03070be300c1c2534030704c500c1c0c040307024d00c1c06c403070b0f00c1c30fc0307040f00c1c064c03070b8900c1c0c5c0307048300c1c11340307044900c1c112c03070c2300c1c33dc0307058700c1c33ec03070cf900c1c1bac0307068700c1c060c03a301f900e8c1c9c03a301d100e9c199c03a70c9d00e9c327c03a70d1900e9c06dc03a700c500e9c032c0fb1018382208060e08fe018380348060e0902018386768060e0ce6018380908060e06320183804f8060e058a0183828c8060e08fa018382428060e03ba0183852f8060e14c6018381268060e04a20183855e8060e14d6018385878060e09060183867d8060e0dd6018383438060e05c20183867c8060e000a018381298060e17c6018382628060e19ee018386118060e09b2018386868060e129a018381808060e03620183861f8060e05e2018382078060e03260183818b8060e0c060183829c8060e0a6a018382988060e0a5a018382948060e0892018382228060e0886018382258060e13aa018380628060e018e018380658060e019a018380678060e030e018380e98060e07f20183835f8060e0d86018381f58060e07de018381fb8060e14b2018382918060e030601d983a080766159e01d9833380766059e01d980db807660dae01d983d28153a036f000500dbc1364036f0d0d00dbc33b4036f036100dbc0c7c036f033900dbc21e406b9018385c48060e06320183818b8060e1a1a018386768060e193e018385c98060e0fb2074a804fc06c4013f0193004fc01a4013f0481004fc11fc013f0ced004fc19cc013f0121004fc0014013f04d9004fc3434013f0603004fc14e4013f0535004fc14c4013f052d004fc14a4013f0c73004fc027c0307031500c1c060c036f054700dbc06dc03b301c500ecc085c03b3023100ecc0ae403b302c100ecc022403b300bb00ecc266403b30c2300ecc248403b30c6d00ecc274c105d0183804f8060e062a018380348060e09020183823f8060e19da018383398060e0242018386398060e0362018380c98060e17120183818c8060e062e018386868060e190e018385968060e193e018380ec8060e0572018381608060e101a0183867d8060e124e0183805b8060e1946018380f08060e0fb2018380c18316a016f00b700fdc02cc077d01e185c480786165a01e186528328a03b30d0d00ecc33b403b301b100ecc01a403b30c8700ecc0b5c03b3064300ecc120403b3047f00ecc19cc03b3012100ecc2e2403b30b2d00ecc0c6403b3031700ecc0c6c03b3009f00ecc0c5403b3019300ecc333c03b3000500ecc136403b3048300ecc110403b30c8f00ecc07f403b302b300ecc159c03b3011b00ecc13d403b301d900f0c11f403c3095f00f0c16e403c3096100f0c173c03c3092900f0c104403c3000300f0c04cc111901d9800280766063201d982628076619da01d9864780766056601d9814d8076603fa01d9863980766171201d9822680766088e01d982778076609ee01d9822f8076608de01d9810d80766192e01d9812f8076604b601d98342807660c4a01d984fe82f7a02370475008dc07540471) (ReplayFast.packedGroup 3 0xb781a8802de069a00b78003802de16da00b78257802de011a00b7808e81f8a013f0461004fc14fc013f0b89004fc0c5c013f0319004fc3434013f0c9f004fc11ac013f02e9004fc0014013f04d9004fc027c016f0327005bc0f3c016f03d1005bc04cc120d009f800d8027e1a1a009f816b8027e19da009f82fb8027e08c2009f829f8027e1712009f82358027e000a009f826c8027e021a009f80048027e0e42009f843a8027e023e009f80598027e0db2009f82588027e15e6009f808b82d4200d3053f0034c2e2400d30b2d0034c001400d304d90034c343400d30ced0034c172c00d303430034c0edc00d303b90034c0ecc00d303bb0034c182400d300070433400c6190e0031816b800c6004a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc8f0034c01a4013f009f005bc2084016f032d005bc0f34016f03e3005bc0f7c016f0039005bc02341111009f82308027e0a7e009f85c48027e062e009f818c8027e1a1a009f864f8027e05ae009f82358027e000a009f826c8027e19da009f83018027e0a72009f829a8027e0a62009f82968027e0a52009f82fb8027e013e00b78412802de068e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4610018c14fc00630ccf0018c2e24006303190018c0c5c0063046b0018c0014006304d90018c33b4006304c30018c0c6c00630c870018c2cb400630c9f0018c00c400d3) (ReplayFast.packedGroup 0 0x630d0d0018c00940063))))))
def a6 : List (Nat × Nat) := [(18,0xc806082e015e093), (24,0x1c00cf064030415e093), (141,0x30417c0b805782b4140040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6981da801a619da006981a4801a6045200698106801a608a6006982f9801a6171200698225801a6151e00698050801a6099200698493801a615e600698467801a615ce006981ea801a612560069850f80d7a006304850018c1524006307870018c17cc00630b890018c0c5c006300ab0018c057c006301950018c03140063016d0018c061c006307390018c2f040063075f0018c15bc1245002580028009609b2002586868009619da00258242800960902002582208009608fe00258012800c605d200318235800c608c20031833b800c60a7e0031818c800c600620069817d801a600d2011780ee8045e0592011780f48045e0a8e011784ee8045e04520117804f8045e08fa011784af8045e1592011781e58045e0b7e011780448045e0532011782738045e12c2011780268045e032a0ade8086c065415bd009f818c8027e09de009f81378027e0d9e009f852f8192a00d300310034c009400d304610034c14fc00d303190034c120400d30ced0034c11fc00d3046b0034c19dc00d302e90034c115400d304530034c001400d304d90034c343400d306030034c14e400d305350034c14c400d3052d0034c14a400d304830034c110400d30069004fc151c013f08ef004fc323c013f01fd004fc0aec013f029b004fc09ec013f0cb5004fc18fc013f06ed004fc121c013f048b004fc11f4013f074d004fc1f24013f0267004fc1cdc013f0bc7004fc088c013f04a5004fc1ba4013f0255004fc2fb4013f0607004fc0354013f009f0086c0d1c021b03270086c0f3c021b035d0086c0e54021b03d30086c000c021b01330086c003c1101009f80128027e000a009f826c8027e1a1a009f822a8027e0062009f82308027e0a7e009f86768027e00d2009f82a38027e191e009f815d8027e04f6009f82408027e08fe009f82358027e0cee009f818c8027e0882009f80fe8027e0536009f831f8027e0dda009f82438027e08fa009f83e48027e0446009f81338027e094a009f812a8027e08a6009f82418027e196a009f82458027e0e6e009f83748027e17da009f83038027e11de009f83018027e0a72009f829a8027e0a62009f82968027e0a52009f83a68027e178e009f806a8027e0b92009f81868027e1712009f818b8027e190e009f864f8027e05d2009f86448027e0202009f804f80436066a010d81a980436111203bc804fc0014013f04d9004fc04dc013f0d0d004fc33b4013f019b004fc171c013f0ae3004fc059410e100698018801a6004a00698230801a60a7e00698235801a608a600698686801a619da00698301801a60a720069829a801a60a6200698296801a60a52006984ee801a6041a006980348027e02e6009f85eb8027e0c46009f83a68027e0992009f84e88027e09ca009f84bb8027e12c2009f81da8027e0796009f82738027e05f2085e8034c089400d309e10034c001400d304d90034c343400d309510034c08a400d3020d0034c08ac00d309dd0034c118400d3053f0034c0c6400d304810034c33b400d3047f0034c11ac00d306770034c0ba400d304570034c115400d304530034c01a4013f074d004fc1b3c013f00b7004fc0354013f009f0086c270c021b027703484035608c200d5829f8035608d600d580028035609b200d586868035619da00d582418035608fe00d58240803560eba00d583bf80356090a00d5863b82902016f095d005bc18a4016f025702c94027e000a009f826c8027e1a1a009f84a88027e13ba009f829f8027e1712009f818c8027e062e009f86768027e0c06009f829c8027e0a6a009f82988027e0a5a009f82948027e0986009f85718027e15ca009f80828027e013e00b7853c802de067a00b781a1802de068e00b7840e802de0a4e00b7852c802de01b600b78003802de0a5600b782aa802de13de00b78297802de17a600b7866c802de029e00b78050802de015600b78624802de15e60a74804fc33b4013f0005004fc3434013f0ae3004fc14fc013f0b89004fc0414013f0317004fc1364013f0449004fc112c013f0adf004fc000c013f03b3004fc1e0c013f035d004fc0fd4013f0899004fc0dcc013f04c9004fc1a6c013f02cf051d401a6000a0069826c801a61a1a006984a8801a6063200698676801a608820069823f801a608fa006984af801a6016e03ca8018c0094006304610018c14fc006303190018c0c5c0063046b0018c114c006300050018c136400630d0d0018c33b4006306030018c14e4006305350018c14c40063052d0018c14a4006304410018c11fc00630ccf0018c00c400d305470034c08a400d30069004fc27dc013f009f006ac254401ab00d3006ac071401ab0571006ac11f401ab05b9006ac258401ab02fd006ac263401ab05cf006ac2db401ab0ad9006ac2b6c12bd00d382418034e08fe00d382408034e0eba00d383bf8034e090a00d380d48034e03560a40805bc2634016f04ef005bc2524016f0ce5005bc219412c1009f80128027e08c2009f829f8027e0062009f82a38027e044a009f81158027e0632009f86868027e090a009f804f802de14be00b78277802de0c5e09da804fc3434013f0603004fc14e4013f0535004fc14c4013f052d004fc14a4013f0025004fc1184013f053f004fc00c4013f0547004fc33b4013f0069004fc27dc013f0229004fc0894013f022b004fc0c64013f046b004fc115c013f0455004fc114c013f0005004fc1364013f0441004fc11fc013f05bf004fc11f4013f0571004fc027c016f094d005bc0714016f04db005bc24541225009f82df8027e12ba0b3e8034c009400d304610034c14fc00d300310034c151c00d302250034c08ac00d303190034c11ac00d302e90034c115c00d304530034c001400d304d90034c343400d30ced0034c120c00d3047f0034c120400d3075d0034c130c00d304850034c110400d309290034c155c00d308210034c0cb400d303cd0034c0f8c00d3047d0034c013400d300890034c2b7c00d304f10034c136c00d301a70034c298400d30bb30034c24541225) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbf84ee802fe09e200bf826d802fe15e600bf82e4802fe004a00bf8275802fe090a00bf8530802fe018200bf805f8045e1a1a011786678045e08a6011781068045e0452011785698045e044a011781158045e08c20117825b8045e17120117818c8045e000a0117826c8045e09060117823f8045e0902011783ae8045e0352011780d38045e0aae011781968045e1766011785068045e060a0117814a8045e11e2011781cc8045e192e011785668045e10a6011781678045e00de0afe8034c114c00d30d0d0034c083400d302290034c2b4c00d302250034c08ac00d304610034c11ac00d300250034c17cc00d304b70034c13ac00d303190034c001400d304d90034c103c00d302ef0034c0b9400d30ced0034c180c00d307850034c1e0c00d303490034c0f6c00d303b50034c0ca400d303d90034c1e1c00d300890034c013400d305fb0034c00c400d307490034c01a4022f0ce5008bc06a4022f09c103a2401a60be6006985c4801a608a600698114801a619da006981a4801a608c2006981da801a61a1a00698194801a6000a0069826c801a6000600698044801a6009a006981c3801a60a5e00698295801a60a4e0069852d801a60a420069808b801a6041a00698207801a6089200698225801a6018a00698547801a600d20121817c812aa022f0447008bc112c022f00c7008bc0324022f076b008bc0b34022f0693008bc0d7c022f03f5008bc1b4c0c2500698297801a61a1a00698194801a608c2) (ReplayFast.packedGroup 0 0x2fe0be600bf8235802fe00d2))))
def a7 : List (Nat × Nat) := [(18,0x64030415e093), (24,0x357839012607f03c81c808203c01c00dc060020), (52,0x1820b9057824c098041), (79,0x38a10007903c41c20d806682c015e0a0), (91,0x2000f807603841a80cd06403141780b00568290140098), (95,0x3041720af04982040f2041), (105,0x1f00f004982040c2041), (106,0xf006082e415809c04981e0060020), (134,0x15007f03c812408203801800a4040019)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165816280596161e0165852f80596141a0165867e8059607ca01658182805960486016582108059610a60165843f805960732016583638059619ea016581498059602ea054c808bc031c022f0025008bc17cc022f04b7008bc02fc022f0d0d008bc333c022f0005008bc1364022f0ced008bc2b84022f0003008bc0224022f03d5008bc2ec4022f0b89008bc0e24022f0745008bc14dc022f0533008bc14bc022f052b008bc149c022f0a5b008bc1484022f09ef008bc1aac022f002f008bc01a4022f0151008bc1384022f01fd008bc23dc022f011700b2c33c4158d0151818a8054600d201518012805460be601518275805460632015185878054602420c3c808bc17cc022f05cd008bc2ec4022f0d0d008bc333c022f0005008bc1364022f0089008bc0094022f04b7008bc02fc022f0069008bc2f64022f0117049340486000a012182428048608f2012184d4804860946012183d580486098a0121814e8048617b60a50808bc33b4022f0483008bc11fc022f0669008bc0544022f0477008bc06ec09e500c780128031e0be600c7825b8031e017e00c786868031e199e00c780028031e09b200c786768031e15c200c780018031e011200c781ea8031e176200c785c48031e071200c783a28031e0a6e00c782998031e0a5e00c782958031e0a4e00c7852d8031e0a4200c784f78031e0d5600c780178031e018e011782418045e08fe011782408045e0eba011782ab8045e0bf6011780348045e09d60117818c8045e081e011786398045e07c6011781db8045e19e2011785678045e14e20117862b8045e0182011780628045e09e20117826d8045e034e011785798045e17660117848c8045e1a520acc8060c01a4018300250060c17cc018304eb0060c0c64018300050060c0284018300ab0060c249c01830cf50060c1d240183046f0060c235401830abb0060c0a9c160900bf8686802fe19da00bf8301802fe0a7200bf829a802fe0a6200bf8296802fe0a5200bf84fb802fe159200bf802682b8200d305f30034c0c6400d30d0d0034c33b400d304c30034c11ac00d30069005fc2774017f00bf0060c2e0c018308210060c0134065900bf805f803061a1a00c182f98030600d200c184ee80306199e00c1818b80306063200c1806e803060b4600c182308030608d600c185c480306063600c180128030609d600c1867680306090a00c180608045e063a011785418045e0662011781968045e0666011782e58045e021e011782938045e0a92011786908045e0a56011780c48045e0a5e011782998045e0a6e011783c38045e124a011782fd8045e022e012183a4804860156012182b78248a022f05f3008bc2e24022f0317008bc0c64022f0069008bc0374022f0d0d008bc2774022f00c1008bc0cb4022f0a83008bc149c022f052b008bc14bc022f0533008bc14dc022f0925008bc1184022f05cb008bc33b4022f031d008bc02fc022f0ccf008bc08a4022f0225008bc08ac022f0453008bc0094022f04eb008bc0014022f04d9008bc1214022f0a61008bc045c024309510090c253402430a0d0090c33d4024302950090c3204024305d3018f4045e004a011782f98045e09d6011782428045e14c2011786868045e0182011785418045e0a4e011782958045e0a5e011782998045e0a6e011780348045e13ba011781968045e199e0117805f8045e0632011785c48045e062e0117818d8045e08d6011781998045e19da0117818e8045e021e011786908045e0252011782308045e0b96011782d18045e08a6011781068045e0452011785698045e044a011781158045e096e011780028045e09b20117856c8045e152e011781978045e0142011785068045e13ea0117867a8045e15e6062a8060c02fc01830d0d0060c17cc018300690060c277401830ccf0060c2ec4018304530060c0834018302290060c2b4c018302250060c08ac018304610060c0c6401830b890060c0c5c0183031b0060c0094018304b70060c13ac018300050060c13640183040f0060c33b4018304830060c11fc018304810060c1d74018304c30060c1214018300890060c0304022f0557008bc1d14022f0389008bc0f84022f03b7008bc2084022f0537008bc1524022f0003008bc14cc022f052f008bc14ac022f0527008bc296c022f0521008bc27bc022f06ab008bc031c022f0aaf008bc0314022f0bb3008bc2a3c022f00a1008bc297c022f0921008bc27d4022f0cf5008bc2834022f0af30315403060be600c1803480306176200c1823580306063200c185c480306062e00c1818d80306000a00c1826c8030619da00c180608045e022e0121856b8048614de012183e28048613de0b0a808bc2e24022f0603008bc14e4022f0535008bc14c4022f052d008bc14a4022f0a79008bc0cf4022f0b0b008bc2964022f055504f74030600d200c1805f803060182011780028045e09b2011780448045e1a1a011782f98045e13ba011786678045e08a6011781068045e0452011785698045e044a011781158045e08c2011782358045e0632011785c48045e062e0117818d8045e004a0117825b8045e081e011786768045e088e011782258045e05aa011784788045e0d260117867a8045e059a0117808b8048606860121805080486018a012185b58048602520b1c808bc0224022f05f3008bc043c022f08eb008bc04741a4100c180028030609b200c18044803061a1a00c182f98030613ba00c1866780306045200c182358030608a600c1823f80306180200c185c480306062e00c1822380306089600c184ec803060bbe00c180018030615ae00c182fd8030606ce00c1858c803060d2600c1863180306059a00c1808e81a92017f0069005fc2774017f0229005fc0894017f022b005fc11ac017f0453005fc0094017f05f3005fc13ac017f0319005fc0014017f04d9005fc3434017f0485005fc13c4017f00c1005fc136c017f0a61005fc02fc022f09d9008bc0ccc022f03e3008bc2b5c022f00d3008bc0d9c022f0a0d008bc0a5411e1) (ReplayFast.packedGroup 3 0x165816380596022e016580e78059608f201658311805960ec6016584d4805960b160165814380596098a01658528805961516016580ea82d0a022f0025008bc07740da100c780028031e09b200c780128031e0be600c7825b8031e19da00c785708031e000600c780448031e017e00c780348031e09d600c785c48031e063200c782078031e1a1a00c782418031e08fe00c782408031e0eba00c782428031e199e00c781ea8031e0aae00c783a28031e071200c781f08031e0b4600c785d88031e0aa600c7829b8031e0a9200c782998031e0a5e00c782958031e0a4e00c7852d8031e0a4200c784f78031e0d5600c780328031e00de00c780bd8031e018e0117808b80596155e016585d98059603ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50011c1364004700890011c02fc004705f30011c2e240047040f0011c0c4c004709df0011c107c004700310011c1d24004704c90011c2bcc00470ac70011c2a3c00470d2b0011c006c00470023026740596004a016582f980596096e0165805f8059600d20165827580596063201658002805961a1a0165824280596088a016582208059604e2) (ReplayFast.packedGroup 1 0x4707530011c2774004703870011c14ac004705270011c296c004705210011c1e1c004705fb0011c0f6400470ced0011c2b840047))))
def a8 : List (Nat × Nat) := [(17,0x6af31a03f41c80e1066030416c09303c8180082011), (52,0xc105c82bc126041), (95,0xcc060824c082021), (96,0x74107c030415e09f049810407e037), (99,0x3801820af0498180082011), (139,0x3e41e20e106082e015e093), (144,0x2000ff07e83e41c80c90628304170093), (168,0x7e83e41c00c1057824c102041), (178,0x1f20e106082bc126041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa830050c149c0143052b0050c14bc014305330050c14dc014304eb0050c2c34014300910050c048c014300dd0050c2ec40143078f0050c1484014303210050c180c014305390050c14d4014305310050c14b4014305290050c0bdc014301130050c0454014301110050c0cd40143031f0050c204c014304790050c13cc01430bf30050c06ec0143059f0050c295c01430cf50050c1cd4014300a303ef40246062e0091818c8024601ba0091869080246018e0091808480246022208128034c008c00d305f30034c343400d300690048c0cdc012300ab0048c029401230c8b02e5401a60c060069829c801a60a6a00698298801a60a5a00698294801a61a1a00698011801a6011200698414801a6006200698541801a60a4e00698295801a60a5e00698299801a60a6e006983c3801a60bf600698012801a60be60069825b801a6017e006980348024609d60091818c8024616f6009182e58024601820091805080246056a009180908024617b209268044c008c011305f30044c3434011300890048c02a401230d190048c2dec0b950089816b802260be6008985c480226062e0089818c802261a1a0089801280226096e008980118022606520089806e80226159200898541802260a4e00898295802260a5e00898299802260a6e008984928022609d6008985868022617620089867680226063a0089805f80226000a0089826c80226081e0089823f802261456008981918022619ea0089820a802260f860089806580312006300250018c17cc006304b70018c3434006300230018c2b24006303190018c13ac00630a830018c149c0063052b0018c14bc006305330018c14dc00630b0d0018c33b40063031d0018c02fc00630b890018c11fc006302ed0018c07cc006301fd0018c2b3c006309270018c0cdc006309790018c048c1731002382f98008e0632002385c48008e062e0023818d8008e004a0023825b8008e000a0023826c8008e1a1a002386768008e011200238011800c602ca00318001800c60062009181768024603f200918567802460026009184428024600360d1c8018c0244006300310069c17cc01a70d0d0069c2e2401a700230069c2dbc01a702fb0069c001401a704d90069c022401a700250069c12dc01a700bf0069c01a401a703190069c0c5c01a7031b0069c13ac01a7040f0069c120c01a7047f0069c034c024b01cf0092c2b04024b04790092c26a4024b01210092c1314024b0cf50092c0754024b05c90092c1054024b023b0092c33fc024b02f70092c19b4024b00c70092c06ec024b01290092c3274024b0d1900624034e012200d380188034e000a00d3826c8034e19da00d382f98034e004a00d3825b8034e063200d385c48034e062e00d3818d8034e004600d380b28034e000600d386868034e16de00d380448034e017e00d380348034e09d600d382428034e088600d380ee8034e058a00d3852f8034e141a00d381458034e19fa00d381218034e0c8e00d383408034e08b600d3806980496059e01258284804960b1a0125803d80496093a0a9e8069c1aac01a7011d058d402460062009180118024605f60091803480246004a009182f98024609d60091818c80246000a009182428024608860091822080246062a009180a88024616b2009182708024603ba0091852f80246141a0091867e8024616f6009180fe80246048600918451802460de60a5c8018c33b4006305f30018c0094006304b70018c0c6400630b890018c0c5c0063031b0018c008c006301650018c0bec006300bf0018c13ac006300050018c136400630d0d0018c1214006304450018c110c00630c730018c00c4012304790048c024401a703150069c13c401a70b0d0069c06a401a700d30092c07f4024b0a610092c2bcc024b07590092c0774024b0a0d0092c1724024b0ad70092c0a54024b03670092c325c024b0d25027140246000a0091826c8024619da009182f980246004a0091825b802460632009185c480246062e0091818d802460046009180b2802460006009186868024616de0091804480246017e0091827580246081e0091804880496023a01258092805ee11d6017b8355805ee0f02017b81f6805ee0e6a017b84f7805ee159e017b8290805ee14b6017b8308805ee0a4e017b85b4805ee0a5e052a80b2c2e2402cb060300b2c14e402cb053500b2c14c402cb052d00b2c14a402cb0a7900b2c0cf402cb034900b2c149c02cb0a5900b2c2ec402cb052b00b2c155402cb052f00b2c27bc162d0091818b8024618ca0091858e802460a5e009185a5802460a5600918293829e2006305f30018c31cc00630d0d0018c2e24006300230018c2dbc006302fb0018c0014006304d90018c0224006300250018c12dc006300bf0018c0c64006303170018c0c6c006304eb0018c103c00630ced0018c136c006300310048c024402cb016500bdc05ec0307041500c1c04a40189017b85c4805ee062e017b858e805ee018e017b8631805ee0226035280b2c17cc02cb0b8900b2c0bb402cb00a100b2c272c02cb075300b2c2da40a5d00c7858e812d2012300690048c17cc012303190048c0014012309270048c33d40123046f0048c131413910031817d800c609b6003182f9800c61a1a003185c4800c616de00318002800c609b200318044800c6017e0031818c800c6062e0031818d800c6081e00318676800c60692003181ed800c6076a003181ee800c6000600318087800c6084200318690800c602520031808f800c616ca00318062800c601220a368011c0014004704d90011c0224004700250011c17cc004704b70011c02fc004704eb0011c2e240047040f0011c0bbc00470ced0011c180c00470ae10011c000c004700c70011c2774004707850011c1e0c004703d90011c14bc004707870011c17ec004701650011c31cc004705df0011c1d4c004700230018c0f74006304210018c067c0063003100bdc1d2402f704c900bdc2b1c02f70a8f00bdc004c02f700c500bdc2b5402f700c900bdc239c11e5) (ReplayFast.packedGroup 4 0x8e004a002380028008e09b2002386868008e19da002382428008e0be60023818b8008e0632002385c48008e09d60023825b8008e06360023805f8008e00460031818e800c6150600318198800c6159200318194800c60a4e003182a4800c605f6003185b7800c60b460031806e800c60a5600318297800c60a660031829b800c60f0e00318586800c60aa600318048800c60312003180bf800c6014200318018801a605ce006984a8801a6129a00698045801a614be0069867a801a6162200698506801a6060a0069814a801a605260069819a801a60a9a006980ba819fa006300690018c17cc006303190018c2e24006303170018c0c6c006300250018c12dc006300bf0018c343400630ced0018c008c0063031d0018c2b24006303290018c2dbc00630a830018c149c0063052b0018c14bc006305330018c14dc006304eb0018c2c34006300910018c056c006301290018c00c4011307870044c168c011304850044c0cc4011305490044c0014011304d90044c103c011306030044c14e4011305350044c14c40113052d0044c14a4011300890051c242c014708e90051c0314014708290051c0cbc0147031f0051c0bac0147091904ba401a6017600688050c17cc014303190050c2e24014303170050c0c6c014300250050c12dc014300bf0050c343401430ced0050c008c0143031d0050c2b24014303290050c2dbc0143))
def a9 : List (Nat × Nat) := [(17,0x6082bc126041), (99,0x1c50b0033812608003081700a0020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x918177802461a1a00918676802460c060091829c802460a6a00918298802460a5a00918294802460c32009180778024617de0091853c80246104a0091819f80246069a009181a880246103a0091817a802460492009183cd80246016a0091829380246001e009182f68024604e2009182f4802460f4e009182958024618fe0091808380246176a009184d4802460a5e009183f380246177e00918186802460a6600918188802460a6e0091839f812ca007b0543001ec11bc007b053f001ec2dec007b0461001ec15f4007b0ced001ec2014007b0bbb001ec08dc007b02d9063f400c60a7e003185bd800c60bea003180ee834ea001700050005c136400170ced0005c00c4001700850005c02340017003d0005c002c012306010048c18640123033f0048c0d340123079701a84002e007a000b80028002e09b2000b80188002e011a000b8005802460046009186868024619da0091823f80246171200918600802460a8e00918643802460026009180488024e069a009384058024e1766009383038024e191e009382088024e0a6e009385be8024e19ea009385bd8024e0a66009381dc8024e0a5e0093800d8024e0166009382958024e145e009382938024e07ea009385ab80d8a012300310048c2e24012300230048c151c01230c870048c004c012302d70048c1214012300250048c13ac01230a530048c12dc012303190048c0c5c0123003d0048c0014012304d90048c002c012300850048c0b9c012302ef0048c343401230c850048c09ac01230b330048c31cc012300690048c333c01230b2d0048c141c012300910049c11d401270cf50049c2cfc01270ca70049c0ae401270b570049c13cc012705270049c089c0381009186868024619da009181cc80246072e0091819f80246073a009181c8802460a06009180878200200d300230034c151c00d303190034c321400d30c730034c009400d304eb0034c121400d30a530034c09ac00d30b330034c12dc00d30b890034c001400d304830034c110c00d304410034c11fc00d30cef0034c0b2400d30a0d0034c299400d3062b0034c091400d308ff0034c098c0a2d003d8002800f609b2003d8018800f6011a003d8173800f60046003d8012800f61a1a003d8676800f605b2003d85dd800f60632003d8275800f60a8e003d80b9800f6190e003d823b800f611e2003d801c800f60c12003d867780d32006302e70018c008c006300250018c343400630ced0018c0c7400630031001ec0b64007b0bbb001ec0c64007b04eb001ec151c007b0173001ec321c007b0477001ec23c4007b003d0034c0cb400d30cef0034c323c00d301fd0034c0aec0e5900318686800c619da0031818e800c600460031830c800c60a8e00318018801a6065a006980348024608c2009185bd8024618e60091808b8323a00d300690048c3434012300310048c0cb4012300250048c33b40123031d0048c1864012304b70048c13ac012303190048c0b9c012300050048c1364012300890048c249c01230cf50048c33ec012301f30048c181c012302bb04e0402260046008986868022619da0089818e802260c32008982a380226190e008982e580226003600898541802260a4e00898295802260a5e00898299802260a6e008983018022611da008985c48022611e6008984bd802260e6a008984cf80226004a00898275802260632008983c380226090a00898198802260a92008980028022609b2008982088022600c6008980598022607f6008983e78022608ee008980df8022611e20089804c8022619de0089804b802260126008986478022600ba008981868022603fa0089815d8022609f6089e8034c009400d300230034c343400d30ced0034c0c7400d306190034c151c00d300310034c0cb400d302690034c2a0c00d305270034c14ac00d3052f0034c14cc00d305370034c180c00d308ed0034c2e2400d30c870034c23cc00d304850034c13ac00d30a530034c0c6400d302e70034c001400d304d90034c188c00d30b330034c181c00d30c8f0034c33d400d30b7b0031c2e4c00c700b302e5400c6004600318686800c619da0031818e800c60c32003182a3800c6090a00318012800c609d600318529800c6063200318173800c6006200638031801a604d60b328031c343400c70ced0031c0c7400c706190031c00c400c700630034c11e400d30a830034c149c00d3052b0034c14bc00d305330034c14dc00d306030034c23b400d30b890034c008c00d305470034c321c00d308f30034c25ec00d307350034c001400d304d90034c0cbc00d306070034c323c00d30cf50034c2dec00d301fd0034c0acc00d305cb0034c31ec00d3001b0034c2d8c00d3012303e74018e08f2006380118018e0a8e0063818c8018e05ce006380028018e09b2006386868018e19da0063818a8018e137a006381978018e191e006380d28018e03fa0c7a8018c0bec006300230018c343400630ced0018c0c74006306190018c151c006303190018c2a0c006305270018c14ac0063052f0018c14cc006305370018c1e1c006305fb0018c0b9c006303350018c00c400c7019d0031c339c00c70c8502ef400c61a1a00318541800c60a4e00318295800c60a5e00318301800c6004a00318177800c619da0031818e800c60c32003183c2800c60226003185c4800c616de00318299800c60a6e00318476800c60046003182a3800c6190e00318479800c6133e0031818c800c60f0e00318242800c60662003182a4800c605ce00318002800c609b20031825a800c602b6003180188018e190a006381978018e027a006382bb8333200630d0d0018c33b40063031d0018c186400630b890018c2dbc00630a830018c149c0063052b0018c14bc006305330018c14dc006306030018c23b4006300230018c151c00630c870018c23cc006300250018c0bbc006307850018c044c006304b50018c05bc0063011f0018c0014006304d90018c104400630c730018c0ccc006305cb0018c043c006309670018c018c0e41) (ReplayFast.packedGroup 3 0x3d816c800f6178e003d82fb800f608ee003d8478800f603aa003d8396800f60576003d830480cb20063000b0018c008c00630d0d0018c33b4006306030018c14e4006305350018c14c40063052d0018c14a4006304830018c11fc006304810018c1d740063077f0018c12140063053f0018c1804006305b10018c18340063057d0018c2dec00630031001ec00f4012301d50048c0244012702d90049c2f1c012709eb0049c27ec0127091b0049c1754012702c30049c0b1c012702fb0049c0f9c012703330049c29141481009182a0802460c1a009180118024600620091801e8024603aa009180bb802460a7e009185bd8024608c2009182be802460b6200918300802460a860091829e80246004a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0d0048c120c012304430048c11d401230cf50048c0754012305c90048c329c012304f30048c2c04012302270048c2724012301c90048c199401230be50048c16340123007b0048c098c0b39003d80fe800f60046003d8018800f60a8e003d8643800f605ae003d8686800f619da003d8301800f60a72003d829a800f60a62003d8296800f60a52) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b30048c141c012302b50048c00f4012301fd0048c2dec012300230048c151c01230c870048c1214012304eb0048c294c01230b890048c0c64012302ef0048c00140123) (ReplayFast.packedGroup 0 0x48c0094012300310048c12dc0123))))))
def a10 : List (Nat × Nat) := [(5,0x6082bc126031), (24,0xe2030415e093), (30,0xff06082bc126021), (49,0x38a0b604e026012609002f00ec03e010), (52,0x7141e20e106082c015e093), (68,0x70830416c0af04980ec040010), (72,0x4041fe0e006082bc15a093)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f0049c14cc012705370049c1e1c012705770049c2cdc012701a50049c339c01270c750199400461a1a0011801880046199e001180028004609b2001180088024e014a009380558024e012600bb809980282015700230055c00c4015705470055c321c01570b890055c004c01570d0d0055c333c01570ced0055c323c0157003d0055c002c015700050055c1364015700110055c0294015700030055c1aac0157002f0055c1114015704410055c0094015704b70055c189c015700910055c2cb4015701fd0055c2dec015702d70055c0bbc015700ab005dc339c01770b01005dc190c01770d13005dc035401770927005dc11bc046900ab801e802ae03fa00ab85bd802ae004600ab8018802ae0a8e00ab8643802ae004a00ab8275802ae000a00ab863a802ae15e600ab81dd802ae003607ce8052c008c014b00310052c151c014b0ced0052c323c014b01fd0052c0094014b04eb0052c0014014b04c30052c0d34014b08210052c0694014b01a10052c0d44014b0c7501a940046004600118018800460a8e0011864380046171200118009800461a1a001186678004619da0011864780046007a001180fe80046004a0011825b8004609d60011800580046000a0011826180046002200a58052802ae067e00ab81a8802ae069200ab8410802ae174a00ab863a802ae10de03528052c0014014b04d90052c3434014b00310052c333c014b00a30052c0044014b00a50055c04b4015703170055c10ac015700230055c151c01570c870055c2e24015700130055c2cb401570ced0055c323c0157003d0055c0094015704b70055c002c015706030055c14e4015705350055c14c40157052d0055c1044015700030055c2414015700650055c0474015707810055c02ac01770397005dc156c01770399005dc2d5c01770a5b005dc1b740b2d00ab8002802ae09b200ab8011802ae006200ab82a3802ae190e00ab85c4802ae002600ab8482802ae029e00ab8676802ae191e00ab801e802ae004a00ab8177802ae015600bb8454802ee0f0600bb82f8802ee12e600bb80a183332015700050055c1364015700030055c104401570b7b0055c008c015700310055c151c01570c870055c2e240157000b0055c100c015704250055c105c015708990055c2bcc077900a5822280296088200a5868680296004a00a5801880296096e00a5831380296004600a582a380296190e00a585c480296165a00a586678029619da00a586478029603fa00a5827580296000a00a582418029608fe00a58240802960eba00a583bf80296090a00a581a68029607ae00a585208029607be00a581cd8029618ea00a584f680296160203628051c008c014700310051c151c01470c870051c2e24014700130051c33b401470c8f0051c00f40147000b0051c0014014704d90051c028c014b034d0052c0e6c014b03f904484028e013200a380118028e006200a382a38028e190e00a385c48028e002600a386768028e191e00a3801e8028e001600a380508028e067e00a380a08028e174a00a380a7812b2014300990050c008c014300310050c151c01430c870050c2e24014300130050c33b401430c8f0050c00f401430b7b0050c002c014300050050c136401430d0d0050c1044014308910050c241c0143040104eb40266004600998018802660a8e00998643802661712009980098026619da009986478026616f60099801280266096e009980028026609b2009981a480266076a009981eb80266082209068008c008c002300310008c151c00230c870008c2e24002300130008c2cb400230d0d0008c333c00230ced0008c323c0023003d0008c0094002304b70008c002c002300050008c1364002304130008c024c002301330008c0264002300970008c00440691009980028026609b200998676802660732009981a58026607f208908008c0014002304d90008c04cc002304130008c008c002300310008c151c00230c870008c2e2400230b2d0008c343400230ccf0008c00f40023000b0008c33b4002306030008c14e4002305350008c14c40023052d0008c025c002300990008c29e40023033f0008c2bcc00230beb0008c00440143041705de4024e0046009380188024e0a8e009386438024e1712009380098024e165a009386868024e199e009386768024e191e0093801e8024e16f6009380128024e096e0093818b8024e000a0093826c8024e069a009381eb8024e07be009381dc8024e0006009380878024e003608008048c008c012300310048c151c01230c870048c2e2401230b2d0048c343401230ccf0048c33b401230c8f0048c00f401230b7b0048c0094012304b70048c13ac012303190048c002c012302ef0048c0014012304d90048c1134012304450048c111c012304410048c0c54012302b50048c0acc012304f70048c0244012704c50049c189c01270b010049c329c012709270049c11bc0127045f0049c0354012700930050c0284014700130051c04cc014703630051c0f5c0147039b0051c284c0bf900a1801280286006200a1825b802861a1a00a1866780286004600a182a380286190e00a185c480286165a00a1818a8028619da00a1864780286012200a1815980286088a00a18220802860c4e00a1858080286012600a1800580286007a00a1827580286056a00a1827b80286000a00a1818c80286098a00a1822380286089a00a181778028616f600a1865380286124e00a182378028608be00a1806a8028605d200a1826c80286013200a181cc8028607aa00a181ef8028607ca00a1821280286027e09fe804cc009401330031004cc12dc01330d0d004cc333c01330023004cc151c01330c87004cc2e2401330b2d004cc111401330441004cc189c01330b01004cc024c01330005004cc136401330ced004cc025c0133033f004cc0d4c01330bb701a44025e0006088c8049c343401270ced0049c180c012705390049c14d4012705310049c14b4012705290049c0c740127082f0049c0cb4012703230049c27b40651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9386868024e19da009380028024e0c62009380128024e0046009380188024e0a8e009380088024e04d2009386478024e0576009380fe8024e090a009382758024e14a60093813d8024e0c7e009385bd8024e0902009381878024e0dda0093811f8024e092a0093832d8024e05ea009382458024e061a0093831e8024e0622009386438024e1712009380058024e09b2009382418024e08ea0093867a8024e03aa009383668024e0b92009383968024e08ae009383748024e037e009381418024e0d22009381828024e0122009381a68024e07720093836d80d8a01230133066440046004600118018800460a8e0011867680046191e0011801e8004603fa001186438004605ae001180128004609d6001185c480046001600118177800461a1a0011830180046090a00118667800460122001180088024e08ea009380ea8024e046e009383968024e08d6009383218024e16ae009382938024e0a56009382978024e0a66009384cf8024e0f0a0093829b8024e0f0e009385758024e1016009383a28024e0bf6009382a48024e0bbe009382bb8024e034a009385848024e02b609868008c008c002300310008c151c00230c870008c2e2400230b2d0008c33b400230c8f0008c00f4002301fd0008c0094002304b70008c13ac0023000b0008c001400230d0d0008c1214002300110049c0c7401270a830049c0cc40127032d0049c0cbc012703230049c0ca4012705270049c1524012705a30049c14ac0127) (ReplayFast.packedGroup 0 0x9382218024e0882))))
def a11 : List (Nat × Nat) := [(8,0xf0070030415e093), (72,0x8003c81d80e206c02c013c060029), (73,0x3c01820af056824c100079), (75,0x2000f206803081780a00380148080032011), (76,0x78030415e0930340140098011), (80,0x1e00c105782b01260710340140032011), (81,0xf006082bc15809304001a00a0011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb890005c13ac001704b70005c151c00170a530005c321c001702d70005c0044001701dd0005c01a400170c850005c09ac00170ccf0005c2cb400170c730005c2ccc0017050f0005c002c0027031d0009c0cb4002703290009c172c002703330009c17dc00270bb70009c17e4002703230009c0cdc002702b9059f4002e0022000b80118002e004a000b80188002e09d6000b818c8002e0a8e000b82428002e14a6000b80ee8002e04d6000b85998002e0a1e000b86438002e1712000b80348002e165a000b86868002e199e000b86428002e096e000b818b8002e0016001380028004e09b2001386768004e0026001b83048006e0036003d81a4800f607aa003d81ed800f60006003d80ce800f60d56003d808e82d2a00370ced000dc0044003701dd000dc00c400370069000dc008c00370547000dc321c00370609000dc2e2400370013000dc0094003704eb000dc0c6400370485000dc294c0037026b000dc2ccc0037050f000dc2cb400370d0d000dc333c00370c85000dc12dc0037000b000dc130c0037001b001ec2084007b0351001ec044c007b019d001ec2b44007b0773001ec0ce4007b02cd05804006e19da001b80088006e03ba001b80188006e00d2001b80118006e0a8e001b86438006e0c12001b85c48006e0026001b80128006e09d6001b818c8006e090a001b85298006e04d6001b85998006e0a1e001b86428006e18e6001b85968006e1a1a001b86678006e096e001b80058006e000a001b826c8006e0006001b83558006e0042001b80178006e023a001b801e8006e0112001b800d8024e169a009383e78024e03fa0093850a8024e19ea009384fa818aa011303b70044c043c0775003d8390800f6076e003d81dd800f6033a077a8008c008c002300310008c151c00230c870008c1214002300250008c13ac00230a530008c12dc00230b890008c002c002304430008c110400230d0d0008c33b4002300050008c18c4002304d90008c120c002304810008c111400230c8f0008c2dec002301fd0008c00f4002300110044c09a4011302bb0044c09ec0113063f0044c028c011306ed0044c122c0113023f0044c1254011305630044c196c011302650044c0bd4011302cf0044c02240127032f0049c0d34012703d70049c0ee4012700fd0049c000c012706ab0049c00840e410089805180226004a0089801880226096e008985c480226000a0089826c8022601120093804980266020a009981ed80266026600988049c0224012700230049c00c4012705470049c33b401270c8f0049c00440127027b0049c0094012702690049c1114012704b70049c120c012702bb0049c07f4012704850049c13ac01270a530049c18fc01270b7b0049c1204012700a30049c1bb40127048b0049c158c0127023f0049c0994012702cf0049c024c014304430050c110401430d0d0050c0014014306310050c12540143065b0050c0bd40143003d0050c321c01430b890050c002c014304d90050c180c014305390050c14d4014305310050c14b4014305290050c2ec4014300fb0050c0284016704130059c066c016701330059c02ac01670a790059c0cf4016703430059c0d4c016705270059c2964016706230059c2bcc0167052b0059c15540167081d0059c02cc01770c0b02974022601260089805180226002200898011802260062008982a38022619da0089864780226007a008985bd802261a1a00898044802ee15e604e88055c000c015708910055c101c1a3d00a1801180286006200a182a38028619da00a1864780286002200a1813d80286004a00a1813480286088a00a1825b80286090600a1815d8028603fa00a182428028609d600a18529802860c7e00a185bd80286090200a18051802860dda00a18245802860ac600a1811f8028604ca00a1816780286088600a18220802861a1a00a18002802860c6200a1824a802860cb600a1817a80286007a00a186438028609b200a18050802ae066600ab81dd802ae000600ab8481802ae004207208049c008c012700310049c151c01270ced0049c323c012700110049c0aec012701fd0049c1214012700250049c13ac01270a530049c09ec0127063f0049c2dec012704810049c028c012706ed0049c0bfc0127003d0049c321c012704b70049c2e240127000b0049c0014012704d90049c3434012704830049c11fc0127075d0049c1dfc012700930055c0284015703330055c0f6c015700130055c000c015705a30055c2904015701050055c1aac015705e10055c053c014b014305d74028e002200a380118028e006200a382a38028e19da00a386478028e03fa00a380128028e096e00a382758028e000a00a3863a82cf2014300230050c00c4014305470050c33b401430c8f0050c0044014302bb0050c0094014304b70050c13ac014303190050c2764014303510050c04841679009380118024e0062009382a38024e19da009386478024e00220093815d8024e03fa009382428024e004a009382758024e14a60093813d8024e0c7e009381868024e04d2009385bd8024e096e009385c48024e0886009382208024e1a1a009380028024e0c620093826c8024e0c060093829c8024e0a6a009382988024e0a5a009382948024e0902009382228024e061e009382098024e0dda0093811f8024e092a0093832d8024e05ea00938049802860c4e00a184dc80286014a00a18099802860cde00a180b380286014200a384128028e020a00a28050c0094014300310050c12dc014300110050c1114014304410050c3434014306270050c26e4014300230050c151c01430ced0050c323c0143003d0050c2dec01430c870050c2e24014300ab0050c172c014301050050402ae000a00ab826c802ae1a1a00ab8390802ae107200ab800180c7a014b00230052c00c4014b05470052c33b4014b0c8f0052c2dec014b0c870052c2e24014b000b0052c0014014b04d90052c3434014b032f0052c0d34014b080b0052c0ee4014b03630052c000c014b0a070052c0fd41131) (ReplayFast.packedGroup 3 0x1186868004619da0011818e8004606660011819680046021e001183ca8004617120011830180046150600118293800460a56001182978004611da00118299800460a6e001184928004608fe00118240800460cf20011866780046133e00118242800460662001182a480046001600118192800460f0e0011854e8004612f6001184d78004605e2001184fc800460b9e001180028004609b20011820880046088600118220800460c620011821f800460226001180ce800460fd2001182588004606020011809980046025e001182d48004602560011819780046113e001180748004601ea0011813580046047e065a8005c343400170ced0005c1214001700250005c008c001700310005c0c640017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6030009c267c002704850009c0cc4002705490009c002c002703250009c14cc002705370009c1e1c00270b890009c2a74002705cf0009c0c64002703170009c0014002705390009c14d4002705310009c14b40027031b0009c09ac002704cd0009c240400270d1b0009c2ccc00270cd30009c156c00270b7b0009c0b9c00270ab70009c02c40b95) (ReplayFast.packedGroup 0 0x9c343400270a830009c149c0027052b0009c14bc0027))))
def a12 : List (Nat × Nat) := [(5,0x30415e093), (8,0x7c038018209303e8134040010), (9,0x1c508003f41e20cf0648304126010), (82,0x5c0100071035813c09a030), (85,0x2a00d005802800e0060029010006402200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380578008e07d20023829c8008e0a6a002382988008e0f22002384db8008e00ea002384288008e0ce20023816d8008e0602002384ae8193200270d0d0009c0cac002700110009c0ca400270a830009c149c0027052b0009c14bc002705330009c14dc002707870009c1214002703310009c15240027000b0009c0c9400270ced0009c0c74002700050009c1364002706030009c14e4002705350009c14c40027052d0009c2dec002702b90009c13e40027053f0009c172c0027097b0009c267c002707850009c151c002707910009c26bc00270a9d0009c00240027093f0009c25bc002706c50009c01d4002707930009c19c4002702970009c0794002703010331400461a1a001182428004605e2001180088004e08d6001380098008e058a002380118009617ce0025818c800960b9e002580188009608ea0025800d8009603ca002582a380096137e00248018c343400630a830018c149c0063052b0018c14bc006306030018c1214006300110018c008c00630be70018c267c006303310018c15240063000b0018c0c94006305330018c14dc006307870018c0bc400630be10018c2a74006303170018c2dec006305cb0018c0014006304d90018c14e4006305350018c14c40063052d0018c334c0063055b0018c02c4146900258686800960c0600258541800960a4e00258295800960a5e0025817880096090a00258008800960046002585f38009613f20025818c8009608d60025800980096058a002582e78009602420025819a80096065a0025808980096199e0025829c800960a6a0025829880096000a002580058009616f6002582e5800960f22002584cf800960662002582a480096064a00258299800960a6e002583c38009617c20025854e8009612f6002584d7800960eee002582fd8009609b20025849f80096017e002586138009612de0025858a80096018e0025809381b12004700130011c0c24004700110011c0bc400470d0d0011c2a0c004705270011c14ac0047052f0011c14cc004705370011c1e1c004705fb0011c002c004703250011c0cc400470ced0011c0c74004700050011c1364004706030011c1d2400470d1b0011c263c004700af0011c17cc0047093f0011c2774004700bf0011c2b2400470c410011c304c00470b890011c25ec0047099f0011c23b400470c230011c333c00470ac30011c26bc004701890011c049c004707f10011c1adc004706ad0011c10ec1751001381788004e1a1a001385418004e0a4e001382958004e0a5e001382998004e0a6e001383c38004e0bf6001380058004e064a001380028004e09b2001383018004e065e0013803f8004e0026002383a48008e1a36002380578008e0be6002384ee8008e017e002385648008e0356002385c48008e12f6002384cd8008e1846002384d78345a002700110009c11ac002702f10009c343400270a830009c149c0027052b0009c14bc002706030009c121400270be70009c0ad4002703190009c173c002709f90009c0484002700130011c277400470b3d02a34004e1a1a001383018004e1506001382938004e0a56001382978004e05e2001382428004e0022001385f38004e13f20013818c8004e08d60013815a8004e0b9e001380908004e066a001381978004e17c2001384cd8004e11da001384cf8004e000a0013826c8004e0016001381928004e00fe001382998004e0a6e001383c38004e0662001382a48004e19da0013818e8004e065a001386738004e124a001380898004e0b86001380ad82842002302f10008c343400230a830008c149c0023052b0008c14bc002305330008c14dc002307870008c1214002303310008c15240023000b0008c0c94002300050008c1364002306030008c14e4002305350008c14c40023052d0008c14a4002307950008c0ccc002303190008c2e24002305cf0008c25ec0023099f0008c26bc00230a9d0008c0044002702d90009c02fc00270d1b0009c151c00270b7b0009c172c002707910009c004c0047001b0011c0cbc0047007f0011c04cc004700230012c1fcc004b02ed0012c02e4004b091d04144008e1a1a002381998008e19da002383018008e0a720023829a8008e0a62002382968008e0a52002380d28008e09d2002381968008e0c460023826482f1a003702b904804004e1a1a001380058004e1506001382938004e05e2001380088004e017e0013868d8004e16f6001382e58004e0a56001382978004e0c06001383ca8004e133e001382428004e0662001382a48004e064a001382998004e0a6e001383c38004e17120013854e8004e062e001380028004e09b20013829c8004e0a6a001382988004e0a5a001386698004e0ab600138058828d200230d0d0008c2a0c002305270008c14ac0023052f0008c180c002307950008c267c002304850008c0cc4002305490008c002c002303250008c14cc002305370008c1e1c00230b890008c2a740023097b0008c26bc002308ed0008c173c002303190008c1e3c002305210008c0c8400230ced0008c0c74002300050008c1364002305390008c14d4002305310008c14b4002305290008c0044002709dd0009c346c002705470009c2dec002704c90009c172c00270a570009c02e4002708f30009c28c4002700770009c01fc002703230009c33bc065d0011868680046150600118293800460a5600118297800460c06001183ca80046133e00118242800460662001182a480046001600118192800460a660011829b800460f0e001185c480046153a001184bd80046135e001181788004613f2001184768004606320011818b800460666001183bb8004619da0011818e80046000a0011826c80046199e0011819680046124a001180878004600220013829d8004e00360013818d8004e1a36001381598004e0026002381978008e00fe002380d28008e15b204ae800dc2e2400370925000dc0c5c003702f1000dc151c003701a9000dc2d2c0037012b000dc03d4003700e7000dc03a400370813000dc21840be1) (ReplayFast.packedGroup 3 0x5370012c1e1c004b05fb0012c004c004b07490012c002c004b0d1b0012c17cc004b09b10012c180c004b00110012c1e14004b03170012c0014004b04d90012c24fc004b07770012c33b4004b031d0012c1044004b03250012c14e4004b05350012c14c4004b052d0012c14a4004b04610012c331c004b0b7f0012c249c004b0bd70012c2924004b010d0012c14ec004b0c9101994008e03ca002386868008e0022002381948008e052e0023823a8008e000a0023826c8008e19da0023818e8008e1506002382938008e0a56002382978008e0c06002380058008e1a36002382f98008e0f0a002380048008e064a002384bd8008e135e0023849f8008e0a660023829b8008e0f0e002382fd8008e0e92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2382f98008e12f6002384d78008e11da002384cf8008e000a0023826c8008e127e002382998008e0a6e002383c38008e0bf6002383a48008e015e002381848008e07d2002380f28008e004a002382e58008e136e00238011800c6030a0031818a800c605920b108012c3434004b032b0012c2a0c004b05270012c14ac004b052f0012c14cc004b) (ReplayFast.packedGroup 1 0x8e1a1a002380058008e064a002381958008e0c06002385418008e0a4e002382958008e0a5e002380098008e1a36))))
def a13 : List (Nat × Nat) := [(8,0x60824c09a010), (9,0x3fc1e20e40670304126010), (13,0x7f83c41c80cf062830415a093), (17,0x78839019c0c506082b4126010), (18,0xf1072033818a0c105b82c0126010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb001ec0014007b0461001ec331c007b08e3001ec26ac007b0927001ec29c4007b0a67001ec037c007b0c11001ec2d140d6900318008800c6171200318004800c6002a00318002800c609b20031803e800c608fe00318600800c6063200318005800c61a1a00318676800c60c060031829c800c60a6a00318298800c60a5a00318294800c605e600318667800c6132200318503800c6059200318297800c60f0e00318295800c60ea6003182fd800c60eee00318293800c608c200318663800c6115600318471800c60e920031853c800c6124e00318538800c6136600318208800c6138e00318608800c6114200318108800c61742003180ca800c613b6003186488177a002300090008c0014002304d90008c01f4002303090008c2e24002303170008c343400230ced0008c180c002305cd0008c102c002300570008c21a4002300750008c0274002308b50008c0044006300250018c2dbc006301030018c264400630a070018c14bc006307870018c14ac006305fb0018c149c006307490018c29e4006309b30018c000c0063004d0018c2254006306710018c2174006301610018c058c0063015f0018c17ac006304270018c04e40d9100258004800961712002580028009609b2002584348009600e20025800a800961a1a00258676800960026002582938009614f20025854a80096009a002585ab8290a00270b890009c00240027000b0009c0014002704d90009c343400270ced0009c14ac00270d1b0009c14bc00270b130009c0b64002700bf0009c23640b7500118004800461712001180028004609b2001184348004600e20011800a80046063200118005800461a1a00118676800460c060011829c800460a6a00118298800460a5a001182948004608920011822280046088600118225800460026001184938004619a6001180fb8004605c600118012800460a4e00118295800460a5e001184c880046156200118008800c6003600318589800c60d320031816c800c60c760bd68012c002c004b00130012c334c004b01e50012c0ae4004b00090012c2e24004b00050012c1364004b08690012c01d4004b00730012c015c004b007d0012c0c64004b0d0d0012c33b4004b04850012c1104004b047f0012c29e4004b00030012c2aac004b06710012c29c4004b03010012c1324004b0a650012c333c004b05470012c01341529001380048004e1712001380028004e09b2001384348004e00ea001380388004e00e60013802b8004e002a0013803e8004e0016001386868004e19da001382228004e0b9200138009800960a5e00258295800960a4e0025853c80096114a00258001800961556002583ab800961792002585388009608ea002580f28009605b60025826480096197a0025866780096059a06ba8009c002400270b890009c0014002704d90009c21a4002700710009c00540027007d0009c002c00270d0d0009c33b4002706030009c264400270ab10009c2ad4002700110009c2c4c002702d90009c02fc002708d902dd4004617120011800480046002a0011818c80046000a0011826c800461a1a00118676800460c060011829c800460a6a00118298800460a5a001182a38004600360011819f800460ab60011844e8004616ae0a428004c002c001300050004c136400130d0d0004c33b4001306030004c14e4001305350004c14c40013052d0004c12140013031d0004c2a0c001303310004c0c94001305270004c15240013052b0004c14bc001305330004c14dc001307870004c008c001303170004c0c64001305cf0004c267c001300130004c2e2400130a9d0004c0c6c001309b30004c346c00130b7b0004c172c001300090008c0cbc0023001b0008c334c0023055b0008c1724002300b10680400261a1a00098541800260c060009829c800260a6a0009829880026000a00098005800260a4e00098011800260632000985c480026062e000980098002606360009868d8002616f6000982e5800260f2200098242800260662000982a480026064a00098295800260a5e00098299800260a6e000983c380026133e0009854e8002612f6000984d78002609b20009867680026063a00098008800260f0a00098004800960eee0025803f8009613360025809a80096143600258338800960a760025803a8009615e60025805881e82002700050009c136400270d0d0009c33b40027031d0009c2a0c002705270009c14ac0027052f0009c180c002700110009c008c002707850009c00240027099f0009c25ec002703190009c14cc002705370009c1e1c002704850009c0cc4002705490009c002c002703250009c14e4002705350009c14c40027032b0009c151c002700130012c26bc004b0a9d0012c24fc004b032f0012c04d4004b00250018c172c0063096f0018c1e44006307a10018c01d40ce100258686800961506002582938009600460025818c8009600260025819780096000a0025826c800960016002582a380096127e0025819580096090a00258198800960a9200258192800960a5600258297800960a660025829b800960f0e0025830180096133e0025854e800960022002583c280096062e002582fd8009619da0025818e800960a720025829a800960a6200258296800960a52002582308009616f600258663800961156002585bf800960e92002584938009605da002585eb8009603320025820a81f020047000b0011c14fc0047072b0011c2dec1a35001386868004e0022001381948004e0026002382778008e047a0023829f8008e08c201cc8009c34340027032b0009c004400270a830009c149c0027052b0009c14bc002705330009c14dc002707870009c17ec002703e90009c002c002703250009c0cc4002700050009c1364002706030009c14e4002705350009c14c40027052d0009c0b4c002700130011c1d2400470d1b0011c2374004705f30011c25ec0047099f0011c1e14004709af0011c008c004b055b0012c2864004b05cb0012c1184004b08ab0012c08440049) (ReplayFast.packedGroup 3 0x481001ec1494007b0a79001ec000c007b003d0034c26cc00d30b570034c0efc00d3083f0034c1d2400d309eb0034c238c00d309850034c17ec00d30a710034c00bc00d30b7d061a400f60012003d8002800f609b2003d8676800f614f2003d8001800f61712003d800a800f600fa003d818c800f6062e003d8301800f6088a003d8221800f60882003d818d800f6009a003d83d8800f60d56003d81fb800f600b2003d8017800f600e2003d807c800f614b6003d83ed800f60a42003d801e801a60ea6006981df801a60a5e006984d8801a612f60069807a801a607e6054a801ec296c007b0521001ec33b4007b0a79001ec2e24007b0009001ec0054007b047f001ec3004007b0319001ec0c5c007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x318018801a6007a00698293801a60a560069868d801a60026006982af801a60a5e00698038801a608c200698663801a60a66006984cf801a60fb600698614801a6124e0069829b801a600d605f0801ec2e24007b0009001ec0054007b0005001ec1364007b007d001ec11fc007b0c01001ec002c007b0d0d001ec33b4007b04c3001ec120c007b) (ReplayFast.packedGroup 1 0x318008800c6171200318004800c6002a00318002800c609b20031803e800c6001600318301800c60a720031829a800c60a62))))
def a14 : List (Nat × Nat) := [(4,0x304126010), (8,0xe283c418209303700f806e02f), (9,0x2fc87142200fe060824c0a000e), (17,0x2fc8710182093), (18,0x1c507f030412606e02800f806e02f), (24,0xe283f81e20c104981b807c02f), (30,0xba01c507f030412606e02800f806c02f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d0037c002c00df02ed0037c238400df03190037c33b400df06030037c14e400df05350037c14c400df09b30037c151c00df00730037c157c00df03430037c1d4c00df03bf0037c149c00df00030037c14bc00df0b570037c29bc00df09910037c2ac400df09850037c006c00df006f004cc334c01330391004cc003c0e05007382a3801ce171200738004801ce002200738034801ce002a00738002801ce09b20073803e801ce05da00738005801ce089a00738225801ce00ae0073805c801ce016200738493801ce170a00738237801ce03e200738170801ce0d6600738038801ce013200738293801ce16ae0072804cc151c01330319004cc002c01330603004cc14ac01330d1b004cc14bc01330ab1000d401ce001200738002801ce09b200738686801ce19da0073853c801ce14e200738537801ce00060073848e801ce130a007380de8333a00d3000b0034c001400d302ed0034c238400d30b890034c0c6400d300090034c33b400d306030034c14e400d305350034c14c400d304c30034c0e0400d307510034c157400d30a770034c1d6c00d3052f0034c149c00d309910034c2ac400d3097b0034c296c00d305210034c00c400d3007f0034c165c00d300730034c0e3c00d300930034c151c00d3001b00344024e0016009380028024e05da009384708024e0c060093829c8024e0a6a009382988024e0eb6009385c48024e06320093818b8024e1a1a009382248024e088a009382218024e08960093818d8024e12e2009380548024e0d320093833380db200ff000b003fc180c00ff0539003fc14d400ff0531003fc157400ff0527003fc001400ff02ed003fc238400ff075b003fc2e2400ff0319003fc0c5c00ff0d0d003fc111400ff0443003fc2d5c00ff031b003fc25c400ff00a9003fc1a6400ff0b4701b6400c6001600318301800c60a720031829a800c60a62003182ae800c60a4e00318676800c609860031853b800c6001200318026800c616ae0a428008c00240023000b0008c33b4002306030008c14e4002305350008c14c4002304c30008c00440063055d0018c29dc006305270018c00c400ff004d003fc2d5c14850031803f800c60062009383018024e0016009380088024e0ea2009382978024e12f6009380048024e1712009381c08024e0a720093829a8024e0a62009382ae8024e0a4e0093852d8024e0a42009384f78024e0a660093829b8024e1322009383a38024e06320093818b8024e000a0093826c8024e1a1a009380448024e06ae009385ab8024e0636009385898024e1966009386068024e074e0093826480db2011306030044c002c011307510044c14bc0113097b0044c002401130b890044c0e04011305390044c14d4011305310044c1574011305270044c296c011305210044c27bc01130ab10044c264401130ced0044c130c01130a770044c0c64011300050044c136401130d0d0044c01cc0113038f0044c006c01130cb30044c151c011303a70044c24fc011304c90044c302c06d9007f8018801fe0c06007f8005801fe0022007f83a8801fe0a5e007f84bd801fe0012007f85c4801fe0702007f829c801fe0a6a007f8298801fe0aba007f8293801fe14b6007f8290801fe13de007f8299801fe0a6e007f84c8801fe000a007f826c801fe19da007f8261801fe14ee007f8001801fe0e8e007f818c801fe062e007f8686801fe102e007f84d8801fe00d2007f818d801fe009a007f8589801fe1966007f8010801fe01f2007f8606801fe074e007f8079801fe1962007f84ee801fe037a007f81d2801fe0f0a007f846c801fe01c607be8034c130c00d3000b0034c205c00d303810034c180c00d305390034c14d400d305310034c157400d305270034c296c00d305210034c1d4400d3052f0034c25ec00d30ab10034c002400d30b890034c264400d30ced0034c29dc00d307470034c0c6400d304410034c11fc00d305470034c2d5c00d3059b0034c133400d305970034c290c00d30069003fc01cc00ff038f003fc079400ff0901003fc2ccc00ff0315003fc34e41019007381fa801ce0012007384f7801ce000a0073826c801ce088a00738221801ce0882007381fc801ce010a0073860b801ce001e00738211801ce147e00738037801ce0d82007381f8823d200d303f50034c002400d305270034c33b400d30b570034c290c00d306030034c25ec00d30b890034c27bc00d309910034c001400d304d90034c000c00d30c830034c01a400e707570039c0fe400e700850039c21cc00e7000f047a401a60a8e00698301801a615620069818c801a60016006980f2801a619de00698480801a6190a00698662801a6062a0c648018c180c0063000b0018c0044006307510018c14bc0063097b0018c002400630b890018c0e04006305390018c14d4006305310018c1574006305270018c296c006305210018c27bc006305330018c14dc00630ab10018c2644006300050018c136400630ced0018c130c00630a770018c000c006307470018c0c64006303a10018c118400630b7b0018c331c006308e30018c205c006309270018c0db4006300390018c3034006309f30018c1f3400630b130018c048c0063038f0018c151c00630cef0018c240400630315054d4004617120011818c8004600120011800580046000a0011826c800461a1a00118676800460c060011829c800460a6a001182988004600fa0011800a80046002200318018801a616f6006982af801a60ea600698293801a60a5e006984c8801a6156200698034801ce0a8e007385ab801ce0036007381ac801ce148600738669801ce113603908034c2dec00d307530034c14bc00d305330034c14dc00d306030034c14e400d305350034c14c400d3055f0034c149c00d303830034c296c00d305210034c23b400d3097b0034c002400d30b890034c264400d300050034c136400d30ced0034c0d0c00d300030034c0c6400d303170034c343400d3031b0034c013400d30d1d0034c1aac00d303b70034c3034114d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d834c80076000a001d826c80076127e001d8008800760012001d8676800760892001d8220800760896001d800a800760292001d80a68007600e6001d85bd8007600de001d802b80076014e001d800e801960a6e00658503801960a6600658297801960a56006582938019614f20065800180196009a0065866f801960042006580328026600e2009985558026610aa009985e4802660b5a00998538802660eae0099816d8026605c2009980ff802660c760099823a8026603ca009982c0802660f16009980dd8162a003b0b7b000ec01bc003b00a7000ec0014003b04d9000ec015c003b0b89000ec0024003b0015000ec103c003b0d0d000ec002c003b093f000ec0c64003b0317000ec33b4003b0603000ec1114003b0443000ec1104003b0787000ec17c4003b0803000ec267c003b0431000ec10ac003b00e1000ec1c8c003b052f000ec234c003b0075000ec026c003b052b000ec0b84003b0527000ec341c003b0a79000ec296c003b0859000ec1f84003b0521000ec00740a95007385c4801ce029a007380a4801ce131e0073846e801ce0bba007381f4801ce0f0e07608037c1d4c00df08070037c14bc00df05f10037c14dc0a65001185c48004606320011818b8004600120011800580046000a00118686800460022006f8176801be11c2006f8034801be002a006f8037801ce063600738576801ce014e0d1c8037c2e2400df00090037c004400df00690037c005400df00050037c136400df) (ReplayFast.packedGroup 0 0x1d8221800761a1a001d800580076088a001d818c800761712001d818b800760636))))
def a15 : List (Nat × Nat) := [(8,0x1c5078830412606e), (14,0x38a0f1060824c08202f), (24,0x60824c05c021), (52,0x38a0f1060824c07e02e), (55,0xb604981a80cc036), (57,0x1c507f024c0de02f), (63,0x38a0c104e824c07e02e), (68,0x38a0ff078830412603e01b80b804001d), (73,0x38a0c1049810407e02e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4450003c110c000f04410003c240c000f00710003c001c003307b1000cc21f400330c29000cc01640033006f000cc01b40a95000780088001e00ca000784058001e0012000780028001e09b20007803e8001e1712000780a38001e0002000783a98001e0a5e000780828001e002a000786768001e0686000784818001e029e000784ce8001e0052000783c38001e1006000783018001e0a720007829a8001e0a62000782af8001e0a4e0007852d8001e0a42000784768001e12f6000780018001e0822000782fd8001e0016000782228001e0886000782208001e19260007805e8001e0e92000785ab8001e14de000781fa8001e0f3a0007868f8001e0852000784098001e000e0019826480066114e001986618006600560019800c800761a0e001d82a5800760c26001d81708007601d6071e8003c180c000f05390003c14d4000f05310003c157c000f05270003c29bc000f0ced0003c0d0c000f03b70003c339c000f084d0579400060c060001829c800060a6a00018298800060a5a000182948000600ca000183c38000610060001852c800060012000185c48000600220001840580006020a000180a380006090a00018575800060a92000182fd80006002a000180058000619da0001822680006089600018034800060a4e00018295800060a5e0001855880006133e00018476800060aa60001800e800060aaa00018012800060072000182a3800061a36000180008001e05da0007805c8001e0162000784118001e124e000785c28001e15e60007848e8001e0992000782378001e03de000782d78001e0c2a000785408001e0696000781888001e0a9a000784928001e02760d088000c180c00030b890000c0024000300150000c051c000301050000c01a4000305270000c14ac0003052f0000c25ec000300050000c1364000300570000c01f4000304450000c110c000304410000c1ec4000308690000c0004000f00070027c01c4009f054b0027c1e14009f000d0353400e6171200398004800e6002a003980a3800e6020a00398034800e60a4e00398295800e60a5e00398005800e6000a0039826c800e6162600398053800e600e208688012c0024004b0b890012c0044004b00650012c202c004b01050012c051c004b0d0d0012c33b4004b06030012c14e4004b05350012c14c4004b052d0012c14a4004b00390012c029c004b09f70012c2f5c004b00250027c13240e890039816c800e600ca0039800e800e60c06003985c4800e600120039800a800e6002200398405800e6028e00398082800e600d200398293800e60a5600398297800e6133e00398558800e6090a00398575800e60a92003983c3800e6000a00398221800e600160039837a800e609b20039803e800e61a1a00398676800e60a720039829a800e60a6200398296800e60a52003982a3800e61a3600398027800e60676003983ea800e60c12003980a9800e6178e00398004800e6171200398082800e60bf600398676800e611b2003984af800e600720089831180226109e06148027c07fc123900398242800e614aa00398002800e609b200398676800e6060200398099800e6025a003981a8800e6113e0039811f800e6053a0688800ec2e24003b0009000ec0054003b0011000ec202c003b0147000ec0414003b0069000ec149c003b052b000ec14bc003b0005000ec1364003b0057000ec1e1c003b05fb000ec01f4003b000b000ec180c003b0539000ec14d4003b0531000ec14b4003b0529000ec000c003b001d001cc0134007300390027c010c009f004f0044c151c01130d1b0044c1d14011304c90044c2d9c0113081f0044c18540113074d0044c286c011309f90044c2cf40113013302ef401a6000a0069826c801a600ae00698004801a619da0069853c801a6003a00698026801a616ae0a428032c2e2400cb00090032c005400cb00110032c002c00cb00050032c33b400cb04830032c11fc00cb04810032c1d7400cb05370032c263400cb07610032c281c00cb05330032c154400cb052f0032c14ac00cb07530032c22cc00cb05270032c29e400cb001b0032c007400cb004d0032c2d5c1485001d800480076000a001d826c800760006001d803e800761a1a001d8226800760896001d866f80076113a001d80388007605da001d8058800760d66001d84938007605c2001d8237807c200370147000dc178c0ad9001185c480046063200118004800460016001180028004609b200118676800460022001b800e8006e0a8e001b80788006e00ca001b803e8006e0292001b80a68006e00e6001b85bd8006e00de001b80348006e0be2001b829b8006e131a001b82998006e0036008982978022619a60089829580226016200898293802260eae0089853c80226000608e48034c001400d304d90034c004400d30b890034c019400d301490034c053400d300730034c2dec00d3006f0034c102c00d300090034c01f400d3001d0034c151c00d300f10034c0c6400d303170034c002c00d306030034c0bf400d3099f0034c10ac00d3001b0034c14bc00d30a05066940196003a0065800880196171200658005801960c060065829c801960a6a0065829880196090a006581d5801960ea2006582ae80196006200658034801960a9200658297801960a4e00658299801961562006584cf8019616ae0065829b8019606ae006583c3801960bf6006582b7801960e92006585bd801960112075a800ec0044003b0b89000ec0c64003b0317000ec0024003b000b000ec0014003b04d9000ec3434003b0ced000ec180c003b0539000ec14d4003b0531000ec1214003b093f000ec0c6c003b001d0032c0eac00cb03810032c1d4400cb055d0032c00c400cb00930032c152400cb052f0032c149c00cb05330032c2ac400cb097b0032c267c00cb0a5b0032c14dc00cb05210032c1e1c00cb09ef0032c17ec00cb056f0032c32cc00cb07490032c0e9c00cb0b7b0032c277400cb04c90032c1d6c00cb03a50032c0db400cb00890032c1d341811) (ReplayFast.packedGroup 3 0xbd5000ec26ac003b0a5902aa400661712001980828006610160a068003c002c000f00050003c0004000f08e10003c0bb4000f0b7b0003c01cc000f05cd0003c0044000f0b890003c0024000f0d1b0003c27a4000f05270003c04140079000180048000619da00018301800060a720001829a800060a62000180008001e0abe000781a18001e0a4e0007800380066009a001985ab8290a000f00650003c1e1c000f08030003c180c000f05390003c14d4000f05310003c0004000f055f0003c149c000f0a5b0003c1484000f07530003c14bc000f097b0003c0024000f00050003c1364000f0ced0003c0d0c000f00030003c2e24000f00110003c202c000f01050003c051c000f00150003c01f4000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xced0000c180c000305390000c14d4000305310000c14b4000305290000c11fc0003007d0000c0054000300010003c1184000f0b7b0003c1734000f0cc70003c2384000f08e30003c01cc000f09270003c0bb4000f0cb10003c001c00270bd70009c00f4002705270009c14ac00270013000ec14bc003b002f000ec01c4003b097b000ec2e64003b) (ReplayFast.packedGroup 1 0x300090000c0044000300190000c2e240003000b0000c0014000304d90000c34340003))))
def a16 : List (Nat × Nat) := [(0,0xe2830412602f), (8,0xe283c4182093), (12,0x1c5078024c0a2011), (13,0xe2e0f004981bc09e02f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x785bd8001e07620007861b8001e078a000782068001e0006000782a28001e17120007825f8001e04b6000782da8001e090a000781e18001e0a92000783aa8001e0a660007829b8001e0f0e0007854e8001e0b660007852a8001e04f60007848e8001e05da0007818c8001e0c06000784218001e056e000783278001e05ea000781398001e13f20007813b8001e04aa000784f88001e078e000782d38001e10760007821f8001e09b2000781808001e10d2000780b581af2000b00010002c130c000b00330002c00fc000b0b7905364000e0002000383018000e0a720003829a8000e090a000382248000e0a7e000383008000e0be6000383068000e1012000385bd8000e078a000381e48000e0ab2000383d48000e1366000382958000e1056000381d18000e0a4e000385598000e00060005816c800160b22000585e78290a000700010001c2024000705f30001c180c000705390001c14d4000706010001c0f14000707a90001c20ac0007053f0001c2dec000703c90001c26cc000703a30001c2acc00070a690001c17bc000705430001c11cc000705d70001c0e4c0007000f0001c119c000705a50001c1214000705ed0001c2944000704510001c1364000700850001c12440007048f0001c2a8c000707550001c14cc000705370001c1504000704190001c16c4000704c30001c209c000700030002c202c000b0aa50002c303c000b0c070002c191c000b04dd0002c1a74000b03c10002c29f4000b02f50002c0bcc000b02f70002c1e34000b073f03724000e0002000384138000e1012000382f98000e0c060003829c8000e0a6a000383008000e078a000383d48000e10560003829f8000e16f6000381e48000e1366000381d18000e1566000385348000e0bde000382a18000e08e6000382eb8000e0726000380078000e08ce000382d28000e090a000382f68000e14a2000382288000e09b2000380428000e05fa000383aa8000e0a660003829b8000e0f0e000381f48000e0626000381e18000e0a92000382a08000e0a7a0003805a8000e0832000383068000e0b62000382618000e0892000382238000e0612000382b98000e10da0003853e8000e101e000383078000e04ea000381e08000e0c820003832c8000e020e0003816b8000e05960003854c8000e0d4a000386438000e12e6000380c08000e0e8607a28000c33b4000300090000c00040007060d0001c008c000705270001c29e400070a43030c4000600120001800580006000a0001826c8000619da00018301800060a720001829a800060a620001826180006088a00018221800060882000185c48000600220001800c800060002000383a38000e0702000383a88000e0aba0003853b8000e0752000380188000e0a5e000382938000e0822000380018001e011a000782998001e12f60007852d8001e0a6e000782908001e13de000784818001e0042000780038004e0026001d803f8007606ae001d81fa800760f3a001d836980076003e001d8047800760a96001d8309800761026001d83f580076004e001d820081fba002700070009c002c002700110009c0004002703a90009c0014002704d90009c00240027008d0009c1214002703ab0009c1524002706030009c1d440027052f0009c267c00270b890009c14cc002705370009c1e1c002705770009c0064002700310009c33b4002704c30009c29dc0027097b0009c0e04002705390009c14d4002705310009c1574002705270009c296c002705210009c27bc002709030009c053c0027099d0009c0604002707470009c30340027036d0009c004c003b0927000ec11bc003b01f5000ec0074004b08170012c26c4004b01990012c1f74004b01970012c2cbc004b07cb0662400760026001d8005800760002001d85c4800760c06001d83a8800760a5e001d84bd800760012001d81c0800760a72001d829a800760a62001d82ae800760a4e001d852d800760a42001d84f7800760a66001d829b800760022001d800c800760062001d80028007609b2001d81d48007619da001d82618007614ee001d848180076090a001d81d5800760a92001d84cf800760f0e001d82bb800760e8e001d86068007606da001d804680076029e001d84ce800760992001d85798339a0027000b0009c000400270b890009c180c002707510009c14bc0027097b0009c0024002703810009c14e4002705350009c14c40027055d0009c149c00270a5b0009c1484002709ef0009c14cc002705370009c0044002700190009c00c4002700050009c1364002703a90009c33b4002704c30009c29dc002709030009c1214002703ab0009c15240027099f0009c1e1c002705770009c1d1c00270c0d0009c0db4002700070009c02340027014f0009c2674002700210009c00a4002700030009c172400270013000ec1324003b0745000ec06ac003b0617000ec2d5c003b0813000ec213406ad001380038004e0b9a001380058004e0022001380008004e0752001380028004e09b2001380048004e011a001382428004e0756001382a48004e0c06001383a88004e0a5e001384cf8004e1712001382998004e0a6e001383c38004e0aee0013800c8004e0062001386768004e09860013853b8004e12f6001381c08004e0a720013829a8004e0a62001382ae8004e0a4e0013852d8004e0a42001384f78004e1206001380a78004e133a0013818a8004e0302001385588004e06320013840b8004e1362001380cc8004e0fba001380cb8004e0322001385978004e198a0013840c8004e08d60013823c831ba000f00090003c0044000f00190003c0004000f00310003c0014000f04d90003c002c000f03a90003c33b4000f04c30003c29dc000f06030003c1d44000f052f0003c25ec000f0b890003c0e04000f05390003c14d4000f05310003c1574000f05270003c296c000f05210003c27bc000f09030003c00bc000f0d0d0003c11fc000f03a10003c1184000f0cc70003c2384000f08e30003c249c000f02ed0003c2e6406d9) (ReplayFast.packedGroup 3 0x9845e800260d8a000983578002608660ba88003c0004000f00030003c1514000f00050003c321c000f02d90003c2e24000f03190003c180c000f04850003c1124000f04470003c1d54000f0b790003c0f0c000f035b0003c16d4000f05b30003c0dc4000f03a30003c14cc000f09910003c1524000f00490003c2474000f09950003c0054000f05370003c0f04000f02ed0003c0f24000f07870003c30dc000f0b7b0003c2954000f02030003c17ec000f0a9d0003c0f14000f03b10003c249c000f0b1f0003c001c001308310004c26d4001300710004c054c001309850004c25fc001302cb0004c0c54001307130004c195c00130b770004c09dc0013027304fc4001e0002000784ca8001e0792))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x150004c0c5c001304850004c1e1c00130aeb0004c1d14001305490004c00240023080b0008c0adc0023064f0008c0bd40023000f0008c2a74002307db0008c1b140023006b0008c002c1751000f82158003e085e06bc8005c10d40017043303374002615d6000983c3800260006000985c480026002a0009818b80026028e00098082800260fae) (ReplayFast.packedGroup 1 0x4c0004001304150004c000c001305450004c3134001305bd0004c030c0013016d0004c055c001300d10004c2e240013))))
def a17 : List (Nat × Nat) := [(0,0x182093), (1,0x388093), (2,0x49808403e011), (3,0x990498100042011), (4,0xd5e0ff06f034014009303c818008203e01d80c005e011), (5,0x2f008003c819c0b0027), (7,0x5e0100079032816008a038)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5800080016000e000580028002616f2000981ad80026008603448002c001c000b00010002c000c000b05450002c001400130c870004c0b44001302d90004c2e24001306030004c14e4001305350004c14c40013052d0004c14a4001304c30004c11240013044b0004c005c00130bd70004c16ec00130c4b0004c31340013004d0004c27dc0013091d0004c0d4400130a790004c0d04001308210004c0bb4001305bd0004c149c0013027d0004c134c0013052b0004c18e4001303530004c14bc0013025b0004c1084001305330004c2ac4001300c30004c14dc001301870004c1e1c00130bff0004c17ec001307490004c080c0013000904934001e0002000780018001e0a8a000780028001e190e000781688001e05b2000785c48001e0c060007829c8001e0a6a000782988001e0a5a000782948001e090a000782228001e0886000782208001e000e0013800b8004e008e001386258004e189a001380298004e0022001381b68004e19620013839d8004e0c22001381bd8004e0e7a001385388004e06ee0013840f8004e06fa001385bd8004e04f6001382908004e0a92001382938004e16ea001382de8004e06de001382958004e12de001381bf8004e0a5e001382108004e0a66001384bd8004e01860013829b8004e01a2001383c38004e0ad6001384658004e18b207908008c0004002300030008c151400230c4d0008c312c00230b890008c0c64002306030008c130c002304830008c1204002304490008c11040023047f0008c112c0023091d0008c0bb4002300110009c1d44002703570009c15ec002703a70009c14bc002704d30009c16f40027027d0009c2ac4002708190009c18e4002704210009c096c002700c30009c055c002701870009c312400270bff0009c0ea4002703af0009c0adc0027083d0009c193c00270273023e40046000200118001800460a8a0011848e8004605da001186258004617120011800a800460022001380398004e0026001d800d800760d8a001d800e80086179a0021838a8008608ca0021826c8008600ae03b6800ec0004003b0003000ec1514003b091d000ec0bb4003b0b89000ec0054003b0073000ec1b14003b02dd000ec1f6c003b0319000ec0074004305cd0010c21a4004300610010c017c004306970010c13640043046d0010c1ccc0043001f0010c11c41875001f80018007e0632001f818b8007e088a001f82218007e0882001f83e28007e14de001f81ae8007e0a4e001f806c8007e01b6001f82958007e0a96001f82978007e00da001f82998007e0be20536800ec0004003b05b7000ec000c003b0073000ec1514003b091d000ec0bb4003b0c4d000ec2e24003b044d000ec1124003b001d000fc0d64003f0a6f000fc0dac003f0465000fc0804003f01eb000fc149c003f0927000fc0c34003f052b000fc1054003f07fb000fc26c40a5d001d8170800760002001d82db800760006001d8039800760a8a001d848e8007605da001d86268007605a2001d818c800760986001d8226800760892001d826980076003a001f82328007e0b56001f81008007e03d6001f84168007e0eca001f84938007e061a001f85948007e05ea001f820a8007e00ce001f85e5829fa003b02ed000ec000c003b0b89000ec0004003b044b000ec1a5c003b0753000ec0efc003b03bd000ec11c4003b0bfb000ec14bc003b0a27000ec0c44003b09b1000ec0bdc0ff9001b80008006e0b6e001b80018006e0a8a001b848e8006e05da001b86268006e1896001b80688006e030a001b804e8006e02d6001b82bc8006e0186001b84938006e07fa001b82028006e0842001b81008006e18b6001b800d8007606b2001d826980ef200370001000dc000c00370545000dc2e2400370449000dc112c0037027d000dc18e40037025b000dc247400370201000dc16dc003702ed000dc006c003b0369000ec0dac003b0769000ec0bd41091001b80018006e0906001b823f8006e0902001b83ae8006e0efe001b841a8006e09a6001b84198006e09ca001b80af8006e0e66001b804a8006e00ae04d88009c0004002700030009c15140027091d0009c0bb400270c4d0009c312c002702d10009c2e24002704830009c11fc002704810009c1d740027077f0009c121400270c510009c2fc4002703670009c0f8c002704d90009c16ac002704d30009c0eec002703e70009c137c0027086b0009c1084002700d10061400460006001185c480046002a00118000800460a8a0011848e8004605da0011862680046189600118168800460632001182418004608fe00118240800460eba001182208004616f60011825f8004604060011812d80046124e0011820a800460022001381dd8004e18a2001381b38004e07c6001382ef8004e09b2001384848004e0bf60013802b8004e08a6001383c38004e0ae2001384c68004e0ec20013823e8004e0aa2001381398004e0ada001383be8004e0d8a0013818a8004e01a200c28008c0004002300030008c15140023091d0008c080c002309270008c105400230b890008c12fc0023025b0008c06e400230b7b0008c0054002302ed0008c313400230c4b0008c0b44002304830008c11fc002304810008c1d74002305bd0008c030c002300d10008c05b400230bd50008c0024002305370008c2634002308d10008c1d8400230a070008c14cc002305510008c14bc0023052b0008c1d4c002305270008c29bc00230a5b0008c148400230c470008c0044002707150009c306c09b1001182418004608fe00118240800460eba0011800180046131a001183b0800460aa20011829b800460002001182de800460a8a001185c480046097e0011812d80046123a001180dc8004605da0011862680046089200118269800460c2a001180088004e0ad2001383be8004e0ca2001385aa8004e08da0013815b8004e05ee001383ac8004e0bc60013800d82a82002300030008c0c64002304410008c11fc002302f50008c09cc0023074f0008c11f4002308450008c1dbc0bc5) (ReplayFast.packedGroup 3 0x1585bb800560c9e0015813b8005604ae0015817a80056078e0015832a8005612ce001581658005602d206708009c000c00270b890009c180c002700010009c1d540027097b0009c0e14002705390009c14d4002705590009c14ac002705270009c296c002705210009c23e4002702d70009c1364002705330009c14dc002707870009c1214002703c30009c1524002705b30009c16d4002705450009c0b4c002702e50009c26540027056b0009c0f2400270b7b0009c2954002703b10009c22cc002700b90009c2d6c0027080b0009c0adc0027070b0009c0e4c00270077050b40026000200098001800260a8a000986438002606e2000981d180026166a000984ca80f22000f097d0003c01140781))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1000ac1d54002b0533000ac14dc002b0787000ac17ec002b0485000ac0f0c002b0549000ac000c002b05b5000ac2e24002b0317000ac180c002b0015000bc0adc002f02b1000bc20c4002f03c7000bc31a4002f099b000bc05c4002f0a1b000bc039412cd00158000800560006001582a28005604f6001582098005604da001582d9800560632) (ReplayFast.packedGroup 0 0x2b0137000ac104c002b))))
def a18 : List (Nat × Nat) := [(2,0x24c042011), (3,0x33c180093020008403a019), (4,0xa0049824408001e), (8,0x15c0a004f826412606002080c0038011), (9,0x1c20cd054024c122080034010005e01f), (10,0x3fc1c20cd050024c12208e04001e40dc04902000c0052026), (13,0x9783f814009f04c824c0f206002080c005e01c), (15,0x64027012606601780ac038006)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7000dc312c00370b89000dc121400370481000dc110c003702d7000dc247400370b35000dc06cc00370c87000dc0bb400370697000dc308c003704f1000dc1bdc003704c7000dc1bd400370b39000dc259400370261000dc097400370711000dc294400370303000dc0a4400370bc3000dc0b840037001b0010c009c004300230010c00940043002101d64009e0006002785c48009e0986002780398009e102e002780a582d7a004b00010012c000c004b05450012c001c004b0c4d0012c0b64004b06030012c14e4004b05350012c14c4004b04c30012c008c004b00210012c1574004b08170012c2ba4004b015f03fd4008e0002002380018008e0a8a002380038008e189a002386258008e05b2002383018008e0a720023829a8008e0a62002382af8008e077e002384038008e15d2002384e781fea004300010010c000c004305450010c313400430c4b0010c0c5c004300570010c1664004300d10010c01d40043009d0010c3114004308b50010c0ff4004309cf004a4006e0002001b80018006e0a8a001b816c8006e123a001b81768006e05ae001b86438006e000e001b86258006e074e001b81f18006e076e001b80398006e00360598800ac001c002b02d9000ac0004002b0003000ac1514002b0445000ac1104002b09e5000ac06cc0b11001382248004e05b2001382238004e0952001380008004e0006001382a28004e000e001386258004e0632001382428004e08820013823f8004e08fa0013800980056166a0015852a80056002a0021837c8008604f6002180108008e056e002382e08008e002e0023812a8008e1076002383198008e092a0023827d8008e0cfa002385fc8008e03da0bf48010c001c004303630010c00d406f100158000800560006001582a280056000e001586258005605b2001582408005608fe0015833a8005616aa09e48009c11040027047f0009c000c002703190009c11f4002704490009c0b64002704470009c12a4002704d90009c0004002705450009c001c00270c4d0009c312c002704810009c004c002b0bcd000ac19d4002b04f1000ac1154002b0465000ac195c002b0b55000ac0b2c002b09e3000ac2794002b0c87000ac2474002b0697000ac0bb4002b00150010c25a4004308410010c24dc004300c30010c061c00430c5b0010c012c0043035d0010c2bc40043010b01b340056000200158001800560a8a0015816c80056000e001584f280056123a001581768005613c60015864380056128a0015861c80f7a002704410009c11fc002700030009c0c640027047d0009c1364002700010009c15140027093b0009c001c00270c4d0009c312c00270c010009c2e24002703170009c180c002705390009c14d4002705310009c1214002706f90009c1884002707410009c00b4002700350009c3044002703670009c29bc0027036b0009c0d94002703630009c0d74002705bd0009c149c002705490009c1334002700d90009c035c0027052b0009c14bc002705330009c14dc002707870009c15bc002709230009c061c00270013000ac079c002b0957000ac3014002b01b5000ac30fc002b0bdd00614004e0002001380018004e0a8a001386268004e0c060013829c8004e0a6a001382988004e0a5a0013849b8004e0ab6001380418030a000f00050003c0b64000f00010003c000c000f05450003c0c64000f06030003c14e4000f05350003c130c000f04850003c1124000f04450003c111c000f04410003c11fc000f07550003c2de4000f035b0003c16cc000f082b0003c14cc000f05370003c001c002703450009c12a4002704d90009c0024002700370009c0f04002706fb0009c1cc40027026d0009c0f1400270a7d0009c11f4002701370009c27c400270013000ac0e8c002b01b5000ac294c002b00150010c00840047080b0011c077c004709570011c1a8c004707190011c252c0c6500218000800860eaa00218299800860a6e002183c3800860006002182da800861712002182d980086090a002181e1800860a92002181e4800860ade002181e2800860c06002184768008611e60021826c800860aa60021829c800860a6a002182ac800860612002184c480086078e0021800e8008618d2002180c58008617fe002182ba8008605da0b24800ec1364003b0003000ec0004003b0983000ec021c07250015800080056089200158223800560952001580048005608820015823f8005600060015818c800560b66001583988005608fa0015837d80056078a0015826c8005609860015853e80056026e001582a28005613e200158009800560746001583aa800560a660015829b800560f0e001582fd80056090a001581e1800560a92001582da8005617120015800b800561062001582bb80056002a001d84c180076010e0392800bc0004002f0003000bc1514002f01b5000bc0c64002f01df000bc0adc16a5001580008005616f6001581d8800560006001582a280056089200158223800560952001580048005608820015823f800560632001582d9800560e620015823e800560df6001581e28005609b2001582618005614fa0015809b8005613e200158009800560746001580da80056082600158136800560eaa00158299800560a6e001583018005611da001585c48005611e6001584bd80056070a0015829c800560a6a001582ac800560a56001582938005614b6001582908005611f2001583c3800560bf6001582da800560786001582228005608860015800a8005e00ba0017802d8005e0eea001782a58005e01da0017800b8007616ee001d813b8007604ae001d812a80076078e001d8392800760caa001d83508007603ae001d8165800761062001d844980e4a002f0413000bc0004002f0755000bc14cc002f0537000bc1e1c002f05fb000bc1214002f03c3000bc1524002f0003000bc16d4002f0b89000bc0c5c002f0603000bc0adc002f02b1000bc20c4002f03c7000bc31a4002f099b000bc1e7c002f043f000bc0564002f00f7000bc038c1995) (ReplayFast.packedGroup 4 0x158000800560006001582a280056000e001586268005618960015816c8005609060015823f800560902001583ae80056098600158242800560696001583a2800560aae001581f08005607c6001581cc8005600760015829b800560ec2001582a4800560b7a0015820e80056190e0015853d800560a66001581d380056123a0015859a800560a5e001580398005600f20015817680056184600158539800560ff6001580af80056121a001581db8005609b2001581008306a002700030009c0004002705450009c24ec002700070009c312c002702d90009c120c002704490009c111c0027047f0009c112c002704a90009c136400270013000ac203c002b0731000ac06b4002b04b7000ac114c002b0457000ac1194002b0015000dc1c0400370799000dc006c004300230010c0084004b09650012c0094004f02af0013c30cc004f05c90013c3074004f05bd0013c015407c5002580038009607be0025802080de2004300030010c0004004305450010c24ec004300070010c321c004300210012c010407bd002380018008e0002002382a28008e1276002380038008e1896002382788008e0e82002380208008e005a002381ef8008e1842002180ef8256a00370483000dc11fc003702d9000dc112c00370447000dc203c00370453000dc1cc400370799000dc1c04003702d5000dc119400370449000dc12a4003704d9000dc000400370003000dc15140037))
def a19 : List (Nat × Nat) := [(3,0x24c080021), (9,0x1c809904982440e0021), (10,0x72038015809804982440c0021), (11,0x7f83c41c80e106402bc126091), (14,0x19a0a804981c4080031)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ed000ac267c002b097b000ac001c002b0001000ac1514002b0c4b000ac0ccc002b05bd000ac1214002b0331000ac1524002b032f000ac3134002b02d9000ac2e24002b0325000ac26bc002b056b000ac008c002b00150012c2474004b02ed0012c0094004f03350013c009c0053032d0014c1c5400530bcd0014c2494005304d90014c1194005305cb0014c015c005306c50014c0344005301850014c2a9c005309230014c249c00530203019b4009e00060027818c8009e0882002780008009e0a8a0027823f8009e0b360027815f8009e04fa002783278009e0d2a002781398009e04ee047c8012c0004004b00030012c1514004b02d90012c0054004b091d0012c0bb4004b00230012c1214004b00050012c004c004b03310012c1524004b0b890012c2a0c004b05270012c14ac004b052f0012c14cc004b05370012c1e1c004b06030012c267c004b03250012c15ac004b097b0012c26bc004b001b0012c0cbc004b04cd0012c001c004b0c4b0012c0ccc004b05bd0012c3134004b03190012c14e4004b05350012c14c4004b02d30012c1084004b061b0012c0344004b01870012c1b14004b0bff0012c0cdc004b0b7b0012c172c004b0c190012c1e44004b03230012c1c54004b01e305c54005600460015824280056000a00158009800560662001582a4800560006001585c480056150600158293800560a5600158297800560a660015829b800560f0e0015830180056133e00158192800560ad60015800d8005611da00158003800560002001582a280056189600158199800560b7a00158197800560642001586268005605b20015818c800560a720015829a800560a6200158296800560a52001581698005608820015823f800561052001582c8800560082001580168005611e60015818f80056065a001585ba80056066a0015821080056002a0025830d800960dfe002580b68009602fa002580c38009608fa002584888009604e60025859080cda0047001b0011c000c004703190011c1104004700010011c15140047047f0011c0014004700130011c0cbc0047059b0011c133400470a830011c001c00470c4b0011c0b64004706030011c14e4004705350011c14c40047052d0011c14a4004702e70011c2f74004709390011c11b4004707150011c113c004709590011c3014004709c90011c24740047047b0011c1644105d001b80018006e0c06001b80028006e0026001b85418006e0a4e001b82958006e0a5e001b84cf8006e0a66001b829b8006e0f0e001b82a98006e12f6001b80008006e0a8a001b81978006e099a001b82428006e0662001b82a48006e000e001b86258006e0666001b816c8006e1712001b818c8006e0a72001b829a8006e0a62001b82968006e0a52001b82248006e088e001b82208006e08fe001b82258006e17ae001b82dd8006e138e001b84fb8006e123a001b86438006e065a001b81768006e064a001b85ba8006e04fa001b84d78006e0ad6001b819a8006e0c72001b82108006e04be001b800a8006e08f6001b837f8006e09e6001b83498006e0652001b823e8006e05ee001b800d8008e05ce002385ee8008e127a002385c58008e051a002382e58008e066e0023834b8008e0e32002382c18008e039604fc800dc108400370001000dc16f400370003000dc151400370c4d000dc0c5c00370603000dc14e400370535000dc186c003707f9000dc05f4003702e1000dc25b40037090f000dc0c440037043b000dc0c140037068702a640056000a0015830180056000600158541800560a4e00158295800560a5e001584bd8005617120015819280056135e00158003800560002001582a280056189600158199800560b7a001586268005605b20015849c80056064600158305800560ff2001580338249a002700070009c0004002700030009c151400270013000ac005400370501000dc188418490015800980056000600158000800560a8a0015849d80056000e0015816c80056063200158301800560a720015829a800560a6200158296800560a52001582208005608fe001583808005600360015823e80056035e0015837c80056002a002380288008e18a6002380208008e0982002384118008e03660654800dc0b6400370701000dc004c00370003000dc000400370545000dc24ec00370007000dc12dc00370023000dc18840037001b0012c0d34004b003b01bc4008e0002002380018008e0a8a002380038008e189a002386258008e05b20023818c8008e062e002383018008e0a720023829a8008e0a62002382968008e0a52002382618008e002a002380288008e18a60023802a8008e00820023853c8008e069e002381a88008e067e002381a48008e190e002384118008e0a4e002385ee8008e083a002382d18008e01ba002381a08008e123a0023859a8008e0a56002380398008e05da002386118008e14ea002382978008e0c36002382998008e030e00238491814da00370003000dc12dc003702d9000dc1c0400370001000dc151400370007000dc313400370c4b000dc0c6400370603000dc14e400370535000dc14c40037052d000dc11fc00370b75000dc188400370021000dc1d04003704df000dc006c0047003b0011c00b4004701b50011c2cec004701df0011c29e40047033f0011c0d24004703530011c1364004706530011c1074004700830011c0b34004700c30011c033c0ed900218000800860006002182a280086099a0021825b800860632002182408008616f6002185908008604f60021815b80086048a00218330800860c560021828880086093600218376819f200370001000dc000c00370545000dc001c00370c4d000dc312c0037047f000dc300400370b89000dc0c6400370317000dc130c003702d3000dc1d04003704df000dc00ec0037002d000dc30440037033d000dc0d3c00370351000dc0cfc00370349000dc0d4c00370341000dc24d400370a75000dc1074003705a3000dc037400370073000dc030c0037016d000dc061c1415) (ReplayFast.packedGroup 3 0x1b819a8006e0842001b800d8008e066e002382b78008e1326002380c38008e031a002380c78008e0186002384b18008e004600258194800960f0a0025825b800960ae20025841b80096129e00258229823ea0047043f0011c000c004703170011c112c0047096d0011c230400470b2304934006e05b2001b80098006e000a001b80038006e0002001b80018006e0a8a001b800a8006e190e001b80208006e065a001b801a8006e063e001b85ba8006e0632001b82208006e08fe001b81978006e0b36001b86258006e04f6001b83b78006e18ce001b8010811f2002b001b000ac0014002b0013000ac2a0c002b0527000ac14ac002b052f000ac14cc002b0537000ac1e1c002b0603000ac000c002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1380038004e189a001386258004e000a0013816c8004e1712001383018004e090a001380098005615060015819880056066600158293800560a92001582de800560a5600158297800560a66001584cf8005611da0015829b800560f0e001582a980056002a001b86438006e0082001b80168006e006a001b84798006e065a001b818f8006e16ea) (ReplayFast.packedGroup 0 0x4e0002001380018004e0a8a))))
def a20 : List (Nat × Nat) := [(9,0x72024c0e0021), (16,0x1fe0fc07c03c41c80e10680324158093)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f818b800be090a002f825b800be0df2002f81ae800be14de002f81b2800be01b2002f8293800be0a92002f8295800be0a5e002f8299800be0a6e002f83c3800be0aee002f8371800be126e002f80eb8265a005700010015c000c005705450015c06d4005703190015c130c005704490015c111c005704410015c11fc005704a90015c076c00570b9d0015c0ce4005706f904104009e000e002780008009e0006002782a28009e0036002786438009e00820027800a8009e036a002780098009e05b20027818c8009e08820027823f8009e05ce002780458009e18860027826c8009e0e8a002785c882e720037001f000dc005400370013000dc0c2400370007000dc0b6400370603000dc14e400370535000dc14c400370449000dc111c00370027000dc00a40037001b0015c022c005700810015c24cc005704d90015c1574005707010015c12a4005705270548400a6000e0029816c800a6000200298001800a60a8a00298301800a60a720029829a800a60a6200298176800a6005a0029848e800a614e200298658800a606da00298293800a616f6002980538157a004f00030013c2e24004f01470013c050c004f014505af4007e002a001f80098007e0612001f80008007e0006001f82a28007e000e001f86258007e05b2001f82de8007e09da001f83898007e0c42001f85ba8007e06fa001f801a8271200370015000dc004c00370001000dc000c00370545000dc001c00370c4d000dc312c003702d9000dc2e240037001b000fc3144003f03ad000fc177c003f038b000fc1364003f05fb000fc1e1c003f0537000fc2344003f0761000fc14cc003f052f000fc14ac003f0527000fc2ba4003f0a5b000fc030c003f0521000fc0344003f0157000fc268c003f0d03000fc30a4003f0a03000fc10e40bc1001b800a8006e0026001b80038006e05b2001b80008006e0036001f816b8007e0082001f801d8007e006a001f80118007e003e002784f28009e0696002785988009e0e020027826c8009e07320027820e821da003f0007000fc006c003f0035000fc0b5c003f0015000fc004c003f02d9000fc000c003f0b89000fc1124003f0447000fc0094003f02f1000fc12dc003f06f9000fc2bbc003f0d05000fc1404003f035d000fc12a4003f0b61000fc1364003f0153000fc30a4003f0a25000fc007c1a050025800980096002a002580038009600760025801a8009600460025818480096000200258001800960a8a002586268009605b20025818c800960c060025829c800960a6a00258298800960a5a002582208009608fe0025823e800960e620025853c800960672002581a4800960e02002583d98156a004700030011c2e24004703190011c180c004704410011c11fc0047099b0011c26940047052f0011c14ac004705270011c29bc00470a790011c1be400470731023e4006e002a001b80098006e0002001b80018006e0a8a001b85c48006e0036002384d28008e02020023807d8008e0c42002381b98008e096e0374800dc005400370013000dc000400370003000dc151400370007000dc3134003702d9000dc2e2400370603000dc14e400370535000dc14c40037052d000dc14a4003704c3000dc1214003702d3000dc006c00470b7b0011c2cd4004706110011c0db40047037b0011c1cf40047036f0011c29c4004705210011c1524004705270011c14ac0047052f0011c14cc0047097b0011c14dc004709a30011c1e1c00470a090011c25fc00470a870011c055c004707010011c030c0047041f040f4006e002a001b80098006e000e001b80008006e0006001b82a28006e0e82001b83108006e1846001b80128006e0bf6001b83a48006e0046001a8012c0054004b00130012c001c004b02d90012c0004004b00030012c1514004b04830012c11fc004b04810012c1d74004b07870012c155c004b05370012c314c004b05330012c1364004b052f0012c21dc004b052b05744008e000e002380008008e0006002382a28008e0ece002381f08008e0316002386298008e146604d8800dc005400370013000dc000400370003000dc151400370007000dc3134003702d9000dc2e2400370603000dc121400370549000dc006c004701870011c062c004700c30011c261c004706af0011c2ba4004701310011c14ac0047078502974006e002a001b80098006e0002001b80018006e0a8a001b80038006e189a001b816c8006e062e001b835c8006e0d6e001b83ee8006e02ba001b800d8008e00de002383ba8008e0996002382168008e124e0023820a81fda00370015000dc004c00370001000dc000c00370545000dc001c00370c4d000dc0b6400370603000dc14e400370535000dc14c400370179000dc10dc00370927000dc1fdc003704cb000dc157c15d10015800980056061200158000800560006001582a280056000e0015862580056000a0015816c80056171200158301800560a720015829a800560a6200158296800560a52001582428005615060015819880056066600158293800560a92001582de800560a5600158297800560a66001584cf8005611da001584cd800560a6e001583c3800560aee0015800a8006e190e001b84148006e064a001b84988006e123a001b84bf8006e05da001b80c58006e02a6001b86188006e066e001b84d88248a002b0485000ac0014002b0331000ac1524002b0013000ac000c002b0603000ac2a0c002b0527000ac14ac002b052f000ac267c002b0b89000ac14cc002b0537000ac1e1c002b0577000ac266c002b0007000ac0004002b0545000ac312c002b0333000ac16f4002b0309000ac3134002b02d9000ac0c64002b0539000ac14d4002b0531000ac14b4002b0529000ac1104002b047f000ac271c002b0041000ac00b4002b0035000ac0cb4002b031f000ac2dd4002b0335000ac1084002b0877000ac1364002b046d000ac1ccc002b04bd000ac0c9c002b047d000ac0bd4002b05db000ac1bfc002b0845000ac249c002b0943000ac05b40af1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xab1000ac14bc002b052b000ac2ba4002b0527000ac0004002b04ef000ac1514002b0c4b000ac13ac002b0961000ac16f4002b098d000ac1e1c002b05fb000ac3134002b0317000ac1124002b0447000ac0104002b003b000ac00b4002b0035000ac24a4002b095f000ac29bc002b04a9000ac1c04002b0b75000ac1364002b0757000ac28b4002b0615000ac0fe4002b00c3000ac10fc002b00cf000ac05f4002b0a01000ac0f2c002b077104614004e0002001380018004e0a8a001380038004e18960013816c8004e1712001382418004e08fe001382408004e0eba001382428004e00260015800a8006e0036001f86438007e05ae001f80208007e0076001f80168007e006a001f80118007e0056001f826c8007e003e002584f2800960e8a002582ab8009607c2002581f1800960e02002583b0800960a92002581cc800960aee0025820e821da003f02d9000fc0054003f001b000fc001c003f0001000fc000c003f0545000fc321c003f0041000fc00ec003f0035000fc00ac003f04d9000fc009c003f0013000fc008c003f002d000fc06d4003f001f0012c0c24004b0c4d0012c312c004b0b890012c0c64004b03170012c1104004b047f0012c09b4004b002f0012c11f4004b00250018c1cc4006301430018c0ce4006303510018c32fc006307010018c2dd40063033f0018c0d4c0063041d0018c04fc006307ff03db400be09b2002f8000800be0006002f82a2800be036a002f85c4800be0632) (ReplayFast.packedGroup 0 0xac0b64002b0005000ac000c002b0013000ac173c002b0007000ac180c002b))))
def a21 : List (Nat × Nat) := [(9,0x390126021), (10,0x24c04201f), (20,0x57024c07e021)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f80658007e189e001f84598007e125e001f85988257a001b00010006c000c001b05b30006c180c001b0ab10006c14bc001b07510006c02b4001b0b890006c2634001b07870006c200c001b052b0006c149c001b0a5b0006c1484001b001b0006c268c001b02fd0006c1214001b0aeb0006c1524001b0a9d0006c004c001b00050006c2a0c001b05e50006c03f4001b000d000fc30340d4d001b80018006e09d6001b82778006e0632001b818b8006e1762001b806d80f2a002700030009c13ac002704ef0009c0c64002703170009c035c002700dd01e54001e0c06000780018001e1562000782978001e0ea2000784c68001e0f0e000784018001e0a56000782938001e14b6000780008001e0b66000782778001e0a8a000786258001e09d6000784b08001e0b7a000786268001e000a000785c48001e0892000782238001e15d2000782688001e0192000780948001e000e001384948004e0c420013839d8004e151a001386828004e0026001b82548006e0b2a001b800a8006e169e001b84798006e16f6001b847381d4a002b0187000ac032c002b0003000ac2e24002b02fd000ac2634002b0787000ac1214002b0aeb000ac1524002b0a9d000ac200c002b0603000ac2ac4002b052f000ac14ac002b0527000ac296c002b0521000ac0004002b05b3000ac13bc002b0545000ac312c002b04eb000ac2584002b05bd000ac121c002b0005000ac1204002b044d000ac1124002b0847000ac1d4c002b0b7b000ac118c002b0561000ac300c002b07b5000ac2564189d001380018004e09d6001383018004e1562001382978004e0ea2001386828004e0002001382d98004e151a0013839d8004e000a001382778004e0a8a001386258004e12c2001382de8004e189a001382688004e030e001380688004e019a001385c48004e05fa001384c68004e0f0e001382428004e15d6001382a48004e153a001382fd8004e08fe001386008004e09b2001385078004e1856001383fc8004e1852001385bd8004e1752001386088004e0e920013821d83152000f00030003c2634000f00010003c16cc000f05450003c2e24000f04490003c112c000f00070009c0be4002709a70009c249400270b730009c2aa40955000780008001e0006000782d98001e09de000782a28001e1896000782758001e12c2000782de8001e131a000780028001e1712000786308001e01fe0b708002c0004000b00030002c1514000b0b890002c180c000b04850002c1204000b047f0002c0b64000b00050003c001c00270c4b0009c313400270013000ac0bf4002b098d000ac13bc002b0ab1000ac173c002b04eb000ac1e1c002b0aeb000ac14bc002b0961000ac17ec002b0549000ac14ac002b05bd000ac149c002b0ae9000ac005400370c87000dc29c400370029000dc1d4400370621000dc2cd400370a9d000dc24a400370c23000dc19d400370749000dc014400370c53000dc257c00370a0f000dc144c003707fb000dc057c0ea5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f800d8007e1346001f817e8007e090a001f85758007e0a92001f854e8007e09de001f82a28007e1896001f82758007e12c2001f82de8007e000a001f826a8007e0fea) (ReplayFast.packedGroup 0 0x1f82958007e0a4e001f852d8007e0a42))))
def a22 : List (Nat × Nat) := [(2,0x126021), (3,0xe50570280126091), (6,0x39415c093048013403e00b), (9,0x394126055), (10,0x2820e5054824c0bc03e017807c03200e), (13,0x394126005), (15,0x3819abcc681c5072830016c0ae04f024c12205e02a013c08203e01800bc04401f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1706 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1706 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1706 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1706 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1706 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1706 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1706 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1706 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1706 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1706 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1706 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1706 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1706 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1706 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1706 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1706 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1706 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1706 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1706 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1706 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1706 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1706 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1706 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1706 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1706 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1706 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1706 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1706 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1706 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1706 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1706 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1706 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1706 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1706 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1706 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1706 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1706 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1706 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1706 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1706 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1706 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1706 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1706 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1706 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1706 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1706 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1706 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1706 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1706 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1706 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1706 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1706 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1706 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1706 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1706 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1706 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1706 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1706 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1706 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1706 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1706 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1706 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1706 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1706 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1706 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1706 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1706 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1706 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1706 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1706 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1706 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1706 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1706 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1706 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1706 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1706 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1706 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1706 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1706 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1706 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1706 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1706 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1706 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1706 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1706 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1706 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1706 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1706 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1706 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1706 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1706 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1706 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1706 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1706 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1706 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1706 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1706 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1706 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1706 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1706 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1706 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1706 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1706 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1706 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1706 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1706 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1706 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1706 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1706 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1706 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1706 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1706 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1706 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1706 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1706 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1706 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1706 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1706 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1706 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1706 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1706 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1706 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1706 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1706 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1706 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1706 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1706 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1706 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1706 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1706 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1706 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1706 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1706 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1706 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1706 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1706 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1706 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1706 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1706 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1706 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1706 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1706 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 32, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1706 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9120) : outRef i%2≠0 → outRef i/2<1706 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9120 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9120 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9120 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9120 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9120 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9120 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9120 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9120 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9120 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9120 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9120 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9120 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9120 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9120 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9120 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9120 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9120 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9120 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9120 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9120 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9120 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9120 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9120 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9120 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9120 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9120 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 42, newAt (1664+i.val)<9120 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1706) : newAt i<9120 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_20 : i<1280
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
