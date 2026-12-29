import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x949453513c2505121447062d482061d47951e010887de1ef86c218e30890c83130c243298ca7442cbdf4240bd04788bd54208bd9421d1c83c3c9b286b911d189cee13f44ec141d4fb641d0f2f3c9c2bd84fcdf6178c9561640ad72f14ab1862214e27489581fa01751f601720a4c287 else 0x887220587ee1e9877e1cf85e11378710fe63fc95353fc553454cd6fb866e184855cef63bd4eff5350efc53494d15b8a22d88a621b88121fa87a21b486461773348af22bf952b549d650549897d25f14ca58a54c7190158c52f951e86cc4135698362517945b0d7d459515c2cc5374253) else (if page < 3 then 0x6845a0c65f997c65ed97965e197764ad93d64b589362498906239407502140f5025410504d4118952253894624788221b8894a250891a23088b221e881e1fd87d61eb87861b7598614c4b556555c0224f891622f887620687f21e086da1a8892a15a58c11ef47dd62f5ba224488ba22a else (if page < 4 then 0x7c511a74685c1a6c95b367805b1e6d01b2079a1b3277e5dc77725e4a7675a206891e4366b19ab79359a97921e45669de1a7709d9663218c777318c577018c36b51afa6b61ca972a1be57299a17666d999729599771a5c6764f1c0d6f7dc1562c98b070398ae702d92e6835a0f6825a1c else 0x8111c9082f20436d6203c6d6e06669ad56755a15c257055be56fd5c757015c8572da2b68aa00e68a600c802da28802a00966d19b3815e05366c2052814594c652e006652a004800d9497ff5ffc63398cd80918ca806e01a50b143450d943850e5d1f7495ea774a1eaa7c45f694a51cb2))) else (if page < 7 then (if page < 6 then 0x83ea12e84edfc47f15fc684ea0e3839e13c7df1f888371f8a837a1227d4a0d08339f51833e1397c6e0c37c69f2683161137bc1ef2845a1247a19e85820207f7a3a07e847611878b9e2d78d604e78b1e348135e33813210d75d9d7875d1cf273c607473c2072835e0717225c888119c91 else 0x123448c122c48811d847511d047311c046e7fe54465dfd77c5ddd76a5d9d7545d3d7395c7170c5c056f55ba56b0599d659592153753c14d6522d3814cc12484508ff43cf8f00383ccda3000aff278c98c1fec4550d982cd096418c7fa5fea83d5feb7fbe0f683e212c7fb20f783e612d) else (if page < 8 then 0x53b165458ad3232ba8fda4ab923b25d4ee6471478636fd32e36e92451e00db9455515136bc2c40ad02940a402830540f443904e122cf4b2c2c5ca4b28e8a1d2870a0d2830a0b27ac9ea279c9e6218c861213884d20a8829209c80a20084e813704db13344cc13284a712944a2128048f else (if page < 9 then 0x843dcbd72ea05b72ee0d88165c257086028708e0bd8099bb182f9ceb79edcdf7391e767201e2271c5f0d71e1e1b6fc9da76fa1fa7768df546fadda27d35efc7685ef57665be166b599f6671989661997f65f597a65d58c962cd8a36279896625189162318975d316fc52296e65b8c9e2 else 0x7861bf32ee9cc865c19640044faf2a796c4583045719e96f901497627f215785ded7748a1e2858a0227e89ee27a75618866779bb76ed83c56ec1e616974c371e50c5376b603b63890f43239b8343e10e784dde54796205e795e05d8481e56817211e8471dd3775a02b7755dd480a610e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x67b5d875e797a65e75e65798196a67c20df5de81f847d920a627dbc76ef84f83f753356469be94bd12317d599e55e0dd597a29e2f26a628b7c39f58602c8e8208593170ad8766979a64696dae300c979084d0c4b66e99e831c50c3770d0ea4c355ab5bac08056b1d844274c9a7b7d8a2 else 0x63fddba65c99e978f9dd86a89a018321f4c7d15f417d0d65a7279fb27e69f9f7e7126e70ca02f70c58e858ddcc2730e0617311a456349a5a826dedb646d8ea63a58f363718d1756dd5f7b81f4263b5a976a79fb37ed5a49690da515e6188863f9d7b80c9de877b1de6779e063797d9f1) else (if page < 13 then 0x702187730c51043ba4c6561d0710425c7f62f91e3b81a98893e10e8c087522b4c6130f00080440114c8c574831f0c9d22748c033d4d4c3b20f195d443e90fb0fec1bb7b582d74481af67e198eb7a018ef63c19cf6739cfe7019d618269a9a7f259cd7f35f9b6a6dc266a999016431908 else (if page < 14 then 0x52d9585546d64e57d482038a1c377395b094c45f790bf49b481a19d03c458b450f12de4304def1f407cf0510f2027147d11f3813b78a5ca07d6de88758115363099da69858dd755c2600984130462d18204adf247d4dcb67dddcde61d587f76f18816599e41620df06657dca17d71879 else 0x30e49486764c19565d7336b24b0236310ef0fdd5313615dbd2fdcaad8a30d721c34c83364d6dd4c49d826ad5ac86eb85525a91d8573b808f187d0e25b0462571a99e654c806301adc486dea2934d01ce017715f157f5c8d7b503d27571a9c75798d357e95992a7cfb03a7d1b941912a5))) else (if page < 18 then (if page < 16 then 0x5af4c4e309d0e40e6c7ad3784eea0705abb6e1da500be90d017a47aa37c59dc1efd21c47ad2d347b43c063d521b54b59096695404824190279dd8b612704b42c9ddfb01b80656d90c150fe50c425dd303315d2b44d09e154af560a0f3033531903b0754c50b55b50db6451caf3f10c2f else (if page < 17 then 0x3ad5c2f61889824849fb048954058000cc17628ddb1ead0e91891860842929531f000131e136c80d92fc31d8c3e48a1d8f763995875e990f31286374c09406515986f6d116d5467921670d50b030d09796f15d562fa59e773e4acd086144b6691a6a4d9cc0d4da1d7d435d3fc6e1889c else 0x5ffd3156eac39c485c0677ea57a05cb9baa6e9db9964797cf55897a2556de8d6d1855327edd8c2ed611419498005f84bac7b5db752ead91d61a97ad76e57eb5f717be68c59207a0d7cd61b59b65eeccff3400b052c120947ae57bf5e160fc5d15f46680951f6790ede6d0dce97385c9f)) else (if page < 19 then 0x33199d37b38aee1239a4f7230c3678f122e588d79150bd6de5f997b25e85bff5f4543031257d05cd1edd534d4ce6ea11e6323410e28e5da85e917cc4ca97f226d50eb7e5e0777c8609130a121e6bc552854a53f96f3c081587d78766f5e27430806d11a95f680b8cc371d9cfa5fd9415 else (if page < 20 then 0x54d90fe3bc046b5ff177912dc3b451553324ce93331285d5112a511e531134e434dd501ef911f4d1d3783108c4116f203731850ca4c252104378c5513ddbbd7ed188279017f85714af43bdd951248d0c77a41df8483de3f7ffdba97a25aa9121c5d281cdb2e44a1b926e2112679e5f98 else 0x229850492214d3143b4ff543a50000736d853fa4ce50d85f0112555be007563d10e38accbf)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3105a1b43843675ef451f8af4477823913c8af57c7433cc3e8af44cb43662bd8af62bd7319b6b31bd9a80f4d13b12de2bd37a54735f0181b51a20536b39a618af59996451eff8af58fa668d993824122657514528af62bd50422bd000142e48b14375f06020514cc5c50a04eb5151456 else 0x8af62bd8af5e1b8af62bd30d62bd8af62bd8af62bd8af62bd5e522bd8af62bd8af62bd8af62bd8af4ccc8af62bd8af62bd8af62bd8af5c878af572611bdfcf028d4158af62bd8af62bd8af50e28af62bd8af62bd6f904b88af62bd8af62bd57b91088af479f8af44a543b51218385316) else (if page < 3 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd4398caf8af62bd8af62bd8af62bd8af62bd8af50e38af57d88af62bd8af62bd43922bd8af4cb78af62bd8af62bd5ec22bd8af44fc3c7a2bd8af62bd143e2bd8af4c54 else (if page < 4 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else 0x8af62bd8af62bd8af62bd8af62bd8af62bd55e22bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd6b1a2bd43c22bd8af62bd8af62bd8af62bd8af62bd))) else (if page < 7 then (if page < 6 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd) else (if page < 8 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else (if page < 9 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd) else (if page < 13 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else (if page < 14 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd))) else (if page < 18 then (if page < 16 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else (if page < 17 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd)) else (if page < 19 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else (if page < 20 then 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd else 0x8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd8af62bd)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x164092045004e902c812408b640a2049022c9023811401364092047022d1024811c08b9c09e047003e702b813c08f3c092047003e7027812408f5c09e049023e2812408a005a084ee82137a0847e82119a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020a0030010004101e00e0060020820390188086080f40620218203f01c80c7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80be080fc07601f8203f01d80be080fc0760379d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9b847e040e2041018f102080c4023c4082031014f102080c405b0406202d014f102080c405f0406202f016c101f80c405fac07602f015eb01780b4057780b405600b938427380bc052027c20410108047081040420198202100c80470810404201dc2041010807e0808403e01d8f84663610db603b00f806f08164042019ae03700f805f700f805c00fb807c032017f806402e0079e01f007802e680b401a00b,0xc010bd30ba50b770b490b1b0aed0abf0a910a630a350a0709d809c209ac09960980091c08b8085407f007c2079407660738070a06dc06ae06800652062405f605c80564050004ea04bb048d045f0431040303d503a70379034b031d02f002da02ac027e0250022201f401c601980182016c013e011000e200b50088005c002e0000) else (0x5c4293710a0dc427771097dc425b71094dc4223c40da069018db424ff40da04d016fd03881b405bf40e206d026fd03681ac05bf40da06b026f103681ac09bf40e206d035da42376908bda421be40d2049014f10348124053e40e2069014f903881a4093e40d2067014f9034819c093c40d2067024f903881a40cf610a7d8429b610a4d842836109dd8425f6108fd8423361088e102e8164043f40ba04d00efd030817403bf40c205d026fd02e816c09bf40c205d02de102e816c09be40b204900ce102c8124033e40c2059024f903081640af840b2057024f1028813c023c40c2051027f1028813c093c40a204f026d3c23f4e03701780a004f025011801d9e06f02f813f6813408a00dda05d02681176814409a0459a04b022803768134096045a204d02581175813c09600bb604f026812f4812408a009,0x9bf09a90993097d09670951093b092508f708e108b308850857082907fb07cd079f07890773075d072f070106d306a506770649061b05ed05d705c105ab0595057f05690553053d052704f904cb049d046f0441041303e503b70389035b032d02ff02d102a302750247023101cd019e01700142011400e600b8008a005c002e0000)) else (if page < 3 then (0x33415a091046e6827412208dcd05682341179a09d046822eb413a08d045e6824411a08bad04882341173a091046822e84132091044e482a4132089c904c824411392099044821ea4132089043e4824411208799048822410f020710308106040f2061020c081e40e20418103e81840830207d0388106040fa079020c081fc0e2041bf85f6fe179bf85c6fe161bf8506fe11fbe85e6fa171be8586fa14fbe8536fa149be8506fa13bbe84defa12fbe84b6fa11ffa0750368176f6109fa07b02d80efe81ec0d605bfe07d03d81aef2171bc8586f214fbc8526f2141bc84eef212dbc847ef211dbb85a6ee10dfe077033815fc81dc0ae037f207703380dfc81dc0ce057fe07903b819ee2161b8853ee214d,0x87e084f082007f107c2079307640735070606d706a80679064a061b05ec05bd058e055f0530050104d204a30474045e04480432041c040603f003da03c403ae03980382036c03560340032a031402fe02e802ba02a402760248021a020401ee01d801c201ac01960180016a0154013e012800fa00cc009e00700042002c00160000) else (if page < 4 then (0x3fc1ee0bf05bfb02f81700b7059025806dec0b805b82c814c09601b5f82dc14e097f105882a4123e20b10568247c41620ad054d882b4152091f105882bc123620af0548247c41620af056d882bc15a091b105782b41537e0af055829efc1620af053df82c415e0abed05682ac14b5a0ab0528236c415a0ab046d882bc15a0abeb05d82ac117d60af055822fac1760af055f582b415608beb05d82b4157d60af05682aebc15a0ab045f883a41620a9e905882a414fd20a905382979c16e0a7043f382bc14e087e705b82bc14fce0a9053821f9c15e0a9053d782a414e087a104e8264123c20a104f82468413e099048df828413e09bdd05e8274137ba09d04d82577414209d04dd0827413608ddb04f826c117b609d04d822f6c13e09d04dcf827413608be106c8284133b20b9050826764142099044ec8284132097d904c825c12b7e0b704f825f5c16e097043eb827c12e087d705b826412fae09904b821f5c13e09904bd88284122089b1050824411b620ad04882368413a091046e682b413a08d,0xc0e0bdf0b890b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1f20d906b8327841b20d704cfc83841b20d7e106c835c193a20cf0648247841a20cf064e8833c19a091e1068833c19bdc0de068033c1940c60476f034019e0ca063023809ddc0d0067832818c08e02777833c11e04fdf067823c09f9e0c7047813f3c19608f027e7832c18e04fd1067823c09fa20cf063813f4419e0cb027f6833418a08ddd066831411bda0dd06683174419a0c5046f6834419a0c5dd068833418b9a0cb0628237b419a0cb062ee83341960c5eb067832c117b60cf065822fac1b60cf065f5836c19a0cbcf066832c117d60cf066832f6c19e0cd065f4832418a089d90648314113d20d90648317441920c5044f483441920c5d9068832418b920c70628227a41920c7062ec832418e0c5e7067831c10fae0cf063821f9c1ae0cf063e7832418e087e7067832418fae0cf064831e020c10508106020c10588106020c105c8106020c105e8106020c105f8107fc17e0af04fff82fc16e09fff05f82dc15ffe0bf05d827ffc17e0bb057ff82fc1760b7ff07d82fc177f40bc05d82c815409a01d5f82ec15609b,0xc610c320c030bd40ba50b760b470b180ae90a930a3d09e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028e025e022e01fe01ce019f01700141011200e300b40085002f0000)))) else (if page < 7 then (if page < 6 then (0x2020ff07e8386020ff07e83c6020ff07e83e7fc1f60f705fc041fe0f705fc041fe0fb05fc041fe0fb07bfe83ec1da0dd8083f41f60dd8083fc1fa0fbff07d836c177fe0fb07582effc1f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83ae020f907482e6020f90748367e41ea0e906cfc83dc1d20b9f907b83a41b30107f83e41effe0f706b82dffc1ee0e706bfc83dc1ae0b7ff07c83dc16ffe0f907b835ffc1f20f7073c041e20e9058c041e20ed058c041e20ed074c041fa0f1076fe83b419a0adf1076833415bfa0f10768337f41da0eb066f883b41d60adf107683ac19bfa0f107683ae020f907883a7e41d20c9054f883a41920a9f907883a4153f20f10748327a41ce0c9054fc83a41ce0a9f9074839c193e20e907382a7c41d20e7064fc83c41d20e78083841b20a18083841ba0a1e106e8364143fa0dd0668277841ba0cd04efe83841ba0cddd06d833413bfa0dd06d8337f41c20dd06df083741b60cdf906c8324133c20d90648267e41c20d9064fc83641ae099,0xbd20ba20b720b420b130ae30ab30a830a540a2409f409c5099609670938090908da08aa087a084b081c07ed07bd078e075f0730070106d206a306730643061305e305b405850556052704f804c9049a046a043b040c03dd03ae037f0350032102f202c3029402640234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x57027012002e00e0042b013809001600700215009c04800a00380109e04e024003c01c0085d026012003a00c0042b813009001700600215809804800b0030010a804c02400500180084f026012001e00c00427013009000e0060021c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f08187740bbb605bd902ce681372c09792049c7023df80fef407b72039b1018d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f1e00f8d006c5802e240130e0078083c41c20c18083e41c20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20e18083f41f20f18083fc1c20c18083fc1e20e18083fc1f20e18083fc1f20f1,0x88f084607fd07b4076b072206d90690064705fe05b5059f05890573055e05490534051f050a04f504e004cb04b604a1048c04770462044d04380423040e03f903e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a02550240021001e001b001800150012000f000c00090006000300000)) else (if page < 8 then (0xf605b025fb02f816ed815fe810407b0407a01d8203d016c101e80efc81040730407201982039014c101c80dfa8057a8097a80f7d012f501cf2015e404bd4067c80ced0148096580ac0172c03600bac01e00bd803c017b006802ec00f740ae05600e805c02cba05b02a00740360145702b015002e01600a2e815c09e01d00b803d740ac04f00e805801eae054027805c02800f7002e813806001d0072e816c09c01d00d8039740ac04e00e805801cb6056027006c02c00e5b02a01380360140072b815009c01700a0039580a804e00b005001cb604f027006c01e00e57027813802e00f0072b013c09c01600780395009e04e00a003c01cba056026007402c00c5702b013002e0160062d815009801b00a00315c0a804c00b8050018ae04f026005c01e00c56027813002c00f0062a013c09801400780317409c04c00e80380189e04e026003c01c00c5d02b812003a0170042e815809001d00b00215c0ac04800b8058010ba05402400740280085702a012002e0140042b015009001600a00217409e04800e803c010ae04f024005c01e00856027812002c00f0042a013c09001400780217409c04800e8038010,0xd6c0d4b0d2a0d160cf50cd40cb30c920c710c500c2f0c0e0bfa0be60bd20bbf0bab0b980b850b710b5e0b3e0b1d0afc0adc0abd0a9e0a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 9 then (0x3ac1cff60db04ded832c137f60db065ee836c137f60dd06dee836c197ee0d704beb831c12fee0d7063ec835c12fee0d906bec835c18fe40da06b0350125b60d7fd05e8277f417a0adbd0568276f417609dbd05d82b7e4172099f905c82a6e4152099f905c82dee416e099b905b82a7d412bea0a5a504afa82f6f414bea0b9b904adc8296f4173ea0b3b3052dd82dc1675a0a9052ce826412b960ab045e5826c1175609b045d5823c1173608f045e582341175608d045cd82341171e08d045e3829c10f8e097043d3823c10f2e08f043e3822410f4e089043cb822410f1e089043c5821fe81e40ebec0da06bee067023f7037819fb81a40cfec0b601b,0x7de07c907a7078507630741071f06fd06db06b9069706750653063105f505e005be059c057a05580536051404f204d004ae048c046a04550440042b0416040103ec03d703c203ad039803830361033f031d02fb02d902b7029502730251022f020d01eb01c901a7018501630141011f00fd00db00c600a500840063004200210000) else (0x3c41d80e7068033c1600a9d805c027c13a09904b50018008002080f006e02000ffe03801ba0da06a0273a81b40cc065822b6817409e04d822a12022009002800c004bf45d105600b2d415fc13801ce5870307201936d1ac41a8054b005550490240024010afc555049004bab1cb41d406aaa808a0420028009dac1f0078e28338181c5060013bb583f80fddac1f807cd60689d1065fc6c5fbbf45d3b50581b4c57f8003fc1c20dc0678334141cc0d6064031c10db80b904e8268119f20f207083681b2092fd07903841ba0d60494001840bc05802800f804001f00d003bfc1e40df06a033c125f80ed0738330159dc0be05802bc14c08ea0030010004101f00c00411e02780f804001f00d005a800bf05882000820380107a83a01600a905371419a0c9e106682c013a0910445c00f207103701a00c205001858010006102f01700a0020f206f835019e09f0495c010007103601a00a0030b802000e206e036013c09a030fd07c83d7ac1960abfb07582afec1d60cbef07582afbc1d60cbfb07783afb41d60abed075832fec1da0ebef07683af9c18e0a7f7073829fdc1ce0c7ef073829fa41ce0a7e9073831fdc1d20e7,0xd860d300ce70c830c3a0bfe0bc20b780b460b140ae20ab00a640a320a0009c1099c097909560931090c08f408dc08c408ac0894087c082507e907ad0764071b069e0655061905d00579052204cb048f046c042303bf0368031f02c802640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xec05e02c015a0a40467602f01600ad05502933015809c0468228109980ac04e024011a084cc056024011a08a0427e03c01da0ea07202b3f01e00ed0720330159d40ba05602ac115d80c105682a41190007e83e81d80dced610007d03d81dc0de03f4600ea05801000640117804001e40e807103380df8a0b701bdc028013a099047821f5c18e0b80500264129b00b8050026412c094b604800d8021d58e0617007202000e206e028012408202d8003f81f40dc06c02f016c09a03ef9074038419e0c906302238a0fa05f02ec154095e282ec0777804001f40f207603400e3fc1dc0e706f035c17c0baf506e028013a08cc805402601120860427f83c41c20de06e03341410007e83d01e20dc056c001e20ee07603401533a05d00f8076039015006b811ac7fc1dc0e706f036817c0ba05bff83d81dc0e706f036817c0baf107203501a20cf0628212d302600316a013809800e0063901a80cc06282a41220898003e01c20dc06a03401900a004c6b02781300970437683ac1600af053023bb817c0b005782a811ddc0be05782a814c08e8003841bc0c904c8246aa002800c004d006602801380910470228110084d620f3a003000e204101f00f0070020c9058028012208e0465e02c015a0aa0520232c008003081780b80490228082800c0040010407c03b01c00c3c81d40e405b82a414f7004001c40dc06802680c2f808003e81d00d805c01e75638181c40de064027f5638183900f207103501a6aa021009e02f0078013ab1c0c1c807f037819009fce0c705c02c01520a4eac70307201bc0c804f017f003401800b004f027012208e0460083e41e20ee0760340161700b0054829011e087,0x133812ef12a6125d121411cb1182113910fd10c11084102b0fe10f8a0f670f1e0ed50e8c0e5d0dd00d600d0a0cc00c9d0c460bf00bb40b6b0b150acb0a810a2a0a1209af094c08f608d10892083c07cb078f074606fd06b4066a063805c805b0054c050304ba045603f203a9035202fb02af0256020a01b10168010f009200490000) else (0x7402c01520a60520223d81dc0e8073831814d940aa04d023811808bec05802b41540a40467d03b81d80eb06502abc01800b105702b0151800b105702b0150090ec06e034019a0ca0464001f20f607a03a01b10007c83d81e80e805c4001f20f607a0360171f20f607a03a01b00b88003e41ec0e806c02e2f808003e81e80d805cfa06f03701b60ca04d7f83e81ec0ee06f02fbf41f40f407603701790007e83e81e80ec05e4001fa0fa07a03701797a03f01ec0d405a01d7c03641ac0d40640263e01c00d906b0350191c00d906b0350190098b8050026412c0940445e010007903b01a00b1c00dd06d035019809cfc06e83681a80cc04e7e03801ba0da06a0333f01c00dd06a0330139bc0be04f826812c08ed0058024411c08c0447702c015e0aa053023a000f107703b01d00d0f107703b01d00d00587403601a00c906302236017009904b0250111b00a004c8258128088d805c02801320960446802c01400910470223401400910470230111c20de06e03601a00a08003841bc0d80680282000f107703b01a00b08003e41e80e806c02e3601700a004c8250111800a104f0270130090e0060028413c09c0484001fe0f6077037817d0007f83e81dc0de05f6f02f814009f04b023b7814009f04d025811dbc0be050027c13408ec8054026012008904263029812c08e044021ee01600a90530290111d00b805802a414c0a4f807803a41cc0e40647c03c01d20e406402a3e01e00e90730390151e00e907303901900a8f807483981c80c80547e03c01da0ea0720333f01da0ea0720330159d80bc05802b415408c,0x124f120611bd1174112b10e21099105010070fbd0f730f290ee00e960e4c0e030dba0d710d270cdd0c930c4a0c010bb80b6f0b250adc0a930a4a0a0109b8096f092608dc0893084a080107b8076f072606dd0694064a060005b6056d052404db0491044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 13 then (0x6b02d813c09804beb02d81300970436002000c205e02e014008203e0180082000f107703a01a00c005702a0120030c004001c40dc050024810407c03c014fd03d01c40c205e02680f0041c5079039819a0af055824810d1802480e004001900b0052e0071034018409e041017de010007903a015c070017b001f40c204f026810403ffe0ec075833c1940bb0554001fa0f107703a019e0cdcf064829812c08e044021ed807c03681a80c804c0165a00f007003481980c8028a401a00b005002481180117804001e40ec07402c00e2f808003e81e80e806c01e5f010007d03d01d00b803c8400a003001000480180090c016007002000d00500121804c00e004001a00a00258010006102f01600a0020b002000c205e02e01600a12c01e00c005a02a01200325806c01e00c005a0240065e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d0250032fc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c0340142e008003881b80d00500185c010007103701b00a00309701b807c03001780a801d1002800c00400110070022000fd07883b819e0cd0584400a0030010004401c00cae05402400e2041018c001c20de06682741230007e83d01e20eb05df082e013209604a0222000fd07a037019a0adb705002741320960445c028013a09904b02237017809d04d0250119b80a004e826812808cc005f82e816c0ae04f7b03781b00d7063025a000e106f03701a00a08003841bc0dc06c0343801800a104e02601210107e03e01e00e00605e028013a09a04a0232020fe07e03e01e00c08003f41e80ec06e02f3801800a104f0260121c00c00508278138098f006002c415c0a80487402e01520a60520223a01700b00548298111d00b805802a4148088,0x14cb148f145313d6135812db1279121511be1167111010b91063100c0fb60f5f0f080eb10e5a0e030dac0d550cfe0ca70c500bf90ba20b4b0af40a9d0a4609ef0998094108ea0893083c07e5078e073706e00697064d060305ba0570052704de0495044c040303ba0370032602dd0293024a020001b6016d012400db009200490000) else (if page < 14 then (0xcbe0c8024689067013b448330099b6c1b405ad620d606a01580a95fc13809800e0062fd02b015002c0147c03801b60d904c4001fa0f406d82ec13bfa0f107083781b80a0048df010007d03d01e40b803c8003f41e80e106d82ee3803c010007403401900671427407a01f00f007603700d4001fa0e106f036019e0cde105e027413409404658417408003e81e80b803e01d80abb81bc0d0067832812e087e203040837c04001f40f206c03580ee800c004001040760370185e40ec06e034019c08c026bc81d80bc05802b811802d7103b01780b0057023005afe046013005801c008003df40f406e03601ac09402abe81e80bc05c02d81280357d03b01780b0057023005ac207602f01600ae04600b47c08c02600b00380100078003e41e80d806482a7e81c20db0678334135f60ea070837419a0ba8003c41dc0e806802b7e41c20de06e03401417c04001f40f405c019f402e01600a9052021f8419a0bc04e8264119dc0be05782a815208ef106682b412208e0444001c20db06783341411a01d007803801b0054680b401e00e006c0152601b00b80500270035d80fc07803b819806d7603f01dc0cc05601b45806c01e00c005c00dfe0fd07c83a016f0007e83e81d80b9fc07d83a817409bff07e83e419a0bbf106682b415209db604f026012e086b605702a014e086e605b02b81500a7e605b02a014e086ba05702b015608aea05d02b81580abe605b02b814e086f807b83981ac0b6ba04f027013608ada05d027813809bfc07d83a81b40bad605b027812e086,0x11b0118b11661141111c10dd109e105f10230fd90f830f2c0ee20e8b0e270dd00d870d160cc00c9d0c460bef0b980b410aea0a930a3c09e5098e093708e00896084d080407ba0771072706de0695064c060305b9056f052504db0491044703fd03c103840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x7e033c18008003e81c40c204f0268104060020c004001840bc04f024810407c03c0100067701780a004e82641198008003881a009e04902080f806002f0106b1030817c0a804fd620f00386e02f013a09a04a02478015809e04c010405802100f4a00e206702080dc052024b802000e2068033818409e0309701c40dc03e01b80bc05200ed6207d036819809b0007103701b00d003701780a40498e0ae054029f5881fc0be05400fc7c10007d036017007602000f8077ab9ac758808f58804ec008003881840b805b02780825807d03880ec05e02d01275638181f40e206d0335f00fa07a03a01b00c203cf907382dc1600a90524001f20f207083341700990490247f01c00da06a02f014009d04d0250123e40e106e835819a092afc0900086b10700183341780b005682a81490007e03841bc0d806a034019809daa814e08802100dc05e027813408a0300100044009d58e0617004001f40e206e0320124060011eac7030b801fc0fa0710320140092030eac70303f81c40de064b802000fa0710370134060011f906482c01520a404cf6038419e0cd0650274119d58e0607d036819809b55029c06e02f015c0a004f024807c0360170070013ab1c0caa812e037019007c03001780b401c004db06682ec14009d04cfc83c81b40d904c824bb51c0f8185f81fc0e404001fc0fa066032017809e03eec070834019a0ca0568276c008003081780ae04901000475881680ac054d6207f030817c0a90007c83841bc0dc0680267fc1f20f107703401920b08f016c09e03e01d808003e00eff07083701b00d00504001c20de06c034018009e04c0243f41c20de06c0340141c20b00488238118088d620d702d01535883500fe05f02a013ec0827003974c15802cba60a80145fb05b00dafd82b805d8dc17403a,0x149313fc13721329129f1260123b11f2118f113810d4107010310fc10f920f530ee20eca0eb20e9a0e360ddf0d930d3c0cf30c820c050bbc0b970b720b290ab80a110984090408b80854080b07b5076906c2062805df0596057e04e4048e042a03f803b90362030c02a8025f01ee01a5015c012a00de00b90094006f004a00250000)))) else (if page < 18 then (if page < 16 then (0x3ab1c0c1cc0e40330193000fa06102f014009a04101f00e00418007d03081780a004d02080e0060020eac7030b802000fa0710370140092030a082000e206e0248114060020008803bb01b80d006702f01600ae046013005a000f207603701a00ce058023009b000f2071037014008203e01e00a6f016007c02000f806402c00e0044001f20f2070833413e092048fc83c41c20d40678324140092f206a033c17c0a004f826811df40c205e028010403a0140067d03a01c40dc06102680f006128038812407002901200466c0b602080ec06e02600b5c40ec071033813c092026ec05682a814009d04d02338a13603b010407603700b5e00f20740388184092038bc02000fa07902c015c06f7c04001f40e806102d80eef00f803e81e40c205701bc780bc04101b807c03200ee806c02a414c09904b0222f007d03c81c40b004901c5f00fa07a038818409bf20f105802a4148088eb06682c015a0a4045de00fa07903b0160083fe0f107603a01c20cff906482a414c0a40447f83ac19e0cd05d82b6dc1520a004e826410f74813809000e0042e9027812001e0085a7054027805001ecd05d82bc15a0a9eac7032aa04b80e206e03200f80760300178038009ac4aa811e06a01780a803e010007c03a00e0027903901ac0d406403141780a004f8274128092d620e006a01f40f206102a013c09a03c01680830010006e02080f807803801800bc05400ec004001c40dc06c028010407c03c01c00c30010006102f01700a004101f00f00330007d03d01d00e206e03601a00a003c8003c81d00d006102f01600a00380104001fc0fa076036017009e03e01ddf810007f03e81ac0bc04f01f7141fe0e807382f816e0b0054df810007f03e81d80dc03e01deb106a01fc0f607903b81900a91e02f00f807602000f807401d4103e818409a04101800b4019f40e8071030817809a03c0104780bc03b010007c02c00e8003841bc0d80668314141fc0ae04f024008203f0087383781a00cf065023809d7004001c40dc06c02481140610007c83d81d00b805802a4111740ae05602ac137e00c004001c40dc050026810407c03801800b70010007103701b009e04d02080f8060020,0x18fa18ae183117b4173416b6163a15ca155a14eb1487142413c1135f12fd12a6124f11f811a2114b10f4109d10460fef0f980f420eeb0ea10e580e0f0dc50d7c0d330cea0ca10c620c230be40ba80b010a6709d0093608ac082207a5072806ab063b05d70573050f04a9044503e1037f032802d1027b022501c1015d0121008a0000) else (if page < 17 then (0x9601f40d602f01680a7e01c20de06d83501a00cd06403041310007f83e41d00d805c02d813c099044021ac008003081780b805000cc001f40f407903b01b00d003c01c7f83e41e20ee06f035c17d7804001f40f206802b80e2f808003e81e40d805b020c001f20f607a03a01c00d60640316e902601200610208087f41d60bc05802bc15a0a49b02d80ec03e01d80e006e0269b02d80ec03e01b809802dd58e0617007202000f2071037013c09a030eac7030b8039010007903881b809a030008e5f0e282172f87141cbf40be05d82a813403ad6216004001e40e206102f01500a004d01065f0e2835758858010007d03081780a80500248082e816c0ae02080fe000ff07e03ec1c20de06c035019e0cc064df010007d03d01e409a04501e6b10b002000f206102a013c092020d6208003c81c40c806102a013c0920300105e010007d03c81a00b0038d106683141780b00568293341960c505e02c015a0a4ee074839c1600af0560238115920c505c02c01520a60527402e01600ad05482230010007f03b01b80bc04101f00f0070020b002000f206102f0124082011eac7030be039010007f03e81d00e406603201340797c04001f40f206c02e0107ab1c0c2e00e404001e40e206e028013c09a04b022f683ac16c0b005782a011c086ff07703ac1c20cf066831815e091cbe1c5032c001f20f607903781b40d405c02dc15c0a804c824806dac428208003e81e40b805802080e3e01c00d906402635881fc0de064017dc4100079034016008203e0180083c81d00d006102f0140082019d706482e016e0a004c82535887141fe0f107083601920a0d6205f02a013c03f760b005682a814808cff07e83e41c20db04eeb10b002000c2054027812408a02000ec001c40dc06802c014009204601800232f8314098048022e682f01760b00568290117ee0e705f02c015e08efe05b02b813c04101ffd03881b80a004902080f8052020fe05d02b813c04101ff403981700b605802b81520a48003e81d00e206e02e014009a0410185f010007d03a01c40b804d020c001e40e106c035019e0c9050024bf815c09e04c010407e018,0x186c182217a5171a16c3165315fd15a6154f14de1492143c13d8138112f412671242121d11d41147112210a210660fdb0f770f040e770e200dca0d740d110cbb0c720be80b840add0a8609df097c090c08e7083507c20786074706d60674061e05b80579053004e7046703ea03ab0355030c02c30254020b01a8012b00c700560000) else (0x1e20ee07603a01c80d40678314160084eac7030be02000fa07a03a01c40cc03c8003fc1fa0f207703901bc0d405f024a000e206e02e814009a045018008002200ebe82000fa07903881b80d804902280e358955029c08003e81b80c205802a013c09203e01d808003e00e0027f83f01f40f807b03801bc0cf06002fba018a0b705802a4124091045021358840418207e0384001fe0f907903b81c80de06a02f8125fe0f907903901c20de06a033c17c092e283c81c80e106f033c19a0ca06302bc1259209204882281139e0cd05802b41400920488213c81dc0e406f03501a00cf064824811c04ed006782c01400920488230109e40e406f034019e0cd05f02c015e092042013bf41e40ed07302b7e41e40f1070833415e091ba009000855504f027003c01cf2073039019a0bb05802b414974013c01ef907903c41d40e9fe07e03e41800118003c81e20e806a033c18a0b00427e03c81ba0d4067833017c0a004f8248109e40de06a033c17c0a004f826411c08400f4001f20f207883b81c80d006682c3fc1fa0f907903b81c80de06a033417e0990497903781b60cd04f8274132092047021003d8a0a90490244114089ec05d82c015a092046021bc81dc0e405f02c015e0a90490238109d58e5a0f607903b81d40e8072031814de40e406f034019e0ca06302bc124084f206a033c17c0a004f8274124084cf04f824811e084d006682c0140099049024411d920a90490228113e40ed073033415be20cf06682a414009204882133415a092046821b4019a0a9050024812208e04667824812208f0425d02d3808ae916a40456a413c02200f5d22d3827804401eff07903bc1c80cff2077839019e0afcf057824811e084920450218109e40ea07303935881ce000fd07c83d81b00b8fd076036c1a00cf0668232e008003881b80d80680278136000fd07603701780a004e8232e008003c81c40dc05001800a7fc1bc0d0067832818c0af048c001fe0fd07a036c17809d8003f41e80cd0568277f41f40de06d833c19a09a,0x172916ac162c15ae152414a613cb134e12de129f122111a4111910dd107a0ff00f8d0ef60eba0e640e3f0e000d9d0d780d3c0d000c8f0c050b7b0b0a0a7309e909a0094a08cd084d07d00760072406c10685064905e605aa0547050b04e604c1048f0450041403d8039c036d033e032602dc0286022201be015a00f700a000560000))) else (if page < 19 then (0x174813c0980480104043b60bc050027412808c8003c81e20ec072033c1920c50585800fa06102f016008201dae05402701200410188070021bc0b7050027c13408ee284001fa0e106f035c19a099c004001fc0ec06e02f010407c0300107e83b81d80eb06502ec155dac2f00e106082f81780b8058028010007f034019c07197c38a05a02b6783341400920488230110084e283e41e20e4068033c19a0b00568107ab197c38a10007e83c81e20ee06002c014c066ff079039019e0bb05802bc1520920427903b81c80be05b82c015e0920470212000ff07c83c81c80e106d035c1a80d006783281800b604f027012408e04602138a0f605c02dc1640a604b7141f00f106783341800ad0540248122084e283e41e20ec072034019e0b0020eb107c03c41820be05e02e01600a004001fc0fa079030817809204101f00f0070020ee06802f81600af0500248122084e060f00387e83c41dc0e806802c35881e40d4069024eb106b03500f2059024ff83e81ec0f2072035019e0be0496b10a081f40f206102d010406fac42c00f804001840bc05a02800838a04d002d702a013807102080c4039920c505c02c015a0a90537883b81d80e406e03501a00ca06282c015208c04272035019e0c505802a41400920488213b583c41820be05c02c014004101ef9035019e0be050027c132084e284e81dc0ec075832817403e01e00ec06e01aeac7030e285c010007f03881a009a0308003f41e80eb06e02f2000fd07d03ac1c20cd8003fc1f40ee06f02dffc1f40f907b03b81c20cfa003000fa07102080e00600208003e81e40e206e033815c09e04d01c72035019e0cc064831415e0a904e8247ab1c0c2f80e404001f40e4066032016c09b7c04001f40d806b02d8136f0079038819c0ae049020ff83ec1b60bc05d028013a094b0009e049024009e02f00780132f87140abe40da06a033c14009f04e826412408e04302134019e0c505802801240910464001fe0fd07c83c81dc0de06b831415340060018408203e01d80e0061d58e0655406002000dc06402080f807603801800bc01c004ae050027812c02e01400780380180086b107c01840b405902a65f0e2833019174813c09c0308104043c507f83f41f20e406d830016c0998003fc1fa0f406d8276000fd07903c41c80d4067832418a0bf057829c109ac41fe0fb07b039019e0c905302040f2041,0x1b191acd1a841a1319bc1959191018ac182f17d9172516f316901612157814fb147e137e1327129c122b111c10ac1087103e0fff0fb30f430edd0e6a0e470df10d9b0cf70c7a0c070ba40b0c0a8c0a4209f809ae095808f4087707fa076d071606bf065c05f605d1053a04d7045903f5033402b7026b023901ed017c0132008d0000) else (if page < 20 then (0x1ac42000f9072035019e0c504201f40da04dcbe1c50b802000f207103701840617004001e40e206e0280104053b00d705c02a012002800f00700300108003f41e40f107703901a80d0067832418a0b00426b108003f41c80de06b833c18e07e9e04c02400c204101080423c06102f010407c01f00b003b5885801f008003081500a004f026812c08bac42fc0e406a01fc0f206402a013c08203ed6217e072035010007f03c81900a804f01f6890bf03901c20df06a01e40c805402080fab815809e04801ac05601e0084001fa0f207083781a00c90628282580ae05602a013c090035813408201e0087403201700b005702601200840388104063ac42f00d606a02000fe07903401500937e04001fc0f406e02b80fb5883901a808003f81e40e206402a013c09a03e0184001fa0f2070835019e0c90628282f013605b02000f207603400f807003700b74030415c09004401c4082031d6217e06a02000fe07903701900bc05401f65f060810407f97c38a08003c81c40dc06102f0134060020d620e404001e40e206403081780a804f02680c0041ac42200ae04f026009e04d01800b804001e008c001f80f207083781b40d406803301930007d03d01d00c205e02e012408a03c0106b10be03901a808003f81f40f2071032015009a04502080f0070030bf05f010007f03e81e40ec06e02d80f32f87142e208003f81f40f207102480f0071d58e0617004001f40e2064027812406197c38a08003e81e40ec06102b813c070020aaa0ae04800b802127fe0fa07c83b81bc0bef705b02a014e086ff07e83b81d60cf06682aa000f207883b81a80d006282c01520848003fc1f40f907903b81d80e8072033c19a0aa053013ec008003081780b005000edc010007103701b00a00298003fc1fa0ec06e02f01740ae05682301154008c030010005802080dc04001f00cd0018006102080f80780380184001fe0fd07c83ac15bf20e807382c015e0ad054d0017e0a1040010407c03c01c7d03b81d80eb06783341550007c83d81d00e006c03581900c58003fc1fa0f2072035019e0be0497f83f41f20ec06e02b7c01da0e0068832018a090ba40db06a033c19a099048021003c01c0087f03f01f20f002080c00400118003f41d80eb06d8337fc19e0be05802bc154091f005702b0120041018ff83e41ee0f207703b01d60de06e03501940bf05d02b81580928003fc1f20f2070835019e0cd050024bc015c0a804801040630007f83f41e80eb05e02b6000fd07c83ac1b80bc,0x1c891bfc1b891b251aa81a031990193a18d6184917bc172f16a2163f15ce154314b9143913e2133b12ca123f11dc114f111d10900fe90f4f0ed10e470d6c0cee0c610be10b540b150b0d0ac40a880a3209b4090208ab085407c9074b06e7069d064705e3058d051c04ab0462040c037f031c02d2027c0233016800ea00a1004a0000) else (0x1dacd6268932f87142020f1072038018209204801f40e006402a01072f8380182071020de02e008003e81e40e206c0338140071ac438a17e08083040f0064030815007d97c2fe0c1020df010007d03a01c40c204d020e5f0800304083ac42f00e106c835019208003f81f40a8041ae04f024010804f017004001e004cbe1c507083441237803e81e40e205802481075885f81a808003f81f40dc06402a013c07d97c38a10007083781a00a003e81c409e0410186082c015a0a90478213c01820ae048023c108041018f903b81c80de06a034019e0cd047013a000f907903c41dc0d006783341960c5cbe1c5030814409f740ae054024008203a018dfa2e883c81de0e406683041700b005700b00517481e40d406782f81400900420184082021,0x8fd082207e3076506e506b3064f061d0590052004e1048a03fd0363031a02b7023a01bc017d0127008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1301 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8856 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000200000000020000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000020002001100000002000000000005000020010010001000020000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8857 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8857 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8857 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8857 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8857 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8857 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8857 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8857 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8857 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8857 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8857 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8857 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8857 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8857 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8857 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8857 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8857 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8857 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8857 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8857 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 21, refAt (1280+i.val)<8857 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1301) : refAt i<8857 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<81301, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1301) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<81301, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1301
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b838b801ee0bc2007b81a5801ee06c206ea803ac0d9400eb078d04f64008613720021826a8008609ae002182a0800860e52002183af800860a460021836d8008606d2002184308008612360021842f8008610620021842c8008613a20021850e8008606ce0021810b8008604260021810d8008604320021851080086061e002181838008606220021818a80086062e0021826d8008609b2002182708008612a60021839d8008613da002181fc8008607e2002184f48008613a60021837e800860ec6002181ab80086010e0021837f80086121600218069800861382002181388008611be0021806a80086116a00218506800860ff20021839f800860f120021803a8008600f6002181c3800860f72002183aa8008601d60021850a800860e1200218083800860daa002185078008600420382806ac26e401ab0523006ac09c401ab0541006ac1ca401ab04e1006ac27b401ab08df006ac1d7c01ab073b006ac274c01ab0763006ac0fe401ab04ed006ac13ac01ab06db006ac0da401ab0a0b006ac0354024f07f90093c1cfc024f07890093c01ec024f00e10093c1d54024f0a150093c1394024f034f0093c041c024f01470093c08f4024f04970093c126c024f079b0093c270c024f026d0093c1c3c024f06f90093c1324024f087d0093c1054024f041b0093c18a4024f09390093c1554071100d5801780356006e00d5801a80356006600d5838180356140608d88043c26e4010f06db0043c2874010f021b0043c0864010f030f0043c0c54010f04d50043c135c010f091b0043c217c010f08310043c2164010f09d10043c1504010f07290043c1384010f0a210043c0c1c010f04db0043c27b4010f09e90043c0d5c010f03670043c1d7c010f03170043c254c010f073b0043c274c010f07630043c1bf4010f03110043c1364010f02130043c085c010f08610043c0dac010f03690043c148c010f03410043c12c4010f02750043c2054010f02150043c04d4010f08e30043c226c010f0087006ac261401ab098b006ac15bc01ab048f02c24021e1372008782918021e1136008782a08021e0e520087826c8021e01d20087813a8021e0962008781f88021e07f2008783af8021e0e76008781b58021e06d2008784e28021e028a008780a38021e126a0087831c8021e0e720087850d8021e01aa008780658021e0a1e008780438049e0e92012782d78049e0ffe012780938121e099a048784658121e090e04998366812660f6e049984a08279a026b09b9009ac1b6c026b0945009ac0fc4026b03f9009ac1d7c026b0541009ac254c026b073b009ac0da4026b075d009ac1d6c026b0321009ac2264026b08b5009ac2834026b08a1009ac2714026b04cf009ac0514026b0135024cc24d409330739024cc035409330387024cc13a409330383024cc1cbc09330a0f01c24085613720215836d8085606d6021581b48085606820215840a8085609620215850e8085604360215810c80856061e0215818a8085609aa0215826b8085612360215842f8085610620215842c8085613a2021582a0808560e5202158270808561442021581838085609b6021584f68085613d2021581ab8085606ce021583af80856062e021584a9808560e76021584e9808560ec60215837e8085607e2021581888085609b2021581fc8085610c20215810a8126611320499845a81266083e04998506812660aee049984e281266141e049980a281266126a0499839c8126601aa0382810ac26e4042b06db010ac0dac042b0369010ac0d04042b0815010ac1354042b04d7010ac246c042b085f010ac20c4042b0859010ac2744042b0541010ac1ca4042b0a1d010ac0c3c042b0315010ac1384042b0a21010ac0c1c042b04db010ac27b4042b06fd010ac09d4042b04b1010ac086c042b0219010ac27a4042b0357010ac0fc4042b075f010ac0c5c042b0953010ac1cec042b0311010ac1364042b0215024cc084c09330217024cc0d9c09330523024cc238c0933089b024cc12a409330499038fc1e2c0e3f026d038fc1ffc0e3f022b038fc032c0e3f096d038fc27540e3f0125028a4126610620499826a8126609ae049982a08126610be04998276812660ebe0499824c81c7e084a071f827281c7e09ee071f809381c7e0692071f84ee825aa095302750254c08dc0953022d0254c16bc0953026d0254c1264095304730254c109409ed035784dc80d5e09aa0357837e80d5e10c2035781b580d5e142e0357845380d5e122e035782d980d5e06ae04a98116812a611ce04a98212809b206af09b901abc285c06af04d501abc1bf406af086101abc229c06af05b301abc0dac06af085901abc217c06af093d01abc245c06af04d701abc148c06af090b01abc22cc06af024d01abc21f406af054b01abc09b406af0225023240c3e1372030f851080c3e143a030f810c80c3e0436030f81b380c3e13a2030f836d80c3e10b2030f841880c3e10be030f848d80c3e10c2030f81b580c3e09aa030f826b80c3e0a46030f83a380c3e1446030f851380c3e11de030f83ba80c3e0e3e030f84f680c3e13a6030f837e80c3e06ae030f829d80c3e1452030f845380c3e122e030f82d980c3e04d6030f848580c3e061e04a982548282a04d709b90135c08b404d708e70135c109404d5030f84dc80c3e0db6030f841880c3e09aa030f826b80c3e143a030f851380c3e11de030f848d80c3e10b2030f84e880c3e1442030f83a380c3e1446030f838f80c3e06ce030f84e980c3e1052030f843080c3e0426030f81b580c3e10be030f83ba80c3e13da030f837e80c3e0a76030f810d80c3e0432030f81ab80c3e1452030f84aa80c3e0e06030f826880c3e122e030f82a080c3e0e52030f8187824ee09b2093b810b824ee1276095781f88255e06be0957810a8255e0dfe095784858255e12ae0a2b80be82422145309b90514c1354145304d70514c1504145307290514c287414530a270514c1dd41453030f0514c1364145306db0514c246c1453085f0514c20c41451) (ReplayFast.packedGroup 3 0x30b0025c0bfc009703470025c1384009704db0025c034c0097063b0025c053c009701250025c27ac009705cf0025c277c0097080b0025c203c0097004b006ac0d7401ab046b006ac10d403f9008780108021e09ba0087826a8021e09ae008782a08021e0e520087830c8021e1422008781488136200f7009b003dc150400f7075f003dc144400f70729003dc0d9c00f7007b0043c1384010f03030043c0c2c010f04db0043c1e34010f04d90043c1cf4010f014f0509401ee06ce007b804d801ee0a82007b83af801ee0a22007b8394801ee07e2007b8069801ee0c76007b80a7801ee024a007b80a2801ee00ea007b826d801ee05fe007b826c801ee07f2007b83e6801ee0aa2007b81a3801ee06ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd5850a803560aa200d581a38035606ba00d5838b803560bc200d581a58035606c206ea8025c0d9c0097009b0025c15040097075f0025c1444009707290025c1c4c0097) (ReplayFast.packedGroup 0 0xd5826c8035607f200d581b38035606b200d58270803560c1e00d581f88035601a6))))
def a0 : List (Nat × Nat) := [(16,0x197c182041), (37,0x35884041fa0e407083781a80d005f02e015c0a004f01c40c80540278124082030), (58,0xd6217e072035015c09e04801fc0f206402a013c082010), (61,0x6b108083b81c80e106f03501a00be057028013c09003881900a804f0248104060010), (67,0x197c38a10007083781a00cd05001c4082030), (106,0x3b585f02f010107e03e01dc0e106f03401800be05001c4092041), (309,0x1dc0d0067832418a091047023411204e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91831c802460c76009180478024600fa08148028c135400a304d70028c150400a3075f0028c20c400a300210028c137400a305110028c0dac00a303690028c030c00a300b90028c041400a304b90028c18e400a3063b0028c1e3400a306310028c18d400a300910028c02041029004f84dc8013e08ae004f82308013e0946004f80b08013e009e005181a3801460e560051832880146110a0051837780146018600518405812e2009f04a30027c2244009f05a90027c0d44009f04810027c18ec009f08950027c0414009f09810027c0d2c0955001b84dc8006e10c2001b845a8006e0042001b826e8006e04ce001b812f8006e114e001b844c8006e0642001b826a8006e09ae001b82a08006e0e52001b82918006e0036004f81968013e00a2004f80278055602aa021580ae8085602b20215826d8085609c20215826c80856043602158251808560c2e0215810b80856059604c28027c26e4009f03210027c2184009f08990027c229c009f08b50027c006c009f032d0027c0144009f04d50027c135c009f05410027c1d7c009f08310027c0084009f04dd0027c1444009f02670027c09a4009f025f0027c217c009f091b0027c0dac009f03690027c1ca4009f02150027c013c043304b9010cc03f4043302190136c138404db08650136c205404db009b0136c034c0c75021984dc808660a8202198394808660a4602198251808660432026d826d809b60436026d830b809b6042e026d81658130a043709b9010dc067c043704c5010dc206c0b490219825180866065a0219825c808660296021983868086612e2021983218086606ba021981b080866042e0219814b80866033e021982ed8086608c205a4810bc17ac042f0457038a4013e1372004f80288013e0042004f826e8013e10be004f848d8013e09aa004f826b8013e0a82004f83948013e0a46004f819e8013e11f6004f826d8013e1016004f84078013e0e1a004f80278085e09c2021782518085e08a2021783748085e08ca021782628085e059e05ea810ac26e4042b001b010ac0cb4042b0359010ac2184042b08b5010ac0084042b04dd010ac099c042b08a7010ac2264042b0831010ac217c042b036b010ac0da4042b04d5010ac135c042b0541010ac1ca4042b0523010ac1364042b03f9010ac053c042b0213010ac0cf4042b00fd010ac0164042b03f1010ac1384042b08eb010ac26440f19005181ac8014600420051826e801461062005181b58014606d20051826a8014609ae005182a0801460e52005181b38014600a20215826c8085607f2021580a78085604260215807e8085600b2021581f88085609c202158181808561322078c8109c1354042704d70109c15040427075f0109c1444042709bf0109c2054042700e902524053e09aa014f826b8053e0a82014f83af8053e1062014f80108053e09ba014f82888053e06d6014f81b48053e0972014f807e8053e137e014f840a8053e01d207808028c0d9c00a300210028c137400a308310028c217c00a3091b0028c135400a304d70028c150400a307290028c0c2c00a302ff0028c138400a304db0028c1c3400a3004f0028c12e400a3014b04f64013e1372004f81f88013e09aa004f826b8013e0a82004f83948013e09b6004f83af8013e1062004f80108013e09ba004f82888013e10be004f84308013e06d6004f81b48013e0eba004f83ad8013e0f1a004f80288013e009e014f804f8053e0e06014f82688053e113e014f82668053e09ce014f80a78084e102a021380698084e0fee0213831d8084e00b2021380798084e024a021381f28084e0c6a0213803f81922029f036900a7c1d7c029f054100a7c2514029f086300a7c03cc029f010303a04006e1372001b826a8006e09ae001b82a08006e0ebe001b84188006e0042001b826e8006e0a22001b84308006e116a001b81338006e04d2001b812f8006e114e001b844c8006e10be001b848d8006e06d6001b81b48006e0e52001b80258006e0682001b840a8006e029e001b81b38006e026a001b81098006e0e26001b81858006e05fe001b81428006e09c2001b826d8006e0f1a001b84008006e10c6001b80288006e009e001b800d8085601e609ca8109c0cf4042703670109c0d64042705410109c1ca4042704d90109c03a4042704a50109c0494042701450109c07f4042703030109c233c0f1901fd84dc807f60a8201fd8394807f609b201fd81fc807f606ce01fd8291807f609c201fd8307807f610a201fd841c807f606c201fd81a5807f6129601fd838b807f606ba01fd81a381f12029f09b900a7c2184029f089900a7c229c029f002100a7c1374029f025f00a7c09a4029f026700a7c22d4029f004b00a7c0dac029f04d500a7c135c029f054100a7c1ca4029f052300a7c2844029f09d9026c404d60132013582a0804d60ebe01358288804d60e52013581b3804d6024e0135826c804d606160135817f804d609c2013584ed8136a024f03f90093c03a4024f07a90093c0f84024f03f10093c201c024f04e10093c0d2c0d75004b826a8012e09ae004b82a08012e0ebe004b84188012e0042004b826e8012e0a22004b842f8012e1236004b83948012e0dfe004b84858012e010e004b81b38012e00960127819e8049e00f60127826c8049e07f2012784df8049e01fa012780a78049e00ba012785098049e07e20127826d8049e060604e0803dc0d9c00f7009b003dc150400f7075f003dc144400f70729003dc0c2c00f702ff003dc138400f704db003dc034c00f709ed003dc053c0c75004b81b38012e0136004b82a08012e0ebe004b82888012e0e52004b803d8012e024e004b83898012e0616004b817f8012e0096013581a3804d609c20135826d804d6067201358069804d60c76013580a7804d601ea01358092804d613da01358324804d6101e01358028804d6009e013581f3804d6089a013583f180efa024f03670093c1504024f07290093c1d7c024f04d90093c26fc024f01250093c0514024f00d50093c0c0c119d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x777003fc150400ff075f003fc20c400ff0511003fc218400ff08b5003fc229c00ff0899003fc0c8400ff085f003fc0dac00ff0369003fc148c00ff0651003fc12ac00ff0091003fc03f400ff00f3003fc12e400ff033d003fc02e400ff078d003fc18d400ff08f9003fc01fc102900b984dc802e605f609988027c1354009f04d70027c1d1c009f01610027c0084009f04dd0027c0274009f091b0027c1ddc009f05410027c1d7c009f08310027c1444009f085f0027c0dac009f03690027c148c009f032d0027c168c009f060b0027c013c017302fb005cc014401730651005cc12ac01730091005cc03f4017300f3005cc12e40173078d005cc18d4017308f9005cc01fc1029009181b58024606d2) (ReplayFast.packedGroup 2 0x5184dc8014609aa0051826b801460036005183a38014602c2005180108014609ba0051804e8014610c20051845a80146114e0051844c8014606420051842f801460a460051803f80146018600518028803ce097200f3819e802e200ff09b9003fc135400ff04d7003fc006c00ff0747003fc058400ff0021003fc137400ff009d003fc246c00ff))))
def a1 : List (Nat × Nat) := [(13,0x65f0e283841a80cf04781c4082030), (37,0x197c38a0ee07083781a80d006402b814009e04801c4082030), (39,0x65f0e283f41f20e0057028413c090038810406000e), (40,0x197c38a0fd07c835019e08f0388104060020), (61,0xd6210107e83901c20d403881900a804f024810407c030), (72,0xcbe1c50b802000e206e02e81640a0030), (92,0x7f83f41f20f2072035019e0be), (147,0x1dac1c20de068030014008003e81c40dc050026810407c030), (154,0x6b108083901c20de06a03401800a003881900a804f026810407c030), (167,0x65f0e282000fa07102080f8060020), (254,0x1ac42f817808083f01f00f007203841a80d0067830017c0a0036013408a041), (265,0xcbe17006282000fa071032013c08a030), (267,0x4001f20f607a03841bc0d8068030013c090)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50362400ee1372003b8010800ee10c2003b8453800ee116a003b844c800ee070e003b8381800ee09a2003b826a800ee09ae003b8291800ee09ba003b8134800ee04be003b8003800ee0eea003b81b5800ee1362003b81b3800ee1236003b840f800ee0026003b81c8800ee07ea003b8031800ee0036003b8098800ee083e003b8214800ee063a003b84dd800ee04c6003b8190800ee10be003b81b4800ee0a82003b8394800ee102a003b837d800ee00d2003b8293800ee00de003b801d801de12b20077827f801de127e00778270801de112a007781a5801de133a007781b0801de05de0077837581362007702c3001dc0ad400770591001dc18040077032f001dc145c0077031b001dc15740077000903624006e089a001b82298006e0aba001b84bf813ea002709b90009c0e1c002704d50009c135c002705410009c1ca4002704330009c0214002700630009c004c0037001b001dc225c00770429001dc107c00770097001dc17e4007702bd037d4006e0e06001b82688006e070e001b80108006e09aa001b826b8006e0a82001b83948006e0832001b82078006e0a02001b83e48006e0bfe001b82268006e08a6001b82708006e055a001b82ae8006e06ea001b84bf8006e0dfe001b80548269a000f09b90003c2184000f08b50003c229c000f08990003c0d64000f001b0003c00e4000f002f0003c00dc000f09850003c262c000f03370003c26e4000f00210003c1374000f091b0003c1354000f04d70003c0e1c000f081f0003c10cc000f08310003c217c000f08610003c0dac000f03690003c1504000f07290003c1d7c000f00770003c1bfc000f08150003c0214000f003b0003c045c000f00970003c225c000f08b10003c1064000f05010003c17fc000f07c10003c0ce4000f044d0003c114c000f03510003c0a9c000f04e10003c1574000f03750003c1ffc000f00490003c001c016b010b04eb4025e0e06009782688025e08520097820f8025e103a009782fc8025e0a3a009781ca8025e06aa0097822f8025e08ba0097826c8025e0f760097800a8025e016a07608042c26e4010b07030042c1344010b04330042c0c84010b00790042c1404010b08970042c10a4010b041f0042c2074010b051d0042c0e54010b045d0042c0114010b07bb0042c00540f2d007784dc801de00420077826e801de12360077826a801de09ae007781c3801de103e00778381801de09a200778219801de137600778190801de10c2007781b5801de06d2007781a0801de00d200778485801de013a0077803b80216012e0085803c802160a020085844b8021611560085821480216103a008583a280216072a0085822e80216008a008583d881eea00f3044d003cc114c00f3055d003cc1f4406e9007784dc801de068200778485801de00420077826e801de0136007781b4801de06d600778034801de12360077826a801de09ae0077840f801de0866007784dd801de0a82007783af801de106200778288801de06420077842f801de09da00778430801de0a4600778079801de072a0077822c801de11aa00778409801de08fe0077844b801de09c600778272801de0a0200778042801de089a00778229801de012a007782ae801de06ea0077803b801e600f200f98024803e6000e07ee8079c26e401e703410079c242c01e700210079c137401e7009b0079c10cc01e704d50079c135c01e705410079c1d7c01e708310079c144401e703210079c217c01e708610079c1ca401e705230079c011401e703f30079c013c01e700630079c148401e704fb0079c0ce401e703f10079c157401e705010079c138401e708970079c1d4401e707c7044a402760e06009d826880276070e009d819680276002e009d84bf80276002a009d83a38027606fe009d8149802760302009d822e81dea009f03690027c0dac009f00690027c246c009f04d50027c135c009f081f0027c1904009f07190027c18fc009f073104b54006e1372001b826a8006e09ae001b82a08006e0ebe001b84188006e0042001b826e8006e0a22001b84308006e116a001b81338006e04d2001b84538006e1132001b81908006e1236001b82758006e06d6001b81b48006e0e52001b83ae8006e0eb6001b800d8013e0e8e004f83bb8013e013a004f80b08013e009e00f3826c803ce042600f3807c803ce020a00f380a2803ce00fe00f38196803ce003e00f3800c803ce002e00f384f9803ce114200f381c3803ce06f200f38267803ce086200f38274803ce01e60155840a805560df6015580348055602aa021581c48085608b6021583968085600a20215837c80856112e0215805680856082e02158207808560c9e021581a3816da02ab075f00aac150402ab004303d9403ce07f200f380b0803ce143e00f38074803ce0f9600f381f0803ce081600f383d4803ce06c200f38270803ce067a00f384db81e3200ff0369003fc0dac00ff0831003fc008400ff04dd003fc058400ff04d5003fc135c00ff0541003fc1ca400ff04d9003fc084c00ff0105003fc027400ff091b003fc1ddc00ff077f003fc215c1029004f84dc8013e09aa004f826b8013e0036004f83a38013e02c2004f848d8013e0042004f826e8013e0eee004f82a08013e0ebe004f84188013e0a22004f84308013e116a004f84538013e1132004f842f8013e06d6004f81b48013e0e52004f8027801fe09c2007f84fe801fe01f2007f803f803ce109a00f384e68205200ff09b9003fc0c8400ff032d003fc007c00ff0019003fc005c00ff09f3003fc0e1c00ff0379003fc118400ff0431003fc014400ff0897003fc105c00ff040f003fc158c00ff0625003fc114c00ff055d003fc0e0c00ff004703b540146083e0051821381842009f09b90027c1354009f04d70027c006c009f07470027c2184009f08b50027c229c009f08990027c0c84009f004f0028c014400ff001f003fc006400ff0017003fc27cc00ff0379003fc115c00ff0563003fc118400ff0431003fc225c00ff041f003fc109c0c21) (ReplayFast.packedGroup 3 0x584a8800160c02000582c18001602da000582488001606ea000584bf80016000a00738320801ce0f220073819e801ce10ba0394801dc26e40077031d001dc2184007708a7001dc2264007708b5001dc1354007704d7001dc001c00770775001dc0084007704dd001dc246c00770387001dc207c00770523001dc09a40077025f001dc0dac007709b1001dc0d9c00770013001dc0e44007703f5001dc1c0c007704d1001dc26ec00770321001dc20c40077085f001dc1d7c00770541001dc018c0077001b001dc00ec00e703450039c251400e7090b0039c149c00e702ad0039c210c00e708ff0039c254400e706010039c0cbc00e704bd0039c0c6c00e7016d0039c1ffc00e703750039c01cc00ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5845a80016070e000580108001609ba0005848d8001609aa0005826b80016103e0005801d8001600f2000582138001608520005818e80016000e000583ba800160a46000581348001604be000581b5800161362000581b3800160026000583818001609a2000584dd8001610be000581a280016128a00058485800160a4e000581568001611fe) (ReplayFast.packedGroup 0 0x161372000581908001610c20005844c80016114e))))
def a2 : List (Nat × Nat) := [(2,0x65f0e2835019e0b0054829011e08b026810405c010), (3,0x197c38a0d4067823c0e2041), (9,0x197c1e20b005702b415209e048023c10808002f010405c010), (13,0x2e905001800b9054827812008002080f003e010), (29,0x65f0e2847c1a80cf05802a414808f045810405c010), (39,0xcbe5540e2853823c06e028013c09203e01d808003e00e), (40,0x1780a004e825011e08b), (60,0x4781720ae05482400bc041017007c02000e), (63,0x65f0e283f019e0710308104060020), (78,0xd620cd05702b413c09002080b8042010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85f0009c246c002703690009c1504002707290009c224c0027075f0009c004c0037001b001dc1d1c0077030d001dc0c14007704d9001dc136c0077040b001dc01d400770151001dc054c00770851001dc20ec00770799001dc03440aa1001b84dc8006e06ce001b80108006e09ba001b848d8006e09aa001b826b8006e103e001b80038006e0eea001b81318006e10c2001b845a8006e114e001b844c8006e1062001b82a08006e10be001b82768006e0e52001b85038006e002e001b800d800ee09b6003b83c6800ee00ea003b80a58016a00370017000dc0d9c00370541000dc1ca40037075f000dc0bf4003704d9000dc19ac003700b1000dc1ff400370143000dc20e400370045000dc0d54003700e5000dc2814003704e5000dc073c0cd1001381b38004e07da001380108004e09ba0013848d8004e09aa0013826b8004e070e0013840f8004e10620013842f8004e06d6001381b48004e0a82001383948004e102a0013837d8004e00d20013806c8004e013a001380098006e0e8e001b84278006e0012001b80618006e0816001b802d8006e09b2001b817e81e32002702bd0009c0274002703870009c207c002707030009c1344002709bb0009c1504002707290009c0c14002707250009c136c0027078d0009c1eec002700750009c05240f610009850380026014a07a28002c26e4000b00210002c1374000b091b0002c1354000b04d70002c2184000b08b50002c2264000b08a70002c0e1c000b081f0002c1c0c000b04d10002c001c000b07750002c09a4000b025f0002c20c4000b085f0002c0dac000b03690002c1504000b07290002c148c000b09b10002c0d9c000b00130002c0e44000b03f50002c0014001308970004c10640013040f0004c002400370301000dc0c14003702fd000dc138400370747000dc136400370a07000dc006c0077006f040a4006e0816001b800b8006e07e2001b80528006e10ae001b83d18006e0186001b81a88006e003606028004c103c001304170004c1064001303670004c0e1c0013081f0004c1c0c001304d10004c0c84001305410004c1ca40013075f0004c136c0013078d0004c142c00130009001dc01e400770501001dc180c00770447001dc0d44007702b1001dc0a84007704e1001dc1ffc007703f1001dc27b400770107001dc0544007705cf001dc20fc00770347001dc16e412fd000981b3800260e060009826880026070e000982a0800260e52000980318002602920009800d8002600ea0009830180026056204e08002c26e4000b08610002c229c000b08990002c22d4000b04d50002c135c000b00070002c1dd4000b00210002c1374000b091b0002c0e1c000b081f0002c148c000b02690002c097c000b036b0002c26c4000b03670002c004c000b03910002c0fd4000b07030002c1344000b02630002c20c4000b085f0002c0da4000b05410002c1ca4000b04290002c107c000b04270002c0014001304430004c111c001300730004c2054001306fb0004c00ec00130009003bc02f400ef0149003bc0b0400ef0255003bc0ad400ef04d9003bc188400ef0895003bc1eec00ef034f003bc005400ef0819003bc1d1c00ef0305003bc136c00ef078d0393401ce137200738002801ce086e00738221801ce084e00738214801ce10c200738453801ce11320073845a801ce09aa0073826b801ce000e007383ba801ce00420073826e801ce1236007381c3801ce103e00738291801ce04d20073812f801ce06d6007384d8801ce06ce00738009801ce072200738131801ce04ce00738275801ce10620073842f801ce0a8200738394801ce0ebe007381a2801ce121600738156801ce11fe007384a8801ce06aa0073825e801ce09b2007382c1801ce0ffe00738248801ce00de0073826d801ce0f1a00738285801ce0ab20073837c801ce12d6007382f1801ce021e007381a5801ce0f420073810180e5200df03f50037c150400df07290037c0c0400df03050037c138400df07470037c005c0f59003b84dc800ee000a003b8223800ee0886003b8213800ee083e003b8214800ee10c2003b8453800ee1132003b845a800ee09aa003b826b800ee000e003b83ba800ee0042003b826e800ee1236003b81c3800ee103e003b8291800ee04d2003b812f800ee06d6003b84d8800ee06ce003b8009800ee0722003b81fa800ee0e06003b8268800ee1376003b8131800ee0642003b8418800ee10be003b81b4800ee102a003b837d800ee00d2003b8004800ee0586003b812a800ee056a003b8310800ee112a003b83dd800ee002a003b83d8800ee067a003b83c6800ee0092003b83ce81572001305230004c0dac001309b10004c0d9c001305410004c1ca4001309590004c16f4001304ff0004c24fc001304e10004c0d44001308950004c0d2c001303f10004c2674001303610004c0bbc001304d90004c1bac001301530004c051c001300750004c212c001304db0004c02940013030503a34001613720005820f8001608520005818e8001610c2000584538001611320005845a8001609aa0005826b80016000e000583ba8001600420005826e800161236000581c380016103e000582918001604d20005812f8001606d6000584d88001606ce00058009800160722000581fa8001613760005813180016064200058418800160a820005842f8001609da000581b4800160e520005801d8001600f20005800280026102a0009837d8002600d2000982938002600de00098004801ce12b2007382de801ce09fe0073849f801ce09c2007381a8801ce112a007381a5801ce07e2007384ce801ce06c200738177801ce09b200738375801ce02a6007380a3801ce00ea00738425801ce09b600738052801ce060a07468004c0d9c001305410004c1ca40013075f0004c148c001302c30004c0b04001302b50004c1644001306010004c1364001304e50004c145c0013032f0004c0c6c0013055d0004c0124001300090039c27c400e706cf0039c1d1c00e7079f0039c0c1409b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b0009c138400270013001dc0f9400770055001dc0fe4007704d9001dc25440077030d001dc0bf400770351001dc1d1c007704db001dc002400770a07001dc01d400770815001dc1e8c0077014d001dc2434007700ab02554006e0042001b826e8006e1236001b826a8006e09ae001b840f8006e10be001b82a08006e0e52001b81898006e0602001b84b38006e0612001b83a38006e0f1a001b837d8006e09b2001b85038006e002e07fc8009c26e4002703670009c2184002708a70009c2264002703370009c00140027038d0009c00c4002703910009c0fb4002708b50009c0e1c002704d50009c135c002700070009c1dd4002700210009c1374002702630009c097c002703210009c20c40027) (ReplayFast.packedGroup 2 0x9c26e4002708610009c229c002708990009c0cdc002700050009c0e34002700310009c0e44002703ed0009c0084002704dd0009c246c002704d50009c135c002708b50009c0e1c0027081f0009c001c002707750009c09a40027025f0009c20c40027085f0009c0dac002703690009c1504002707290009c0d9c0027))))
def a3 : List (Nat × Nat) := [(2,0xcbe1c506a033c1600a9047810405c010), (4,0x32f871410007903a01a00c205e0278124070020), (9,0xcbe1c5080835019e08f02080c405c010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9826f802a6097e00a9842f802a6113a00a981b2802a610c200a981b5802a6010a00a98172802a605c600a98232802a613ea00a9804b802a604de00a9829d802a60b1a00a98219802a6008a00a9819b82122012f02bf004bc117c012f023f004bc0934012f024904d4402160a460085844e8021606ca008582a0802160e52008582b580216125e008582b68021609020085834480216049e008581248021613ea026e8006c26e4001b00770006c117c001b085f0006c1354001b04d70006c148c001b08590006c0084001b04df0006c12fc001b089d0006c23ec001b001b0006c0d94001b04dd0006c20c4001b08610006c0dac001b05410006c1ca4001b06fb0006c242c001b02350006c08e4001b02310006c08ac001b026f0006c01cc001b04e10006c0034010b056b0042c24bc010b04810042c1a24010b08950042c2374010b04710042c091c010b04a10042c260c010b08970042c1124010b06650042c15f4010b01c703494003607e2000d822f80036067a000d81a8800360a82000d8276800360ebe000d82918003605ca000d81718003605c2000d817c8003609ee000d844a8003609ca000d821280036085a000d821780036053e000d815380036090a000d84a980036130a000d8303800361202000d8288800360132000d8071800360a3a000d82c08003610ca000d83c0800360f52000d821e80036088e000d817880036024a000d81968003607ca000d81f98003607ee000d8310800360b4e000d830c800360c92000d81cc80036001a0746803bc26e400ef085f003bc135400ef04d7003bc148c00ef0859003bc008400ef04df003bc12fc00ef089d003bc23ec00ef033d003bc006c00ef0365003bc137400ef0831003bc0dac00ef0541003bc1ca400ef075f003bc00ec00ef0953003bc262c00ef0511003bc011400ef0063003bc1bec00ef090b003bc026400ef0231003bc08ac00ef026f003bc01cc00ef04e1003bc162c00ef015d003bc0fc400ef0481003bc219400ef0783003bc15ac00ef00fd003bc0b9400ef04b9003bc146400ef032d003bc0e4c00ef09e5003bc007c0e8d007384dc801ce0a460073825f801ce113a007381b2801ce0a8200738394801ce05460073844a801ce05c200738121801ce0ad6007381658119200c709b90031c011400c704d50031c135c00c705410031c1d7c00c708310031c008400c704dd0031c254c00c705110031c217c00c705230031c216400c704df0031c12fc00c7089d0031c23ec00c7033d0031c0d4400c703650031c0dac00c703690031c1ca400c703450031c12c400c708150031c163400c705890031c026c00c7069b0031c231400c704810031c15ac00c702e30031c01bc00c707470031c058400c7063b0031c03f400c700630039c12e400e703ef0039c0fb400e7001f01b8401be1372006f826281b8a00c7063b0031c146400c7005d0031c03d400c707010031c0f8c00c703f50031c134c00c706f30031c1f8c0725004584dc8011609aa0045826b801160a82004583af801161062004580108011609ba004584a9801160a220045842f801160a460045842c8011609be0045825f80116113a0045847d80116067a0045800d8011606a2004581b28011606d6004581b4801160e52004580228018e068a006382588018e102a0063804d8018e00aa0063844a8018e0906006382408018e054a006382b58018e09c2006381728018e02ba006381f88018e0c760063807e8018e024a0063825c8018e0a320063802e8018e065a0063819d8018e07ca006381fb8018e0fb200638031801be04e207468031c09bc00c7024b0031c093400c702490031c186400c7088b01de4015613720055823f801560572005582c780156131e0055848a81192008b09b90022c1354008b04d70022c1504008b075f0022c20c4008b00210022c1374008b05110022c217c008b05230022c2164008b04df0022c12fc008b089d0022c23ec008b033d0022c0d44008b03650022c1ca4008b06fb0022c242c008b02a70022c0abc008b08950022c1384008b02e10022c0574008b03f10022c15ac008b08650022c0d74008b00fd0022c0494008b005d0022c0f940c8d003b826f800ee0062003b80e4817ca0063036b0018c217c006308610018c21640063053b0018c1354006304d70018c148c006306330018c27dc1215001b84dc8006e09aa001b826b8006e0a46001b842c8006e0042001b826f8006e097e001b842f8006e113a001b81b28006e09ba001b84308006e0a82001b83948006e1132001b84538006e04be001b845a8006e04c6001b80038006e0eea001b817e8006e11f6001b800d800c60ad600318497800c609020031830e800c6112a00318159800c612de003182d5800c60a8a003180e7817ca003709b9000dc217c003704d5000dc135c00370523000dc216400370021000dc137c003704bf000dc227400370007000dc1dd4003702fd000dc23ec0037033d000dc137400370263000dc2184003708b5000dc097c003708a7000dc226400370351000dc150400370729000dc1d7c003702e5000dc0b8c003702e1000dc119400370895000dc23440037034f000dc0a7c003702a1000dc1214003704e1000dc1bfc0037090b000dc2594003703f1000dc0aec00370337000dc17cc00370031000dc1d1c0037015f000dc02940037001b001dc244c007704b9001dc007c0077001701c4400c60e4a003184b9800c60522003182d2814ca0037011d000dc030c0037091b000dc1354003704d7000dc19240037035b000dc151c0037034b000dc1afc00370747000dc1ddc00370a0703274004e02ae001384258004e0aa2001384398004e068e001381ae8004e0c3606f68002c26e4000b04d50002c135c000b00070002c1dd4000b00210002c1374000b02690002c097c000b08610002c229c000b08990002c217c000b036b0002c148c000b03370002c00140027038d0009c00c4002703910009c004c003708cd000dc16ac003702bd000dc0adc0037090b000dc0a7c1129) (ReplayFast.packedGroup 3 0x7782c6801de0b1e00778241801de0902007782f0801de067a00778054801de066e007784c5801de08be00778219801de00ee00b58424809ba015303f10054c12b4015300fd0054c04940153005d0054c0f940fb100778124801de04960077822f801de0866007782ef801de108e007781ad801de066e007783ec801de024a04ac8006c26e4001b001b0006c1354001b04d70006c148c001b08590006c0084001b04df0006c12fc001b085f0006c2274001b036b0006c01dc001b000d0054c0afc015300a9005ac1a6c016b09a3005ac265c016b0097005ac2254016b024f005ac120c04dd00a984dc802a6057e00a98258802a608be00a9800d802a609aa00a9826b802a60a4600a9842c802a60042))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77826b801de0a82007783af801de106200778010801de09ba00778006801de05fa007784a9801de0a220077817f801de0e8e00778503801de0e520077817d801de09c2007781f8801de05da007781b3801de0036007781a8801de0a460077842c801de09be0077825f801de10be0077844e801de06d6007781b4801de068a00778258801de102a) (ReplayFast.packedGroup 0 0x7784dc801de09aa))))
def a4 : List (Nat × Nat) := [(2,0x65f0e2835019e08f02080c405c010), (6,0x65f0e284001fe0fd07482b8120041), (9,0x35885e01bc0d406302580fa0790340150082038), (13,0x197c38a0ff07e83a411e041), (24,0x32f87142000fd07883b819e0b0), (29,0x197c38a10007e83c41dc0e906002b8158090), (34,0xcbe1c508003fc1fa0f007482a4082030), (42,0x4001fe0fd07903c01dc0eb07483901bc0d4066832018a0a9), (49,0x32f87142000ff07e83c01d20cd0560240082030), (55,0x10007e83e41e40e106f036819e0cd), (57,0x1ac42000ff07e83e41d20e406a033c1960c9), (59,0x65f0e283fc1fa0e906682b8120041), (66,0xd6210007f83f41f40f807603a41c80de067833418a08e), (75,0x2000ff07e833c19a0cb06282e815c0ad), (84,0x6002000f207103701a00c2050024810407c030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6510042c18f4010b034b0042c0d54010b008f0042c02140223056d0088c2054022302fb0088c029409c1010f826a8043e09ae010f82918043e10be010f844e8043e05fa00308083c0fcc020f03f501c94040600420101826f8040609aa0101826b8040600b6010182908040606ce0101801881dd201f3000d007cc083401f30209007cc084401f3033d007cc018c01f30337007cc135401f304d7007cc148c01f3085f007cc008401f304df007cc227401f30859007cc0dac01f30541007cc0bfc01f30031007cc254c01f30039007cc00dc01f30033007cc157401f30393007cc0e1401f303eb007cc0fcc01f300b5007cc267c01f309d9007cc242c01f302910265402d6137200b581f9802d607d600b5817f802d6041a00b5819e802d6003600b5826a802d609ae00b58291802d610b200b58010802d609be00b5825f802d610be00b5844e802d606ca00b5848d802d609d600b581b5802d60a8200b58394802d600ca00b58033802d6010a00b582b5802d606ba00b58240802d60fb600b58434802d6112a00b58005802d6065e00b58498802d60dee00b582e0802d6121600b584fa802d6094200b58118809ba010b03610042c0b8c010b06e50042c003c0df1006384dc8018e001a0063800d8018e09aa0063826b8018e0a460063842c8018e00420063826f8018e097e0063842f8018e113a0063826e8018e1236006384308018e06d6006381b48018e0a82006383948018e016a006381a28018e09620063840a8018e00c60085829d8021605fa008580188021603920085815d8021611f6008580f18021603c20085819e802160422008584d980216112a008584688021609060085827080216010a00f98137803e605c600f9811f803e6049a00f98124803e608ca00f9844b803e601f2010183a3804060dc60101813e8040608d6010182cb8165201f300f3007cc0cb401f3001f007cc005c01f30019007cc034401f30379007cc11840ef500f380af803ce109e00f38061812e201a3001f04f94018e1372006381b58018e06d20063805a8018e068a0063840a8018e0962006381a88018e09aa0063826b8018e0a460063842c8018e00420063826f8018e097e0063842f8018e113a0063826e8018e1062006382a08018e0e52006383af8018e12a600638031803460a2200d1804d8034606ce00d1817d8034605fe00d181768034609c200d182c7803460e8e00d1824080346015200d1819e81782016b09b9005ac0034016b001b005ac1354016b04d7005ac148c016b0859005ac0084016b04df005ac12fc016b085f005ac2274016b04dd005ac20c4016b091b005ac2184016b036b005ac1504016b0729005ac1bec016b090b005ac08d4016b0231005ac08ac016b026f005ac02dc016b00b50068c138401a302fb0039402d6137200b582a0802d612a600b5804c802d60ebe00b58288802d606a200b58291802d6097e00b581af802d600ee00b580ae802d60a2a00b5819e802d6016a00d1807e803460e8e00d1825c80346065a0712805bc26e4016f0523005bc2274016f022b005bc12fc016f0231005bc09bc016f0239005bc0d94016f0541005bc1ca4016f02fd005bc0a7c016f08fb005bc240c016f0895005bc0b84016f0243005bc091c016f056b005bc1194016f0897005bc11c40cc900b580af802d60eee00b581f8802d606be00b583af802d60a8200b58291802d606b200b58288802d6139a00b5800f802d6002e00b5803b802d6067a00b58108802d60f060384803bc26e400ef089d003bc266400ef02ed003bc252c00ef0481003bc225400ef058b003bc12840d65000d84dc800360036000d81a88003609aa000d826b800360a46000d842c800360042000d826f80036097e000d842f80036113a000d8418800360a82000d82768003609ba000d848d8003610c2000d81b5800360e52000d83af80036001a007781b3801de05f60077817f801de05fa00778176801de09c2007783a3801de12a6007781f8801de0eee00778503801de0a220077803b802d60df600b58485802d6046a00b58118802d6045600b58137802d6016a00b784c5802de095a00b784e7802de01fa00b7807b802de065a00b7800f802de002e00b7800e802de016e00d1815380346112a00d181218034608ca00d18068803ce140200f384a5803ce09a200f38384803ce05a600f38381803ce0e0a00f3802381e0a01a303670068c0cf401a302f70068c1e0c01a3061b0068c0e1401a3018b01b9402de131600b782c5802de08fe00b78240802de09ca00b782f0802de13c600b7819e802de041600b783c1802de0a320392805ac26e4016b04d5005ac135c016b0523005ac217c016b0021005ac137c016b089d005ac0dac016b0077005ac242c016b022b005ac006c016b0859005ac12fc016b0231005ac09bc016b0343005ac08e4016b0235005ac1bec016b0945005ac1504016b075f005ac20c4016b04dd005ac0034016b02fd005ac254c016b0511005ac0bfc016b0747005ac281c016b091b005ac1ddc016b0729005ac0bec016b04e1005ac0fc4016b02ed005ac0d9c016b0351005ac0d94016b04ed005ac2184016b0335005ac117c016b00b5005bc12b4016f09cf005bc03f4016f0101005bc0494016f001f005bc005c016f001d005bc0064016f00d1005bc181c016f058b005bc11fc016f034f005bc1204016f04e5005bc1784016f00e3005bc0cf4016f07a9005bc1464016f03e3005bc0f94016f0649005bc191c016f00b70079c028c01e7090d0079c191401e706f70079c0d2401e7031f0079c13dc01e7031d0079c10b401e7042f0079c195401e7051d0079c044401e704370079c10f401e706a50079c080c01e709f90079c1d9c072900d184dc80346003e00d1822f80346054e00d1821980346112a00d1846e80346048600d1812380346094200d1823280346112e00d182be80346038e00d1833280346031a00d180c8827ca016b045f005ac0cdc016b0985005ac0a9c016b0433005ac2254016b08dd005ac12840af9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d5001cc135c00730541001cc0084007304df001cc0cdc0073010f001cc254c00730037001cc00340073020d001cc1574007303eb001cc082400730211001cc0cf400730035001cc00e4022f0063008bc117c022f0523008bc2164022f04bf008bc217c022f089d008bc0dac022f02ff008bc03e4022f0383008bc1c1c022f038f008bc0fcc022f00b5008bc0404022f099f008bc25fc022f0015008bc2764022f07bb008bc242c022f0181035a403e6137200f9822f803e610be00f981b5803e609aa00f9826b803e60a4600f98219803e610d600f9844a803e6090600f98153803e6121600f98423823a200c709b90031c003400c7001b0031c0d4400c704d50031c135c00c705230031c217c00c700210031c137c00c7089d0031c218400c705410031c018c01f30337007cc043c01f30953007cc00d401f30033007cc00dc01f3038b007cc22f401f30963007cc0cf401f30211007cc083401f300f9008bc1d1c022304d50088c135c022305410088c0084022304df0088c0cdc0223010f0088c254c022300330088c1574022301070088c0e4c022303850042c0fac010b00210042c1374010b0a070042c1354010b04d70042c246c010b07770042c1504010b04df0042c0cdc010b010f0042c254c010b00390042c1d7c010b08310042c1444010b05230042c217c010b089d0042c2164010b04eb0042c0dac010b03690042c1ca4010b00170042c0404010b00670042c030c010b00fd0042c12ac010b) (ReplayFast.packedGroup 0 0x1cc26e40073))))
def a5 : List (Nat × Nat) := [(6,0x32f87141fe0fd07482b8120041), (28,0xcbe1c507f83f41d20e105f8240082031), (49,0x32f87141fe0fd07482b0120041), (59,0xff07e83e01e40f007483901a80cf06582f815e08e), (66,0x65f0e283fc1fa068030810407c03c01d80dc06201f), (90,0xcbe1c50a083fc1fa0e907082fc1600af02080ec06e01f), (91,0x6b107f83f41e20e9072035019e0c906282bc11c084), (104,0x13c0980480184082021), (121,0x1ac4180079030815009e04902080f8060020), (124,0x197c38a0fd07483841bc0cf05802bc15a0a9), (128,0x197c38a14007e83b816004101f00f0070020), (131,0x1740ac048010407a010), (135,0x197c38a0ff07e83c419e0b0), (136,0x197c38a0ff07e82e816c0ac04f02400d006102080f8062010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x990031c225400c704e50031c13dc00c702a30031c120400c700e30031c0d2400c702e30031c138400c700770031c15ac00c7015d0031c078400c702ff0031c18f400c705b30031c1d1c00c701050031c0cb400c707770031c24340ca1004984dc8012609be0049825f80126113a004982588012600c60049802a801260b1a004982c4801260d360049817d8012601720049825180126118a0049823f801260ae2004980248027e0422009f80f08027e1106009f83048239200ab02fd002ac07bc0c65001584dc8005609aa0015826b800560a460015842c80056097e0015842f80056113a001584308005606d6001580f680056021e0015808b8005612c60015800a801560072005582588015600c600558422801560ae2005582c78015605f600548031c26e400c702730031c103400c7023f0031c19cc00c704830443400e603da0039842c800e610be00398430800e606d600398485800e60a6a00398493800e604ee003982e1800e60846057a800ac26e4002b01ed000ac1354002b04d7000ac148c002b0859000ac12fc002b085f000ac2274002b0861000ac0dac002b05c1000ac06ec002b01b9000ac2254002b0897000ac26cc002b0247000ac242c002b0277000ac08ac110d000d800d800360042000d826f80036001a0015803180056002a003980f38045a002b09b9000ac00e4002b0063000ac0034002b001b000ac0d44002b04d5000ac135c002b0523000ac2164002b0021000ac137c002b04bf000ac1374002b0831000ac217c002b0861000ac0dac002b0541000ac1ca4002b075f000ac0054013f01eb004fc0764013f0953004fc1444013f009f00a6c02d4029b021100a6c0824029b033d00a6c052c029b074700a6c0bfc029b004900a6c1bec029b090b00a6c0264029b023100a6c08ac029b09d900a6c22e4029b032d00a6c01cc029b04e100a6c0fc4029b015d00a6c12d4029b00fd031d4052e09aa014b826b8052e0a82014b83af8052e1062014b80108052e09ba014b82888052e140e014b80b08052e0c76014b807e8052e09720149800f80526002e014982ae805260dae0388805ac2274016b00b9005ac14ac016b048502c54027e113a009f81068027e0172009f82958027e037e058a800ac00e4002b000d000ac006c002b0351000ac1354002b04d7000ac148c002b085f000ac0084002b04df000ac2274002b04dd000ac2164002b0831000ac2184002b075f000ac1504002b010f000ac04c4002b0953000ac0524002b0511000ac0cf4002b0015004fc1574013f009f005ac02d40297074700a5c05840297001f00a5c18ec029700fd025c402d6137200b5826a802d609ae00b58291802d610c200b5842f802d6004200b5826f802d6113a00b5800d802d6001a00b58098802d6002a00b582ae802d610b200b58087802d6029200b5819e802d60a8200b583af802d6106200b5826e802d612a600b58288802d6007200b58031802d6097e00b581b5802d60e5200b5817f802d6009200b5837d802d6121600b58118802d6045600b584ec802d6117200b58196802d600e600b58270802d602ba00b58431802d601fa04b8800ac26e4002b000d000ac1354002b04d7000ac148c002b085f000ac2164002b0021000ac137c002b001b000ac043c002b0149000ac0824002b0211000ac0cf4002b0541000ac1d7c002b0831000ac1374002b0953000ac1444002b0039000ac018c002b0351000ac12fc002b0861000ac0dac002b0729000ac0fac002b0015005ac017c016b0747005ac0bfc016b0049005ac1bec016b090b005ac0264016b0231005ac08ac016b09d9005ac22e4016b032d005ac01cc016b04e1005ac0574016b0889005ac03f40971005f826a8017e09ae005f82a08017e0ebe005f84188017e0042005f826e8017e0a22005f85038017e02c2005f831d8017e01fa005f828c8017e0972005f800f8017e002e0388800ac0fac002b000d000ac1354002b04d7000ac148c002b085f000ac2164002b0021000ac137c002b001b000ac043c002b0149000ac0824002b033d000ac1504002b075f000ac20c4002b04dd000ac254c002b0511000ac00e4002b0351000ac005400bf0747002fc281c00bf0161002fc18ec00bf00fd002fc146400bf04b9002fc007c071d001584dc8005609aa0015826b800560a460015842f8005610b2001580108005609be0015800d80056001a001580878005602920015819e800560a82001583af8005610620015826e8005612a6001582888005600720015803180056097e001584308005606d6001583948005605fe0015800a8017e0092005f837d8017e1216005f81188017e0456005f84ec8017e1172005f80398017e09c2005f80ae8017e10c6005f807e8017e065a04b88024c12c4009306e30024c0a44009306270024c0b6c0b190015817f800560e0e001581f580056001a0015826a8005609ae001582918005610be0015842c8005600420015826f80056003600158087800560292001581048005604220015819e800560072001580318005608be001581b5800560706001581c78005607e60015805a8005600be001581968005612fe0015800a8012613b2004983dd801261216004980c081ad200730063001cc00340073001b001cc0d44007304d5001cc135c00730523001cc217c00730021001cc137c0073089d001cc216400730861001cc150400730337001cc043c00730953001cc00dc00730035001cc045c00730131001cc157400730149001cc084400730209001cc0e0c00730049001cc00e40297008503a340526113a0149805c805260976014982428162a026309b90098c083412c1011784dc8045e08be0117826a8045e09ae011782918045e10b20117825f8045e10be0117844e8045e06d6011782198045e10d60117844a8045e0906011781538045e1216011784248045e108e026e8042c1354010b04d70042c1504010b00210042c137c010b03370042c043c010b09530042c00d4010b00370042c0e0c010b038f0042c0fcc0109) (ReplayFast.packedGroup 3 0x63003bc162c00ef02fb00394018e0a82006384a98018e0132006383948018e0ebe0063823f8018e0546006382428018e09ca006382708018e0b82006380718018e07e2006380ae8018e066e006380f48018e0f06006383c08018e0f52006381968018e07e6006383898018e07820063800b81d1a009309b90024c0084009304df0024c006c0093000d0024c0054009303510024c1354009304d70024c148c009308590024c12fc0093085f0024c2274009303650024c20c4009305410024c13b4009304dd0024c246c009308610024c0dac009307290024c1d7c009300490031c1bec00c7090b0031c09dc00c702390031c08ac00c700b70031c22e400c709530031c128400c7042f0031c144400c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x210031c137c00c7001b0031c003400c700150031c135400c704d70031c148c00c708590031c12fc00c7085f0031c227400c708310031c150400c704ed0031c137400c708610031c0dac00c7075f0031c1bec00c7090b0031c09dc00c702350031c08ac00c700b70031c22e400c709530031c02d400c705110031c0cf400c702110031c082400c7) (ReplayFast.packedGroup 0 0xc709b90031c012400c7))))
def a6 : List (Nat × Nat) := [(6,0x197c38a0ff07e83a4120041), (10,0xcbe1c507f83f41d20cf05782a412208e), (28,0xcbe1c5067833015e0ac05582a412208e), (36,0x32f87141fe0fd07482bc156041), (42,0x7f83f41e20ee067833415e091), (47,0x32f871417409e04801c40d006102080f8070030), (49,0x32f87141fe0fd074833015e041), (66,0xcbe1c507f83f41740a804f02400d006102080f806e031), (90,0xff07e83c81e00e9072035019e0be05782a815008e), (152,0xff07903b81c80b705802bc11c084), (164,0x5001800ba05b02781200800308104060021), (165,0x32f87141740b604f02400e2068030810407c030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f84dc8027e058e009f81828027e0e8e009f82558027e0cd6009f81968027e003e009f80398027e04de009f82d98027e048e009f844b8027e00ee009f80c88027e0b3a009f817b8186a00ef0019003bc007c00ef032d003bc0de400ef00d1003bc10c400ef018d02db401ce137200738453801ce116a00738131801ce0712007381c2801ce039e05f68024c26e4009301570024c0fc4009303510024c148c009304bf0024c2274009303650024c1504009307290024c1544009300130024c0d740093010b0024c252c0093056b0024c0cf4009302c70024c0c14009307470024c1ff40093032d0024c007c009300170024c0114009308a70024c22d40093055d0024c081c0711004584dc8011604de004582d980116048e004582ae8011603260896800dc055c003703f1000dc1d7c00370541000dc144400370099000dc24a4003700e9000dc1c840037063d000dc051410e1001584858005609aa0015837d8005607f2001581a88005610620015826b800560a820015842f8005609da001580108005609ba00158394800560ebe0015823f80056069e0015815180056053e00158272800560e66001582708005612a6001581f88005602ba00158205800560a220015804c800560c7a001583d280056024a001580948005610e6096a8006c26e4001b03510006c1354001b04d70006c148c001b08590006c0084001b04df0006c12fc001b085f0006c2274001b08310006c1504001b04ed0006c1374001b091b0006c2184001b036b0006c1ca4001b075f0006c006c001b000d000ac0054008b00450024c1bec0093090b0024c09dc009302390024c08ac0093026f0024c012400e7047f0039c0a8c00e7029f0039c0a9c00e704810039c139400e704e10039c254c00e700e30039c0fc400e7015d0039c144400e700990039c18f400e700fd0039c041400e700630039c0bfc00e707470039c1ddc00e7085b0039c0cb400e705b30039c16c400e7018502fa4018e1372006381b28018e0a82006383948018e0a460063847d8018e0ad6006381718018e09ee006382128018e0b62006382e18018e065a04b48024c26e4009305230024c2274009302770024c12fc0093022b0024c09bc009302390024c0d94009305410024c1ca4009308950024c0b84009302430024c091c009304650024c225c009300490031c0bf400c702ad0031c15ac00c7092f0031c1a4c00c7047103324012613720049829180126113a0049813b80126097e004981158012604de0049844a80126048e0049844b80126048600498232801260926004982508012605c20049811c8012606ca004982a0801260e52004980248018e0ad6006380398018e08e2006382c58018e0cca006380e28018e038e0063849e8018e0b86006380c18018e0af60063822f815f2009309b90024c148c0093089d0024c09dc009304bf0024c08ac0093026f0024c2254009302470024c225c009302430024c1194009304930024c1284009302e10024c08e4009305410024c1ca4009303670024c0bec009302ff0024c13840093058b0024c1d1c009300490031c24f400c705c30031c060c00c7057b0031c117c00c7043302be401261372004983bb8012607e2004982a08012612a60049804c801260ebe00498288801260a460049819b8012603e2004980e380126139a0049833280126002e0049800e8012608e2004980c880126031a004984a580126073a0049819e81e0a008b09b90022c0034008b001b0022c1354008b04d70022c148c008b08590022c0084008b04df0022c12fc008b085f0022c2274008b04b10022c09cc008b00450024c2254009309b30024c12840093026f0024c012400c702fb0031c0bf40b1d004984dc8012605720049829180126097e004981b280126131e004984fa81192008b09b90022c0dac008b03690022c0d14008b08150022c0084008b04df0022c0034008b02730022c12c4008b001b0022c1354008b04d70022c148c008b08590022c12fc008b085f0022c2274008b04dd0022c246c008b08610022c1504008b07290022c120c008b04850022c1204008b026f0022c08ec008b023f0022c0934008b02490022c1194008b08970022c0114009302fd0024c18cc0093029d0024c23ec009303370024c13840093033d0024c012400c707470031c03cc00c7032d0031c25a400c701630031c104400c7082b030d401260dda0049830b8012603120049823581652008b09b90022c0dac008b04d50022c135c008b05230022c217c008b00210022c137c008b089d0022c0034008b02730022c006c008b08590022c12fc008b04830022c09bc008b02490022c0934008b023f0022c08ec008b024b0022c0da4008b03450022c2054008b04b10022c0054008b04dd0022c20c4008b091b0022c1504008b07290022c1d7c008b09530022c1444008b00490022c1384008b058d0022c0574008b08c10022c22a4008b05c30022c0cb4008b03370022c2134008b00450031c0bfc0e8d004984dc801260a82004984a9801260136004981398012606a20049829180126097e0049844e8012605f60049805c8012609460049846280126054a0049803780126132e0049819e801260c1a004983a3801260bea0049819d801260eee004980b080126122e0049833b80126065a004983be8012607420049801781de2002b09b9000ac0034002b001b000ac0d44002b04d5000ac135c002b0523000ac2164002b0021000ac137c002b04bf000ac217c002b089d000ac1374002b0831000ac2184002b036b000ac0da4002b075f000ac1504002b00150024c012400c70063003bc0d1400ef04b1003bc26cc00ef0273003bc015400ef0815003bc225400ef0953003bc163400ef00b5003bc120c00ef0485003bc144400ef009b003bc0bec00ef04a3003bc0cf400ef0211003bc22e400ef05c1003bc092c00ef023b003bc092400ef0337003bc01bc00ef060d003bc1d1c00ef033b003bc118400ef0161003bc19dc00ef063b003bc1c1c00ef00fd003bc24240971) (ReplayFast.packedGroup 4 0x1c613720071826a801c609ae0071848d801c6106200718010801c609ba007181a8801c60a8200718394801c6001a0071826c801c60df60071842f801c60ebe0071800a801c60ffe0071800d801c60eea007180ab801c607e200718291801c6112a007181b5801c6121600718115801c604620071811a801c610b20071826f801c6097e0071844e801c609d600718430801c606d2007181aa801c601120071805a801c60df2007184b5801c605ce00718121801c600e200b78439802de04de00b7808e802de024200b78190802de012a00b783bb802de0e8e00b78410802de060a00b78196802de0b3e00b7825a816aa016b09b9005ac03b4016b0089005ac023c016b0355005ac055c016b03f1005ac08ac016b0231005ac08e4016b0235005ac0fe4016b0351005ac148c016b04bf005ac2274016b03fb005ac1bdc016b0049005ac2144016b013b005ac050c016b0141005ac051c016b0551005ac004c016b035d005ac042c016b0407005ac027c016b097b005ac0c14016b0747005ac1ddc016b04ab005ac0254016b032d005ac007c016b032100224027e066e009f81638027e00ba009f819e81682009309b90024c0fec009306f70024c055c009303f10024c0fe4009305230024c12fc0093089d0024c0d840093012b0024c0ff400930049004fc0474013f0123004fc027c016b059f005ac16ac016b033d005ac0cdc00b9))
def a7 : List (Nat × Nat) := [(6,0xcbe1c507f83f41d2041), (10,0x197c38a0e907383300fa041), (13,0x1ac40fa07903881a00ce06402a013c09a041), (34,0x3b81d60de06b834019e0c6058028012e08e044021006c010), (36,0x1ac41fe0f107603ac1d20e406c03501a00cf063030011008403e81ec0f206702e016c0a8050027813408202c), (49,0x35885002000ff07e83d81dc0ea07203781a80d0066032c12208e0440200082038), (56,0xcbe1c507f83a419807903701b40a0041), (57,0x7d03b81d80eb067823c10804f01d00b003c010), (59,0x1b00d704f0240110087030810404201e), (79,0x14007f83d81e20ee07483781800b10400104078038)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f826a8043e09ae010f82a08043e0e52010f80068043e09b2010f81a88043e0042010f826f8043e09ba010f842c8043e1062010f842f8043e10c2010f81b58043e06d2010f81098043e0cde010f819b8043e127a010f80388043e06ea010f827e80dfa021703f90085c12ac021709c70085c030c021703e1002d401de137200778199801de09aa0077826b801de0a8200778394801de001a0077826c801de06a200778010801de09ba00778503801de0ebe00778418801de0a2200778049801de01d600778291801de10be0077844a801de1236007783bb801de06d6007781b4801de008a007781a2801de102a007781fc801de09be0077842c801de10c20077803b8042e0aa6010b836f8042e0a36010b81968042e003e010b805e8042e0426010b83378042e066e010b849e8042e070a010b80e680e1a017b00fb005ec0514017b06b9001f4024e0c7a009380a28179200ef09b9003bc008400ef04df003bc011400ef04d5003bc135c00ef0523003bc217c00ef0895003bc08f400ef0859003bc001c00ef0541003bc1ca400ef000d003bc136400ef0351003bc12fc00ef089d003bc137400ef0861003bc02f400ef0225003bc186c00ef026f003bc104400ef0273003bc01dc0127009300a7402f6137200bd844b802f60ce600bd80e8802f603ae00bd81e1802f6078200bd8337802f601d600bd80a281792009309b90024c13740093006d0024c137c009305230024c22540093023d0024c0cf4009305410024c1ca4009304d90024c1d1c009300ad0024c0fe4009304bf0024c0d940093089d0024c15ac009303670024c1e9c009309530024c0d24009303690024c0dac009300690024c12c40093075d0024c0ffc009304010024c04ac00930049005ec0d54017b00eb005ec2674017b00bd0085c0974021702250085c225c021706730085c0744021701d70085c108c021707010085c0e9c021703c90085c17c4021704d30085c00bc021707790085c13e4021704f10085c0cb4021700170085c246411a500bd84dc802f6047a00bd819e802f60c3600bd8137802f6064600bd8139802f6011a00bd805b802f6032200bd80c5802f6041600bd844b802f603a203a6805bc26e4016f08a1005bc133c016f0093005bc1db4016f067b005bc040c016f001f005bc0254016f091d00444024e005e0093801b80222011b00170046c12ac011b00bd025b40226070e008980e980e22009309b90024c08f4009303f90024c0cf4009306770024c1e9c009300690024c18f4009301030024c0414009301450024c02540093051b0024c144c0093032d0024c005c0093001f0024c0064009303e10024c1ea4009303370024c00bc009300330024c24f4009300490044c186c0113026f0044c26540113099d0044c01c401130a190044c074c0711007180c5801c6042203748024c26e40093046f0024c0894009308970024c012400e3059b0038c068400e3021101bf40126121e004981c2801260f6a03888022c26e4008b04d50022c135c008b05410022c1ca4008b000d0022c1364008b03f90022c0d44008b05230022c2164008b00210022c137c008b04bf0022c217c008b089d0022c246c008b04eb0022c1374008b08310022c2184008b036b0022c1d7c008b06fb0022c242c008b02350022c08c4008b022b0022c0054008b08950022c0114009304e10024c0aa4009302af0024c254c009305110024c001c009300990024c0564009300e90024c09bc0093063d0024c1274009302430024c091c009300fd0024c0414009301450024c26dc009304650024c1be4009308970024c0cf4009302cb0024c02bc0093061b0024c24b4009308050024c17940093018d0024c0644009307470024c0f84009303fd0024c21e40093066b0024c26940093003501cd4011613720045826a8011609ae004582a08011610be00458418801160ebe0045839480116001a0045826c80116002a004583ff801160a460045844a8011606d600458485801160456004581188011604720045811a801160df6004581fc8011606a20045842c8011600420045826f80116097e0045844e8011609ba0045848d8011610c2004581b48011606be004581f88011602ae0045800d801160eea0045805b8011600e20045802280126012600498202801260aa20049809180126028e00498428801261072004981b08012606aa004980768012600920089838780226010600898182802260e8e008984868193a010703650041c24bc0107068902b5401c613720071826a801c609ae0071848d801c6106200718010801c609ba007181a8801c60a8200718394801c6001a0071826c801c60df60071842f801c60ebe0071800a801c60ffe0071800d801c60eea007180ab801c607e2007181b5801c612160071811a801c607f200718291801c610b20071826f801c6097e0071844e801c606d200718503801c6011a007183a3801c6016a00718410801c6060a00718429801c6065a007182cf801c6067a005a8022c26e4008b04d50022c135c008b05230022c2164008b00210022c137c008b04bf0022c1504008b07290022c0034008b04d90022c1bec008b036b0022c242c008b02350022c08c4008b091b0022c20c4008b04dd0022c0d44008b085f0022c1d7c008b00150022c1ffc008b001b0022c1dd4008b00b70022c055c008b03f10022c2254008b022b0022c08e4008b089d0022c0d94008b08610022c01c4008b00b50022c0224008b08390022c050c008b01410022c051c008b05510022c21cc008b00130022c0d74008b010b0022c101c008b06f70022c1c84008b00830022c038c008b03050022c1d1c008b07770022c12ac008b001f0022c0254008b032d0022c0c84008900e382d58038e0922056a805bc0d2c016f00b1005bc1d1c016f0305030b402d602ae00b581f8802d6023a00b5809d802d610e600b5843881c82011302c70044c0cdc011301570044c0fc4011303f90044c0d440113009f0044c01740113035d0044c0cf4011308770044c0d840b3d) (ReplayFast.packedGroup 3 0x4d7003bc150400ef0953003bc001c00ef075f003bc20c400ef04dd003bc144400ef091b003bc1d1c00ef0777003bc0cf400ef0729003bc003400ef04d9003bc02b400ef03f9003bc281c00ef0523003bc12fc00ef0365003bc217c00ef089d003bc15ac00ef0367003bc1e9c00ef03fb003bc1bdc00ef036b003bc0da400ef0045003bc0d1400ef0815003bc12c400ef0351003bc218400ef0895003bc1ffc00ef0589003bc012400ef0093003bc0d5400ef099d003bc0ccc00ef010b003bc0cb400ef0017003bc007c00ef0019003bc01dc017b020b005ec0844017b010f005ec03f4017b0145005ec02f4022f0659008bc0f84022f005d008bc0cdc022f002f008bc24f40729010f84dc8043e0422))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7781b2801de106200778276801de09ba0077848d801de0ebe007781fd801de0dee00778165801de0ad600778496801de06ce00778158801de05be0077816e801de0e8e007784a9801de140e00778056801de0a220077803b802f608fe00bd81a7802f609ca00bd83aa802f602520092803bc26e400ef0859003bc008400ef04df003bc135400ef) (ReplayFast.packedGroup 1 0x7784dc801de09aa0077826b801de0a460077842c801de00420077826f801de097e0077842f801de113a007784db801de0a8200778394801de001a0077826c801de06a2))))
def a8 : List (Nat × Nat) := [(34,0xcbe1c507f83a4198041), (36,0x35887141fe0fc07d03d81e00e607203801b00d706a03341800bf054823810807b03701a00ce05e02d8140092041), (56,0xff06b82fc13e09704800b8030010), (59,0x32f87141fe0fa07c83a40b6041), (65,0x76b08003fc1f40f807703981bc0d6), (68,0x7582ac13c09001d00b803c010), (70,0x2000c205e02e014009e04101f007c034016), (73,0x8003e81e80e206e03601a00b8050), (90,0x35885040fa07903601a00a8041), (91,0x3ac1800ab04f024010007103701a00ce06102f01700a004f025011808203e01d008803c004), (113,0xed610007b03c41dc0eb06f034016007e), (133,0xc004001f40f406102f01700a0049022810407c020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x300aac135402ab04d700aac008402ab036b00aac218402ab085f00aac216402ab04df00aac148c02ab089d00aac150402ab072900aac003402ab04d900aac0da402ab004500aac0d1402ab081500aac12fc02ab09b700aac0cf402ab007700aac25ac02ab091b00aac137402ab077700aac053402ab03f900aac13ac02ab06f900aac056c02ab006b00aac281c02ab00a100aac04ac02ab00b300aac08ec02ab034b00aac178c02ab014100aac0c9c02ab035100aac20c402ab075f00aac17c402ab015300aac108402ab095300aac225c02ab051100aac001c02ab07a900aac18f402ab067700aac09bc02ab033700aac03ec02ab015100aac105402ab011700aac1b940241003f84dc800fe0006003f826a800fe09ae003f8010800fe06d6003f8430800fe10be003f842c800fe09be003f8291800fe113a003f82a0800fe0e52003f8006800fe09b2003f81b4800fe008a003f81a2800fe102a003f825f800fe136e003f819e800fe00ee003f84b5800fe1236003f826e800fe0eee003f80a6800fe07f2003f8275800fe0df2003f80ad800fe00d6003f8503800fe0142003f8095800fe0166003f811d800fe0696003f82f1800fe0282003f8193800fe1062003f83af800fe007e0155802b8055602a6015584a9805560a22067680a9c26dc02a7050300a9c0c0402a708d100a9c24bc02a7099d00a9c080402a701e1030e4015e1372005784308015e008a005780108015e09be0057842c8015e09aa0057826b8015e1236005782758015e00ee0057837c8015e0476005782918015e097e0057842f8015e0a82005783948015e001a0057826c8015e06d6005781b48015e068a0057840a8015e09ba005784b58015e00d6005783bb8015e140e005780508015e0256005781a58015e0bc6005782f88015e08420057844b8015e002e005781968015e00060057844e8015e136e0057819e8015e029a005781fc8015e02b6005780598015e0282005781938015e1062005780a88015e00ae0153802e8054e00ce0153807e8054e0dca015381098054e0242015383ba8054e02fa0153845680ea200af09b9002bc135400af04d7002bc148c00af085f002bc008400af04df002bc227400af0859002bc12fc00af06dd002bc005c00af032d002bc150400af0729002bc003400af04d9002bc056c00af04dd002bc281c00af0045002bc0fe400af0351002bc20c400af0861002bc1d7c00af0337002bc256400af0953002bc144400af0007002bc00bc00af0033002bc1e9400af026f002bc243c00af00bd002bc107400af0415002bc170400af0895002bc045c00af01cd01c2400fe1372003f800b800fe065a003f80ad800fe07f2003f826f800fe06d6003f81aa800fe04b2003f83a9800fe0276003f809c800fe00ba003f819b800fe122e003f84f9800fe06f2003f8090800fe0e5a003c8001c26e4000704d50001c135c000700210001c0dac000708610001c217c000708590001c137c000705230001c2274000705410001c1ca40007000d0001c1364000703690001c0114000703450001c2054000704bf0001c26dc0007033d0001c01dc0007096b0001c246c000704dd0001c1ddc0007014d0001c0fe4000704eb0001c1be40007015b0001c01ac00070a070001c02840007012b0001c02cc0007023b0001c0d2c000705e30001c0504000703270001c01a4000703510001c0ce4000703d90001c0f84000703eb0001c0fbc000703ed0001c000c007f0057001fc00fc02a7015100a9c17c402a7035500a9c1d4c02a7014500a9c129c02a7077500a9c0ad411a1015184dc80546002e0151821080546112e015180a88054e075e0153810381a1a02a3001700a8c0cb402a3017d00a8c27cc02a3055d00a8c1ef40705003f800b800fe065a003f80ad800fe07f2003f8010800fe09be003f826e800fe10b2003f8418800fe10be003f8430800fe06d6003f81b4800fe09aa003f826b800fe0a82003f829d800fe04e6003f84a9800fe13e6003f81bc800fe0242003f8109800fe0e5a003f807d800f2000709b90001c0c9c000707770001c0cf4000703510001c1d740007075b0001c148c000708570001c0304000700c50001c050c0007065f0001c196c0007031b0001c0d54000700bd0001c22540007099d0001c0ccc0007042b0001c08040007003f0001c225c000706870001c1c04000703190001c134c000706570001c1344000704f30001c0544000702730001c1ee4000700030260405460be20151836e8054602fa015180d4805460c46037680a6c056c029b03f900a6c007c029b072300a6c030c029b014300a6c016c029b04b900a6c0f84029b033700a6c00dc029b065b00a6c1dd4029b035500a6c14ec0a05014184dc80506064e0141826f8050604760141829180506113a014184db80506067a014181b580506116a014180d88050604160141810880506041e014180d38050603460141844b80506029a014180a080546003e01518391805460186015180608054600b6015181ec8054607d60151801e80eea029b09b900a6c09cc029b026f00a6c120c029b041500a6c2254029b096900a6c045c029b018500a6c0964029b078504ce4050606a20141826e805060702014181bf805060aba014183728050607d6014180338050601f60141802e805060cde014184bb80506055607748095c26e40257015b0095c148c025704df0095c2274025709b70095c0cf4025703f90095c0d44025703690095c1e9c0257064f0095c042c025700c30095c0314025701430095c0cb4025700170095c007c025700190095c197c025705e50095c19640257031b0095c0d54025703e10095c0174025703370095c02f4025708950095c2674025703330095c043c025701170095c0484025708b50095c082c025703770095c230c07010121800c80486003e0121800b80486065a012181c48048613e60121839680de2022f09b9008bc229c022f027302d94043e0aa606de805ec1d7c017b0541005ec0d3c017b029d005ec1d5412a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b7001fc0cf4007f0077001fc25ac007f091b001fc1374007f0777001fc0534007f03f9001fc13ac007f06f9001fc056c007f006b001fc281c007f00a1001fc04ac007f00b3001fc08ec007f034b001fc178c007f0141001fc0cb4007f0017001fc00fc025f012f00c1c05540307016300c1c1dd4030702b504684058e1372016381b58058e008a0163812c8058e09aa0163826b8058e0a82016383948058e001a0163826c8058e02b6016380108058e09ba016385038058e07f2016382918058e10b20163826f8058e097e0163842f8058e113a016384188058e0ebe016382888058e000e016383d48058e04de0163819b8058e0066016382418058e122e0163845780e1202ab09b900aac0cb402ab) (ReplayFast.packedGroup 2 0x12f80ad804be07f2012f842b804be0186005a801fc26e4007f0003001fc1354007f04d7001fc0084007f036b001fc2184007f085f001fc2164007f04df001fc148c007f089d001fc1504007f0729001fc0034007f04d9001fc0da4007f0045001fc0d14007f0815001fc12fc007f))))
def a9 : List (Nat × Nat) := [(1,0xcbe1c507f83e81f20e903d0184082039), (31,0x65f0e283fc1f40f907483400f406102080c8042018), (43,0x197c38a0ff07d03e41d80e906801e80e806102080a0042018), (94,0xd620f9074839c0fa06d), (135,0x1c50b082000fa07a02e00f807602a), (139,0x33c19a0b00500244110084), (144,0x6d833413c0900308104074021), (149,0xd621c507f83e81f20e907203781b60cd06002100fa07a03081780b8058028012408c041), (151,0x35883000fa06102f01500a004902080f8070020), (160,0x1ac438a0ff07d03e41d20e406f036c19a0c004f826c10808003d01840bc057024810407801c), (166,0xd620f907703901a80cf062830010807d03d01840bc057024810407c011), (168,0x1fe0cd05f827813608d04201840820360140084038010), (169,0x3fc1f40f907903c41dc0ec07483781a00cf066830013c09b), (170,0x65f0e283fc1f40f907603a41a007a0360184082021), (177,0x65f0e283fc1da0e9068032814009e03881b00c204101f00e003c010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f801f8015e00ae0095819680256003e0095800e802560182009584a980256000e009581378025609060095826480256082a0095820d80256112a009582c48025606320095820e8025606a60095822a80256012a00c9819b80326006600c9808b803260b2600c9822380326086600c982e880dca012b09b9004ac1354012b04d7004ac1504012b0729004ac0034012b04d9004ac056c012b036b004ac0da4012b0045004ac0d14012b0815004ac0fe4012b0021004ac1374012b0a07004ac1d7c012b0831004ac1444012b0677004ac25ac012b00a1004ac246c012b0777004ac01ac012b04df004ac2164012b04eb004ac1be4012b023b004ac01a4012b0351004ac148c012b04bf004ac0d94012b075d004ac1d6c012b0213004ac205c012b00fd004ac03ec012b0103004ac0414012b0657004ac0174012b064f004ac04b4012b04f3004ac0d2c012b05d9004ac178c012b0553004ac0c9c012b0543004ac0f54012b03d1004a40306014200c1811d803060a4600c1844e80306136e00c1819e8030606a200c181b2803060a8200c1839480306060200c1846880306055600c18497803060ad600c1846380306056a00c181ae8030605b200c1816b80306066e00c184ce8030603c200c18060803260c9e00c981a5803260bc600c982f880326040200c982158032603b6068e8060c030c018300c50060c1b1c0183005d0060c197c018303230060c0fac018303ed0060c0c6c018305b501d14015e13720057826a8015e09ae005782918015e10b2005780108015e09be0057825f8015e10be0057844e8015e136e0057848d8015e09d60057803b8015e0df2005781b58015e06d2005780228015e068a0057840a8015e12d6005780508015e007e005782a08015e0e52005780068015e09b2005780ad8015e09ba005785038015e0eee0057819e8015e10ae005780618015e09720057819b8015e00ae00c183ba803060a0600c1815a8234200af09b9002bc008400af04dd002bc281c00af036b002bc0da400af0045002bc0d1400af0815002bc01dc00af096b002bc01ac00af0351002bc028400af04d5002bc135c00af0541002bc1ca400af000d002bc136400af091b002bc1ddc00af015b002bc215c00af00c5002bc197c00af0523002bc216400af04df002bc12fc00af085f002bc227400af09b7002bc0cf400af00c3002bc12e400af012f002bc0fb400af00c9002bc030400af0105002bc0fe400af077d002bc13ac00af06f9002bc00fc00af0003002bc08ec00af070f002bc01a400af04b1002bc0d9400af0831002bc13b400af075f002bc1d7400af075b002bc144400af0007002bc00dc00af063d002bc09bc00af0355002bc102400af00bd002bc132400af04e5002bc0c6400af099d002bc195c00af0333002bc04b400af04f3002bc176400af0553002bc150c00af03cf002bc0f4c0129003f84dc800fe09aa003f826b800fe0a82003f8394800fe001a003f826c800fe02b6003f8010800fe09ba003f8503800fe1236003f83bb800fe008a003f826f800fe0476003f819e800fe06d2003f81b5800fe068a003f840a800fe00d2003f8291800fe10b2003f825f800fe1062003f842f800fe10c2003f83af800fe0a76003f8127800fe04a6003f8139800fe12a6003f82f1800fe0a22003f801f8015e10ae005780978015e029e005780648015e07d60057801b8015e005e005782ae8015e041a005781038015e041e005781c38015e1432005781ca8015e137608f4801fc1354007f04d7001fc1504007f0729001fc0034007f04d9001fc056c007f036b001fc0da4007f0045001fc0d14007f0815001fc0fe4007f0021001fc1374007f0a07001fc0cf4007f075f001fc20c4007f0511001fc19dc007f0351001fc007c007f0019001fc00fc00af0211002bc083c00af01a3002bc0dfc00af055d002bc19bc00af002f002bc0fac00af00fd002e400fe1372003f800c800fe003e003f800b800fe065a003f8430800fe0706003f84f9800fe0242003f81bc800fe0ef6003f82a9800fe034a003f822e800fe112e003f81c2800fe0f7a003f80198052a000709b90001c0dac000703690001c0114000703450001c2054000700770001c25ac000700a10001c1354000704d70001c1504000707290001c0034000704d90001c056c000700210001c137400070a070001c246c000707770001c01ac000704df0001c2164000704eb0001c1be40007023b0001c148c000704bf0001c217c0007089d0001c26dc0007033d0001c0fe4000703510001c21840007012b0001c0d2c000700b30001c178c000701410001c053400070003001fc04bc007f032d001fc005c007f003f002bc14ec00af0253002bc09cc00af0953002bc27cc00af0379002bc1dec00af072d002bc117400af005f002bc00cc0709003f84dc800fe09aa003f826b800fe0042003f848d800fe0a82003f8394800fe001a003f826c800fe06d6003f81b4800fe008a003f81a2800fe102a003f8291800fe10b2003f826f800fe097e003f842f800fe113a003f84db800fe067a003f826e800fe0eee003f8503800fe0006003f8097800fe002e003f8196800fe10c2003f803b800fe12d6003f80a6800fe07f2003f8275800fe0df2003f80ad800fe00d6003f8050800fe0256003f8059800fe0476003f81a5800fe0bc6003f80a0800fe007e005780aa8015e02c6005783ba8015e056a08d0801fc26e4007f04d5001fc135c007f0021001fc246c007f0541001fc1ca4007f000d001fc1364007f036b001fc0da4007f0045001fc0d14007f0815001fc148c007f0859001fc137c007f04bf001fc217c007f089d001fc26dc007f033d001fc1374007f0777001fc281c007f0003001fc04bc007f001d001fc00fc00af03db002bc218400af03f9002bc13ac00af0077002bc1be400af096b002bc056c00af006b002bc028400af012b002bc02cc00af023b002bc0d2c00af05e3002bc050400af04b1002bc0d5400af00bd002bc015c02a7015300c1c0cc40b11) (ReplayFast.packedGroup 4 0x12b09b9004ac000c012b0045004ac0034012b04d5004ac135c012b0523004ac2164012b0021004ac137c012b04bf004ac217c012b089d004ac1374012b0861004ac0dac012b0303004ac23ac012b0271004ac261c012b02f9004ac0814012b003f004ac1194012b0683004ac1314012b023d004ac127c012b0617004ac095c012b0293004ac015c012b0077004ac2264012b08a7004ac0994012b08b5004ac186c012b061d004ac063c0e29007784dc801de04de007782fd801de044a0896802bc06c40d09003f84dc800fe0006003f8022800fe09aa003f826b800fe0a46003f842c800fe0042003f826f800fe097e003f842f800fe113a003f82a0800fe05ce003f811d800fe112a003f8468800fe0906003f84a9800fe000e026e8001c26e4000700450001c1354000704d70001c148c000708590001c0084000704df0001c12fc0007085f0001c22740007091b0001c01dc0007070f0001c000c007f0747001fc0c0c007f0271001fc24b4007f074b001fc0b5c0c2d000384dc8000e00420003826e8000e06d6000381b48000e008a000381a28000e102a0003803b8000e12d6000380358000e09be0003842c8000e09aa0003826b8000e1236000382758000e0df20003811d8000e0e1e000382918000e097e0003842f8000e113a000384db8000e067a000382588000e0a82000383948000e001a0003826c8000e07f2000384308000e0eee000385038000e02b6000380508000e0006))
def a10 : List (Nat × Nat) := [(1,0x197c38a0ff07d03e41d2041), (31,0x32f87141fe0f9074836c1a0041), (43,0x1b40bf05d028413809b), (59,0x3b81bc0d7068033c1940aa04d0238118084), (74,0x197c38a0ff07c83a41c2041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b82d3800ae0646002b8227800ae0da6002b8086815720007036b0001c0da4000700450001c0d14000708150001c1354000704d70001c1504000707290001c0034000704d90001c0fe4000703510001c0084000704df0001c1374000708590001c20c40007085f0001c246c000708610001c1d7c000705230001c000c005703610015c0254005707470015c1ddc00570a070015c056c0057003f0015c14ec0057024f0015c094c005702730015c097c005709530015c14440057002b0029c0b9c00a7047d0029c225400a702a50029c02f400a700930029c1e9400a7063d0029c02cc00a703e10029c041400a708570029c0cb400a700170029c007c00a70053007dc0de401f709f3007dc10c40c3d005383f48014e067a005381088014e0c5e07a88015c26e4005704d50015c135c005705410015c1d7c005708310015c0084005704dd0015c0dac0057085f0015c2184005704df0015c21640057003f0015c14ec005709530015c14440057025f0015c0974005700450015c09cc005702530015c0944005707290015c0034005704d90015c0254005707470015c056c00570a070015c000c005703610015c0da4005703450015c2054005704b10015c0d44005705230015c12fc0057089d0015c246c005704eb0015c1194005706f90015c0b2c005700ad0015c024c005700bd0015c03ac005708950015c16240057049f0015c0ba4005700530015c00ac01f7032d007dc007c01f70019007dc007401f700bb007dc084401f7020f007dc157401f700c1007dc0dd401f70377007dc19bc01f7002f007dc03f40dad00c184dc80306031600c183958186a017709b9005dc0cac017708b7005dc232406d9002b826a800ae09ae002b82a0800ae0e52002b826c800ae02b6002b8010800ae09ba002b8503800ae1236002b83bb800ae09be002b81b4800ae0216002b803f800ae067a002b819b800ae005600bb801b802ee0d6600bb81c8802ee086605f88029c26e400a7085f0029c011400a704b10029c0dac00a708610029c008400a704df0029c216400a7003f0029c14ec00a704d50029c135c00a705410029c1ca400a7000d0029c136400a703510029c025400a707470029c056c00a709530029c137400a70a070029c1d7c00a708310029c144400a700030029c0d8400a7091b0029c13ac00a706f90029c02b400a700930029c02f400a705890029c115400a705230029c225400a702e90029c127c00a700eb0029c119400a702cb0029c097c00a7025d0029c09cc00a702530029c094400a7024f0029c096c00a707770029c0da400a703450029c205400a703f90029c12fc00a7089d0029c030400a708970029c17ec00a706850029c03ec00a708ed0029c1acc00a702dd0029c186c00a703230029c04ac00a708570029c042c00a709c70029c01fc00a700bb0029c014c025b08550096c0fa4025b002b0096c00dc025b018f0096c19c406e9012b8196804ae002e012b800f804ae13e6012b81c2804ae08ba077a807dc26e401f7015b007dc0d8401f7033d007dc0bd401f7010b007dc0cb401f7001f007dc27cc01f7054d007dc1cac0bd500c184dc8030608ca00c180ad80306081a00c1827a80306018200fb819e803ee021600fb8196803ee002e00fb800f803ee003200fb81c2803ee0fba03788060c26e4018302cb0060c056c018308ed0060c1acc018302dd0060c186c0183018d0060c064c018300d10060c21540215003f826a800fe09ae003f82a0800fe0e52003f8006800fe09b2003f804a800fe0e8e003f80ad800fe0042003f826e800fe140e003f8001800fe06c2003f8022800fe06a2003f842c800fe1236003f8275800fe09be003f8418800fe10be003f83af800fe0a46003f801f803060df200c1805680306018200fb811e803ee112a00fb8468803ee017a00fb84a9803ee0a2200928060c26e4018300c1007dc135401f704d7007dc150401f70729007dc003401f704d9007dc025401f70747007dc216401f7091b007dc13ac01f7003f007dc1be401f700ad007dc148c01f70465007dc056c01f70021007dc137401f70a07007dc1ddc01f70003007dc0d8401f7036b007dc0da401f70045007dc0d1401f70815007dc12c401f70351007dc137c01f704bf007dc217c01f7089d007dc20c401f70861007dc1d7c01f7026f007dc120c01f7046f007dc089401f70895007dc225c01f70491007dc127c01f700fb0095c23b4025708750095c0b7c025709530095c1624025705110095c1acc025700930095c03ac025701030095c04ac025b017b0096c05d4025b01790096c1c24025b098b0096c242400fd012b84dc804ae10be012b8022804ae0962012b826a804ae09ae012b8291804ae0042012b826f804ae113a012b842c804ae097e012b8137804ae0906012b82c4804ae0a82012b84a9804ae08ca012b8112804ae0e8e012b8006804ae10c2012b82f8804ae00ee012b827c804ae035a012b80d7804ae0356012b82b0804ae1152012b8064804ae00fe012b819b804ae0b02098a8081c1714020704210081c0684020704f902f8403ee137200fb8112803ee112e00fb8237803ee059600fb80ad803ee06c200fb819e803ee05ea00fb8085803ee065a00fb807d8040e0192010382cd8040e0842010380d08040e09f205f0807dc119c01f70457007dc158401f7044b02f540326137200c9819680326112e00c980688032602ea00c984b4803261152054a8060c26e4018304d50060c135c018305410060c1ca40183000d0060c1364018300950060c1d1c018308590060c246c018304eb0060c00fc018306f90060c02b4018305230060c1194018302cb0060c056c018300210060c137401830a070060c1ddc018300030060c0114018304df0060c12fc0183085f0060c2274018308610060c2264018308a70060c22d4018300070060c1dd4018303010060c2344018302ab0060c231c018308750060c0ba4018303370060c0cf40183061d0060c19ec018305650060c11440183082f0060c007c13e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x157004ac0fc4012b036b004ac0da4012b0045004ac0d14012b0815004ac12c4012b03f9004ac0d44012b0523004ac2164012b0021004ac137c012b04bf004ac1374012b091b004ac2184012b0349004ac118c012b096b004ac2534012b006b004ac21cc012b011d004ac048c012b011f004ac014c012b0747004ac1754012b0777004ac281c012b0947004ac2094012b0979004ac00ac012b083d004ac197c012b032d004ac22d4012b00bb004ac0c6c012b033d004ac0844012b020f004ac0174012b055d004ac0434012b06d3004ac0c8c012b059b004ac068c012b036d004ac25dc012b045302da4014e1372005380228014e00420053826f8014e0476005382318014e0006005382588014e09aa0053826b8014e0a460053842c8014e097e005381388014e05120053801f8014e060a005382a48014e0c2e005380cf8175a007f09b9001fc000c007f0045001fc12c4007f04d5001fc135c007f0523001fc2164007f0021001fc137c007f04bf001fc217c007f089d001fc1504007f0953001fc163c007f0007001fc120c04dd002b826a800ae09ae002b82a0800ae0e52002b8270800ae02ae002b81f8800ae0692002b84b5800ae10e6002b808f800ae0246002b8010800ae09ba002b8035800ae10b2002b8231800ae129a002b848d800ae069a002b83bb800ae140e002b84a3800ae12f2002b82ea800ae107a002b832f800ae065a002b800b800ae13e6002b81bc800ae0636002b8218800ae0b6e) (ReplayFast.packedGroup 1 0x12b09b9004ac1354012b04d7004ac1504012b0729004ac0034012b04d9004ac000c012b04e1004ac102c012b))))
def a11 : List (Nat × Nat) := [(1,0xcbe1c507f83e41d2041), (21,0x32f87141f00db064027812007d0340184092041), (31,0x32f87141fe0f00748340194041), (41,0x197c38a0ff07483841b6041), (74,0x197c38a0ff074836c120041), (93,0xf206f035019e0be050027c12008e0420070030010), (96,0xf907b03c81bc0da06b831813e099), (100,0x68033c19a0c804f026011c0860420184082021), (129,0x1f80ec07003781b40d406803341940be04f825811c08b), (149,0xdc04f027412008c0308104058021)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd84b580036001a002781968009e109e002784de8009e025e002780618009e0286002781ae8009e067a0027802c8009e11e60027819b8009e06c20027847f8009e06aa065a8012c0294004b0a070012c1354004b04d70012c246c004b07770012c03ec004b00ad0012c253c004b064f0012c04a4004b01430375400361372000d80108003609ba000d826a8003609ae000d83a380036140e000d848d800360eee000d82a0800360e52000d8270800360816000d80ab8003607f2000d81b18003607e2000d81b58003606d2000d81a280036102a000d8001800360a46000d842c8003609be000d825f8003610be000d844e8003610c2000d81a48003612d6000d800680096109e002584de80096025e00258061800960286002581ae80096067a0025802c8009611e60025819b8009606c20025847f8009606aa065a8006c26e4001b03490006c25ac001b00210006c137c001b023b0006c1354001b04d70006c1504001b07290006c1384001b036b0006c0da4001b03450006c2054001b07470006c0294001b01570006c0fe4001b03f10006c217c001b08610006c2164001b053b0006c01a4001b04b10006c000c001b05230006c12fc001b089d0006c1374001b08310006c1d7c001b075d0006c1d6c001b00170006c0064001b000d0012c0364004b094f0012c033c004b07ff0012c0094004f08a70013c22b4004f026f0013c256c004f07070013c089c004f08a30013c225c004f01750013c25a4004f08e10013c152c004f03370013c07bc004f00290013c13bc004f03b10013c2424004f03b30013c139c004f0027001fc2324007f0507001fc1434007f033d03d5400a6051e00298218800a6034a061e8012c26e4004b07470012c0064004b001f0012c005c004b05410012c1ca4004b04e10012c055c004b03f90012c0fc4004b075f0012c1d24004b04cd0012c0094005303210014c2264005308b50014c0e1c005301210014c0de4005307b90014c1edc005305070014c010c00530029001fc1a64007f07ab001fc00b40e11002584dc800960e8e0025800f800960e92002582668009600320025800b800960476002581a4800960a82002583948009609c2002580ab8009607e20025829d800960a460025825f80096113a002581378009609120025811380096112e0025801f80096027600258416800961292002581a5800960aba00258012801160056004580738011606f2004583db801160d320384801fc26e4007f001d001fc0064007f001f001fc005c007f023b001fc055c007f03f9001fc0d8c007f03f1001fc14ec007f04bf001fc2274007f003f0022c0cdc008b005d0022c0cf4008b05a10022c02ec008b08f30022c0b14008b03790022c11d4008b017902f8400fe1372003f800f800fe002e003f811d800fe02ae003f81f8800fe097e003f844e800fe11fe003f81aa800fe04aa003f815e800fe004a003f80a3800fe0fae003f82ae800fe0262003f8015800fe0242003f81c2800fe070e003f8016800fe008605188015c069c12e9002582058009602ae002581fc800960cb60025836c8009606c20025809080096034e05e28006c26e4001b001d0006c0064001b001f0006c005c001b00210006c1374001b036b0006c0da4001b03450006c2054001b03490006c25ac001b006b0006c137c001b023b0006c1354001b04d70006c1504001b07290006c1384001b00a50006c281c001b091b0006c1ddc001b040b0006c055c001b03f90006c0fc4001b085f0006c2184001b08590006c14ec001b00690006c12c4001b00030006c148c001b04bf0006c2274001b06490006c0474001b01230006c0464001b011f0006c193c001b065f0006c0d2c001b031b0006c0034004b002b0012c22d4004b00bb0012c09bc004b033d0012c0174004b03370012c2334004b08ff0012c0bd4004b02b50012c178c004b08950012c069c004b0227044b400361372000d8453800360d62000d808b80036115a000d84b480036066e000d80f780036063e000d80ba8003602fa000d802e80036112e000d819e800360632000d836e800360b3a000d846b800360756000d81d480036075a000d829380036004a000d81eb81932000709b90001c1354000704d70001c148c000708590001c0084000704df0001c12fc0007085f0001c2274000704dd0001c246c000708610001c0dac000703690001c1504000707290001c0d440007000d0001c1364000700450001c0d14000704b10001c205400070003001fc1384007f03f1001fc055c007f040b001fc027c007f023b001fc014c007f0095001fc1d1c007f08a7001fc09cc007f0777001fc09bc007f003f0096c0024025b04830096c0cb4025b08ad02c34027e1372009f826a8027e09ae009f82a08027e0e52009f80068027e09b2009f80018027e09c2009f80ab8027e07e2009f81b58027e06d2009f80228027e068a009f840a8027e0962009f81a88027e0a46009f842c8027e0042009f826f8027e097e009f842f8027e113a009f84188027e09da009f848d8027e09d6009f826e8027e0ebe009f82328027e0df2009f807d8027e0e8e009f81388027e013e012d809680506065a014180a98050612a6014180a0805560a220155847b821c202a7015700a9c0fc402a703f900a9c0c1402a7061700a9c0d2c02a7025500a9c16ac02a7054500a9c0cdc02a7058700a9c016402a7047f00a9c04ec02a704e500a9c04a40dd5009f82a08027e0e52009f82708027e0816009f80ab8027e07e2009f81fc8027e06a2009f81a38027e08d2009f83248027e023a009f80a38027e10e2009f81aa8027e0282009f81828027e013e05aa80a0c1d7c0283054100a0c254c0283058f00a0c0d3c0ea9012d84dc804b60042012d826f804b6008a012d8138804b609aa012d826b804b60a46012d842c804b6097e012d81b5804b60e2e012d82d6804b60492012d8182800fa01f7040b007dc246c01f704d5007dc135c01f70777007dc281c01f700a5007dc02b401f70649007dc048c0c9d) (ReplayFast.packedGroup 4 0x3d81af800f607f2003d81ac800f600d2003d8258800f61062003d848d800f60e8e003d84cd800f610de003d83bb800f6140e003d8050800f6029a003d82e9800f6088a003d8220800f60896003d81ad800f6064a003d8310800f60cb6003d809d800f60286003d8099800f60272003d809e800f60972003d802e800f612f2003d8196800f6002e003d81ec800f607ba003d81f5800f607da003d801f800f60636003d832f800f60cc2003d806e800f60226003d806d800f601be003d8353800f60d92003d8351800f60796003d8329800f60d56003d8325800f6007a03b8801fc26e4007f0969001fc1744007f055d001fc065406f10027817e8199a001b09b90006c1354001b04d70006c1504001b07290006c1384001b03f10006c0dac001b085f0006c2184001b00210006c137c001b08590006c14ec001b04b10006c000c001b05230006c12fc001b091b0006c0fe4001b01570006c0034004f07c30013c0c14004f03550013c0954004f08cd0013c1524004f06170013c0cdc004f032d0013c067c004f00590013c175c004f013b0013c21c40e1d000d84dc8003609aa000d826b800360a82000d83948003609c2000d82058003602ae000d81fc8003606c6000d81f88003606d6000d81b480036068a000d840a800360006000d82918003610b2000d80108003609be000d825f8003610be000d844e800361236000d82758003609ba000d8430800360e8e000d83bb80036140e000d8012800360df2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d842c800f6097e003d81b2800f60a82003d8394800f609b2003d8006800f60602003d8430800f60a76003d82df800f6056a003d844a800f60592003d82b5800f611da003d8102800f60d06003d81a4800f612d6003d8035800f608c6003d834e800f606c2003d81a7800f604aa003d812c800f606aa003d8463800f6066e003d819e800f60d7a) (ReplayFast.packedGroup 1 0xf61372003d8010800f609ba003d81b5800f606d2003d81a2800f6102a003d826f800f609aa003d826b800f60a46003d842f800f6113a003d8001800f6004e))))
def a12 : List (Nat × Nat) := [(1,0x65f0e283fc1d2041), (6,0x32f87141fe0f807883340fa041), (18,0x197c38a08003e81e40c205b0278124078038), (19,0x3fc1fa0f107703a019e0cd), (20,0x36c19a0a004e826411808b), (21,0x3781b60b7050027c11c08b), (30,0x32f87141fe0f10700334100041), (125,0x197c38a08003e81e40d006102d813c092038)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9813980366113a00d981268036604ae00d980ba8036604de00d9830b80366112e00d9826280366044e00d9817382252019f09b90067c1354019f04d70067c148c019f085f0067c0084019f04df0067c2274019f08590067c12fc019f08ed0067c0834019f033d0067c1504019f000d0067c254c019f00070067c2184019f00cf006cc119401b3006f006cc1a0c01b3023d04af4033e137200cf842c8033e004200cf826f8033e09aa00cf826b8033e0a8200cf80068033e12a600cf80038033e0a4600cf825f8033e10be00cf844e8033e10c200cf83948033e05c600cf811d8033e051200cf81738033e09b200cf81378033e0be200cf844a8033e029e00cf82468033e044e00cf82ba8033e066e00cf82e08033e03960896804fc26e4013f089d004fc24b4013f02c9004fc0b2c013f0895004fc1194013f0833004fc1b04013f04c9004fc10340d0d009584dc80256065a00958139802560a460095844e80256097e00958476802560136009582a0802560ebe009582888025606ca00958394802560e8e009583048025600a6009583bb8025602c2009580be802560ad6009581648025605960095844a802560ffe00958232802560dee0095812080256019a00958147802560142009582f8802560ca2009581aa80256020a063c8035c26e400d7032d0035c008400d704df0035c09cc00d704d50035c135c00d705230035c217c00d7089d0035c216400d704bf0035c23b400d7033d0035c0dac00d703690035c0d1400d708150035c137400d705410035c003400d709530035c026c00d700070035c246c00d707290035c231400d704570035c1d3c00d7016f0035c06dc00d704d90035c1d1c00d701590035c053c00d707770035c0cdc00d700330035c04bc00d705c30035c0f7c00d703eb0035c0c7c00d7017f0035c1f9c076d005984dc8016600420059826f8016604e60059826a8016609ae005982918016610be0059844e8016610b20059825f8016611da005982a080166001a005984a980166000e005982588016600060059826e801661062005984308016606d6005981b4801660e52005984c3801660e8e005980b08016600b2006b817c801ae00a6006b8462801ae08ae006b826c801ae0bce006b82f6801ae07f2006b81ad8011200b309b9002cc09cc00b30523002cc227400b304bf002cc23b400b30365002cc150400b30729002cc15ac00b302c9002cc0b2c00b30895002cc119400b30241002cc09bc00b304c9002cc107400b30415002cc045c00b30969002cc078400b3025904d74014e05f20053802980166087600598220801660bde005984378016608c6005982338016604de005981258016604920059811e801660c1a06828029c179c00a705ed0029c174c00a704a30029c118c00a704670029c1a0c00a7023d0137400f61372003d8010800f609be003d8139800f609aa003d826b800f60a46003d842f800f6113a003d842c800f6097e003d8476800f6067a003d81b5800f606d2003d81a2800f6102a003d826e800f60a82003d8006800f612a6003d804d800f6000e003d8258800f60006003d8418800f61236003d8430800f60e52003d83ae800f60c3a003d82b2800f603fe003d8350800f608a2003d8497800f609b2003d82f3800f60bda003d81fc800f602b2003d8222800f60896003d821c800f606b6003d801f800f6130e003d83a3800f6008a003d801e8014e0ba60053800b8014e00320053800e8014e0192005382318014e11420053829b8014e081a0053827a81d32008b09b90022c0d84008b04d50022c135c008b075f0022c1504008b05230022c1cac008b08b30022c0b9c008b03370022c2254008b02130022c0d3c008b0145047e400fe1372003f8001800fe09aa003f826b800fe0a46003f842f800fe0042003f826f800fe113a003f842c800fe097e003f8476800fe03fe003f8228800fe0bda003f821c800fe0a82003f8006800fe12a6003f8394800fe0d42003f826c800fe02b2003f82f3800fe125e003f82b2800fe067a003f81b5800fe06d2003f81a2800fe102a003f826e800fe0136003f8003800fe0962003f848d800fe065a003f80a7800fe066e003f801e800fe0e56003f80cd800fe0332003f811d800fe0f0e003f84ae800fe0eca026e801ec26e4007b0361001ec148c007b04bf001ec00f4007f0747001fc174c007f0777001fc042c007f00ad0387400f61372003d8228800f6113a003d8262800f604f6003d811d800f605ce003d8137800f6112a003d8246800f6044e003d8298807ea001b09b90006c000c001b04d50006c135c001b05230006c2164001b00210006c137c001b04bf0006c217c001b089d0006c0d94001b08610006c0dac001b05410006c1ca4001b053b0006c009c001b04d90006c0034007b0301001ec23b4007b0a09001ec231c007b05bf001ec1af4007b0337001ec0964007b0255001ec0ad4007b0895001ec0b24007b056b001ec0814007b069d001ec00f4007f015b001fc1d1c007f0987001fc1c74007f003f0022c17b4008b04450022c112c008b06e10022c010c008b05a50022c229c008b08db0022c09bc008b068d0022c089c008b05fb044b4010e13720043845a8010e0422004381378010e0d1a004381138010e0bf60896801fc0c04007f0455001fc1144007f04c7001fc00fc008706790021c08440b49003d84dc800f60006003d81b5800f610be003d8430800f60042003d826f800f610b2003d829d800f609aa003d826b800f60a46003d844e800f60a82003d8394800f6004e003d826c800f6001a003d8180800f60b7e003d815a800f6097e003d81b2800f6112a003d8164800f60ad6003d8476800f6040a003d834e800f606c2003d812a800f604b2003d81aa800f6118e003d819b800f6067a003d81fc800f6007a004384c38010e0e3a004381968010e09720043809d8010e0cb6004381ad8010e0bda0043822a8010e08a2004382638010e007e0043833c8010e042205a4801fc26e4007f07ed001fc236c0c39) (ReplayFast.packedGroup 3 0x5980018016606ca005981b5801660e5200598196801660362005980d98016600a6005982b58016605920059816580166112a0059823280166048200598440801660bc6005981378016600fe0059812b8016609920059819b80166082a05c2801ec26e4007b0021001ec137c007b0273001ec1354007b04d7001ec148c007b085f001ec2274007b0859001ec12fc007b08ed001ec1504007b000d001ec254c007b0007001ec0dac007b0369001ec0d14007b0815001ec12c4007b0003001ec1374007b0831001ec246c007b0861001ec1ca4007b003d002cc083400b300590035c0cb400d7006b004ac0254013f062d004fc027c019f00d90067c033c01b70159006dc136401b702e30037403661372))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8950035c119400d702410035c09bc00d704c90035c1b7400d704150035c166c00d709690035c11dc00d702590035c05fc1311005984dc8016609aa0059826b801660a460059801e801660fda005983a38016600420059826f8016604e60059842f80166113a0059842c80166097e00598476801660a82005980068016612a600598003801660962) (ReplayFast.packedGroup 0 0x35c26e400d702110035c09cc00d704bf0035c227400d702c90035c0b2c00d7))))
def a13 : List (Nat × Nat) := [(6,0xcbe1c507f83c419a041), (30,0xcbe1c508003fc1f20cd05d0278122041), (31,0x32f87142000ff07c834019a0b7057028413c041), (33,0x3fc1dc0ea07383781a00cf06502fc1740ac04f8268118084), (34,0x65f07f83ec1f20e406c834019a0c5050026412208e04001f40e8071032013c08a03c), (41,0x2000ff07d83e41dc0e807003781a80d006783341900c505f82e813008e), (44,0xcbe1c508003fc1f20cd05d0284122041), (53,0xff07c83dc1e40e406a033c19a0c806282fc1740a004f824411c084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59844a801660ffe00598232801660dee005980668016600da005980508016600a60059800b80166003e0059800c8016600b2006184c98018608ae006183838018600c200678033802060646008182e880206088e00818302802060c020081819780206066e008183ef8084a00cf04d50033c135c00cf05410033c1d7c00cf05110033c1b4400cf07f50033c084c00cf032f0033c0cdc0c05006184dc801860636006180b380186102e0061844b80186066e00618019801860e120061821981f1a00b309b9002cc1d1c00b3001f002cc1d2400b3001d002cc006400b30523002cc174c00b3003f002cc16a400b30445002cc112c00b309f3002cc1ebc0de90053826a8014e09ae005382a08014e0e520053826c8014e1236005380108014e09ba005383bb8014e01360053826f8014e025e0053803f8014e07d60053801b81572007f0339001fc1154007f012f001fc1c1c10d9000f84dc8003e0a46000f844e8003e097e000f84768003e0a82000f83948003e118a000f8007800fe0592003f8165800fe112a003f8232800fe0572098e8007c128c001f069b0007c0d94001f056b0007c17b4001f00530007c10ec001f024f0007c09440c19000b84dc8002e007a000b826a8002e09ae000b82918002e10be000b80108002e09be000b844e8002e10b2000b825f8002e11da000b82a08002e001a000b84a98002e000e000b81b58002e06d2000b81a28002e102a000b82588002e0006000b83948002e065a000b802c8002e0016000f81b08003e05f2000f8007800fe069e003f801f8018600c20067826c8019e118a006781718019e00ce008180378020604a200528030c0cb400c3033d0030c008400c304dd0030c026c00c304d50030c135c00c305410030c1d7c00c308310030c144400c303690030c0fe400c301590030c203400c307550030c019400c300370030c157400c303eb0030c267c00c300610040c03f40103013b0040c18f40103065b0040c01f401030081004ac0d6c012b0569004ac17bc012b05ed004ac1154012b019d01b84019e13720067844e8019e097e006784768019e05f2006782518019e118a006781718019e0bda006780378019e08760067830a8019e052a060c8032c0564029d003f84dc800fe09aa003f826b800fe0a46003f842f800fe0042003f826f800fe113a003f842c800fe097e003f8476800fe0016003f817c800fe065a003f801e800fe067a003f82a0800fe001a003f84a9800fe0006003f81b5800fe0e52003f8350800fe08a2003f8107800fe041a003f826c800fe0bda003f801f8019602b2006580a780196088a006582248019604a20065812980196066e006582bf8262a001f09b90007c1354001f04d70007c148c001f085f0007c0084001f04df0007c2274001f08590007c12fc001f08ed0007c002c001f02f90007c0cb4001f00590007c00f4001f033d0007c1504001f000d0007c254c001f00070007c0dac001f03690007c0d14001f08150007c12c4001f00030007c246c001f08610007c1ca4001f08950007c0b84001f04910007c0b9c001f04d90007c0564001f014f0007c0cdc001f000f0032c114400cb01310032c278400cb072b02f34003e1372000f82a08003e12a6000f80198003e006e000f80ac8003e07f2000f82758003e0df2000f826f8003e0a46000f844a8003e047a000f81968003e113a000f825f8003e11da000f819e8003e09ba000f804d8003e06d6000f80358003e0aba000f81088003e07d6000f84cf8003e00ce000f80618003e001e00658032802560e8e009583bb8215a00cb09b90032c119400cb04bf0032c09c400cb07250032c131400cb095f0032c095c0c2d000f81c98003e070a000f8007824da001709b90005c0cb4001700590005c00f4001704d50005c135c001705230005c217c001700210005c137c0017089d0005c2164001704bf0005c23b4001703650005c246c001705410005c1ca40017092f0005c15ac0017035d0005c0b24001702cb0005c2254001704650005c1bdc0017000b0032c136400cb02b904c74002e09aa000b826b8002e0a82000b80068002e12a6000b81b58002e06d2000b81a28002e102a000b842f8002e1062000b83af8002e0ffe000b80668002e0a46000b844a8002e065a000b819e8002e0042000b826e8002e0136000b82888002e0006000b826f8002e113a000b81fc8002e02b2000b80a78002e006e000b80198002e0aba000b81f58002e133e000b80328002e01fa000b831e8002e06aa000b84ce8002e00d6000b81088002e039a000b81c28002e0726000b800581f6a00d703370035c262c00d709850035c10cc00d7045504044016613720059801e8016609aa0059826b801660a460059842f8016600420059826f80166113a0059842c80166097e0059847680166067a005982a080166001a005984a98016606ca0059839480166040a0059834d801660412005982b58016609b2005981648016602b2005980a780166112a005983df8262a007b09b9001ec1354007b04d7001ec148c007b085f001ec0084007b04df001ec2274007b0859001ec12fc007b08ed001ec0cf4007b0541001ec0034007b0953001ec001c007b04b1001ec0d94007b036b001ec1ca4007b0273001ec00f400b30205002cc1a6c00b3056b002cc136400b302c9002cc0b2c00b30159002cc225400b30465002cc090400b3026f002cc132400b30415002cc011400b305b1002cc170c00b3032d002cc0cdc029d004581208011604b20045812b80116133a004581008178a007b09b9001ec0084007b04df001ec09cc007b04d5001ec135c007b0523001ec217c007b089d001ec2164007b04bf001ec23b4007b0541001ec0034007b0953001ec001c007b04b1001ec000c007b0365001ec1374007b0831001ec2184007b036b001ec0da4007b0729001ec00f4008b07ed0022c1d1c008b01610022c0164008b006b0022c15ac008b00530022c2314008b04570022c1364008b05e70022c17b4008b03f90022c0d6c0089) (ReplayFast.packedGroup 3 0x4450030c112c00c3035b0030c0b9c00c306f70030c247c00c308950030c053400c3034f0030c23f400c301450030c050c00c302130030c156c00c309790030c0cdc00c3002f0030c0df400c3037b0030c268406fd005984dc8016609aa0059826b801660a82005980068016612a6005980108016609be005982918016610b20059800580166130e005983a38016602c2005981b58016606d2005981a280166102a0059842f80166113a0059825f8016611da0059819e8016609ba0059804d801660ebe00598418801660a22005983948016600060059825880166000e005980078016609b2005981fc801660cee0059848d801660eee0059801e8016610c2005981ae80166059a00598164801660596))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9530030c002c00c309870030c1d1c00c301610030c0dac00c303690030c0d1400c308150030c0cf400c304dd0030c026c00c3075f0030c20c400c305110030c000c00c304b10030c001c00c3000f0030c136400c303f90030c19dc00c3091b0030c1ddc00c3003d0030c218400c304570030c179c00c305ed0030c0d1c00c3072b0030c0a0400c3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5230030c217c00c300210030c137c00c3089d0030c216400c304bf0030c23b400c303650030c150400c307290030c016400c3056b0030c081400c303610030c003400c3) (ReplayFast.packedGroup 0 0x30c26e400c304d50030c135c00c3))))))
def a14 : List (Nat × Nat) := [(5,0x32f87142000ff07c8334142041), (7,0xd6210007f83f41f20e807203801a80cf066832018a08e), (30,0x32f87142000ff07c8334122041), (31,0x1ac41f20c005c826012007d03081780a8050024810407c028), (34,0x3e81dc0eb06f036c19e0cd06282fc17608d), (41,0x197c38a0fc05b02400e2061024810407c020), (44,0x32f87142000ff07c83dc19a041), (48,0x32f87142000ff07c8334132041), (50,0x32f87140fa07102080f8060020), (53,0xf907803a01cc0b60570240082031)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35f002cc0cdc00b30953002cc033400b30367002cc148c00b300590033c1bdc00cf04c90033c1d2c00cf09210033c105400cf011d0033c267c00cf07170033c045c00cf05d70033c18bc00cf098b0033c114c00cf043303004016613720059817a80166067a005982a0801660e520059817f8016609b2005981fc8016607e2005981b38016608ce0059811280166112e005980118016600b20067838b8019e0be2006784cf8019e06aa00b4802cc26e400b30897002cc008c00b30337002cc095400b30299002cc267400b308e1002cc07441315003f84dc800fe066e003f825f800fe0bc2003f8173800fe0922003f8174800fe093e003f8232800fe0a5a003f8237800fe044a003f844b800fe0046003f82f8800fe0e6a003f803b800fe0532003f82ce81a12004709b90011c05d4004708ab04c54003e1372000f81b38003e09ba000f82a08003e12a6000f804d8003e0ebe000f82888003e06d2000f81b58003e00d2000f82588003e068a000f82918003e09be000f844e8003e0e52000f81ae8003e05aa000f817b8003e05e6000f82708003e01a6000f80078008e067e0023812e8008e04c2002382368008e0912002382648008e08ca0023837b8008e129a002383448008e112a002383ff8008e0632002382068008e083a002384908008e0fe6002382b28008e06a60023808a8008e024a0023808f8008e13f6002382ad8008e0c760023831e8008e0cbe0023819b8008e006e002380178008e06aa0023825d8008e0d52002380778008e0046003f8331800fe0cae003f81b1800fe07f2003f8192800fe0c26003f82eb800fe0d82003f83a5800fe064e003f838b800fe0be2003f8196800fe063e003f80d4800fe0dce003f84a1800fe11e2037e8007c26e4001f05410007c1ca4001f04e10007c034c001f035d0007c026c001f075f0007c1444001f05230007c12fc001f089d0007c003c007f0895001fc1ffc007f023d001fc01b4007f026f001fc09c4007f0273001fc1d1c007f0777001fc0294007f05cf001fc1fcc007f0125001fc048c007f032f001fc1db4007f066f001fc213c007f083d001fc26b4007f0337001fc0cb4007f0017001fc0074007f00bb001fc12ec070d000f84dc8003e0a82000f83948003e09c2000f80698003e06ba000f804d8003e0a46000f825f8003e05a2000f82328003e129a000f81a48003e0476000f82e78003e04de000f80928003e0246000f81388003e04e6000f831d8003e0e8e000f819b8003e006e000f80178003e0eee000f84a38003e135a000f84088003e065a000f800b8003e003a000f805d80e1a001709b90005c0dac001703690005c0d14001708150005c0084001704dd0005c1354001704d70005c15040017000d0005c254c0017009b0005c2164001704df0005c001c0017075f0005c20c4001705110005c12c4001700030005c148c001704bf0005c217c0017089d0005c0d94001704ed0005c246c001708610005c1ca40017000b0007c1384001f00d30007c0574001f000f001fc1364007f08fb001fc0cf4007f003f002cc1d1c00b30777002cc029400b300a9002cc016400cf04650033c0b8c00cf023b0033c0a3400cf056b0033c020c00cf056d0033c122400cf02510137401660a82005984a98016602ba005981b2801660a46005984fa8016600b2006781ae8019e05a20067817c8019e0b9e0067844a8019e02460067815c8019e0c9e006781a5815b200b30541002cc254c00b30033002cc00bc00b30035002cc00dc00b30337002cc148c00b3089d002cc0d9400b30729002cc1d7c00b3056b002cc0b9400b302e1002cc225400b308bb002cc016400cf026f0033c093c00cf02730033c018400cf045f0033c189c00cf04490424401861316006180dd80e2a00b309b9002cc08fc00b30897002cc070400b301bd002cc025c0789003f84dc800fe0a46003f825f800fe113a003f847d800fe067a003f82a0800fe12a6003f8394800fe09c2003f80ae800fe06ca003f83af800fe04e2003f8371800fe0522003f801e800fe068e003f8233800fe08d2003f8265800fe04de003f82b5800fe065a003f811f800fe047a003f8172800fe112e003f844a800fe1176003f80e1800fe0382003f830e800fe012e003f80da800fe1316003f8413818ea001f09b90007c1354001f04d70007c1504001f000d0007c254c001f07290007c002c001f04e10007c0574001f03f10007c2164001f00210007c137c001f00070007c0dac001f03690007c0d14001f08150007c12c4001f05230007c12fc001f085f0007c2274001f03650007c1374001f03630007c003c007f0747001fc09c4007f003d001fc118c007f003f002cc119c00b30469002cc09bc00b3056b002cc168400b3023d002cc08140d05003f8138800fe07f2003f81f8800fe06ca003f83c7800fe0c2e003f81a5800fe0492003f8137800fe08da003f82b5800fe0b42003f81b0800fe067a003f84cf800fe027606ea801ec26e4007b0271001ec1194007b074b001ec1abc007b0617001ec067c0bad000f826a8003e09ae000f82a08003e0e52000f82708003e0816000f80698003e0136000f83af8003e1062000f82888003e10be000f82768003e10b2000f848d8003e09d6000f83ec8003e01f6000f80928003e0e1e000f837c8003e0c7a000f80708003e0eaa000f82728003e069e000f81738020a001709b90005c0dac001703690005c0d14001708150005c0084001704dd0005c1354001704d70005c15040017000d0005c254c0017009b0005c2164001704df0005c001c0017075f0005c20c4001705110005c12c4001700030005c148c001704bf0005c217c0017089d0005c0d940017091b0005c1ca4001708ed0005c0cf40017003d0005c002c001f09870007c1d1c001f07770007c0584001f000f001fc1364007f03f9001fc19dc007f0059001fc15ac007f0361001fc0184007f003f0033c179c00cf05ed0033c0d1c00cf05d30033c0d6c00cf070f0033c02b400cf064f0033c050c0cb1) (ReplayFast.packedGroup 3 0x59820a801660b86005982328016602fa0059834382202007f09b9001fc0fc4007f0367001fc1504007f0953001fc12c4007f036b001fc0da4007f0729001fc148c007f02ff001fc1364007f03f9001fc00fc00b3033d002cc0bd400b300590033c084400cf02090033c083400cf00670034c1c3c00d302250034c19cc00d305f70034c0d5400d308f704384019e1372006780198019e006e0067819b8019e0962006782918019e08ca0067837b8019e0992006783608019e1242006782068019e083a0067820a8019e064e006783438019e0236006782978019e095e006783928019e0aba0067849b80e4a00b309b9002cc0cf400b30541002cc1ca400b302ff002cc136400b303f9002cc0fc400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5984a980166000e0059800580166001e005981af80166113a005983af8016609ba005982888016604ba0059813080166112a005983ff80166007e005983098016605da005984a580166067a005984d9801660e8e0059801b80166066e0059806680166097e005981088016604120059810680166039a005983398016603aa0059808880166044a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x59842c8016600420059826f8016609aa0059826b801660a460059843080166123600598418801660006005981b58016606d2005981a280166102a00598006801660a82) (ReplayFast.packedGroup 0 0x5984dc8016610be))))))
def a15 : List (Nat × Nat) := [(5,0xcbe1c508003fc19a041), (7,0x6b10e284041fe0f707803a01c80d4066830011c0840320150092041), (17,0x78033415c08d0458218082031), (30,0x2000f807903841bc0d606a033c19a0c8), (31,0xd621c508083fc1ec0f007703ac1d00e607083501a00cf066832818e08e04201e40dc06702a0124082031), (44,0xcbe1c507f839819a0c705781e4082031), (48,0x1e00e7056029c12004101880b0050010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b844e8012e0e52004b81078012e089a004b80258019e0e8e006780548019e00ce04e08040c26e4010304d50040c135c010305410040c0034010309530040c0dac010303690040c0d14010308150040c0084010304dd0040c026c010300cd0040c002c010303670040c1d7c010308310040c14440103063b0040c03f40103033d0040c12e40103032d0040c0494010300f50040c12c4010305230040c2164010304df0040c12fc0103085f0040c2274010307290040c0204012b055d004ac083c012b0207004ac012c012b0747004ac017c012b0017004ac0fb40705008181f5802060dae0081802e8020607c6008181f28020607f2008183b7802060ace0081826c80206071e0081834d8138200d309b90034c16cc00d3093d0034c22cc00d3041502a54019e003e0067800b8019e065a006780248019e083a0067820a8019e0c060067808b80e0a0093032d0024c1324009300c90024c119c009305610024c112c0bd1004584dc8011609aa0045826b801160a82004580068011612a6004581b58011606d2004581a280116102a004580108011609ba0045804d8011610be00458418801160ebe004583ff80116019a004580058011606ce0045828880116007e0045831d80116028a004580928011601fa0045826f8011604ba004584308011612360045842c8011600060045800380116001e0045829180116097e0045844e801160e52004582f08011605da0045826c80116008a004981818012609c20049806a8012607e200498196824aa008b09b90022c2184008b00210022c137c008b04d50022c135c008b05230022c2164008b085f0022c2254008b089d0022c12fc008b091b0022c20c4008b00030022c0dac008b03690022c0d14008b08150022c0034008b05410022c254c008b00070022c002c008b000f0022c1784008b02e70022c1194008b02250022c225c008b046f0022c119c008b07290022c0bb4008b04d90022c0fe4008b04eb0022c1be4008b04910022c0d84008b04dd0022c026c008b075f0022c1ffc008b00cd0022c0d9c008b05110022c00fc008b063b0022c0514008b02610022c0974008b04b10022c1d1c008b06130022c040c008b007f0022c02b4008b00c90022c1964008b04570022c0d6c0bd1003f84dc800fe09aa003f826b800fe0a46003f842f800fe112a003f8010800fe09be003f826e800fe04c2003f812e800fe0016003f842c800fe0a82003f8006800fe12a6003f8003800fe097e003f844e800fe10c2003f8394800fe066e003f801f8011609c20045817d8011606060045802280126136e004981738012609220049817480126093e00498232801260a5a0049823780126044a0049844b801260046004980818012600ee004982f8801260d0a004980d7801260356004982c08012611c2098a8022c26e4008b04d50022c135c008b091b0022c0084008b04dd0022c002c008b05410022c1ca4008b003f0022c1384008b03030022c1d1c008b07770022c0bec008b04d90022c0034008b09530022c00cc008b00370022c0cdc008b036b0022c0da4008b03450022c2054008b085f0022c20c4008b075f0022c1ffc008b00cd0022c148c008b08950022c137c008b02610022c2184008b08590022c000c008b00070022c003c008b03670022c026c008b05110022c12c4008b089d0022c0cf4008b02f50022c0114009302110024c08240093020d0024c019c009304c90024c19cc0093070f0024c119c009305f70024c02b4009303550024c20d40093004900494019e1372006780108019e09be0067826e8019e04c20067812e8019e10b20067826a8019e09ae006782a08019e001a006784a98019e000e006781b58019e06d2006781a28019e102a006782918019e097e0067842f8019e113a006782068019e044a0067820e8019e082a006782328019e0b82006780e68019e0e120067802c8019e0b86006780be8019e04ae006783438178a00b30053002cc005c0f71004584dc80116066e0045829180116112a0045826e8011609be0045812e801160a82004584a98011609620045825f80116113a004581b58011600b2004582328011609920045820680116083a0045820a8011600ce004584ce80116008a00698034802060b8600818035802060c5e0081822880206086605928034c0cdc00d3017f0034c077400d305ff031740116066e004584c5801160d1e004580228170a00cf03370033c096400cf08af0033c170c1315005984dc80166067a0059826e801660e8e005983bb801660a82005983948016609b2005981fc8016612a60059801980166005e0059801a80166019a0059829180166112a0059826f8016604c20059812e8016601360059844e8016606d600598231801660e1e0059823380166044a0059805680166112e005983d38016600460059802c8019e0bee006781aa8019e115e006780498019e009203c4802cc26e400b30337002cc125400b301d1002cc17c400b3098b002cc0e9400b304f9002cc06dc122d003f84dc800fe09aa003f826b800fe0a82003f8006800fe12a6003f8019800fe005e003f819b800fe10be003f8418800fe0ebe003f83ff800fe0a46003f844a800fe0042003f826f800fe09ba003f8130800fe04ba003f8430800fe1236003f842c800fe0006003f81b5800fe06d2003f81a2800fe102a003f8003800fe0016003f8007800fe06ce003f804d800fe0a22003f8258800fe097e003f844e800fe0eba003f81af800fe007e005983a3801660c26005983bb8016605da005984d9801660572005984a580166067a0059802c8019e0e0600678033801a6044a0069844b801a60046006980e8801a603ae006982f8801a61316006981e4801a609e2006981a5801a6122e006982e1801a607e600698452801a60f4e006980b7814e200cf09b90033c029400cf002f0033c00dc00cf05230033c119400cf06f70033c132400cf08810033c223c00cf09210033c103400cf02010033c048c00cf068f0033c26b400cf017f0033c060406fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b81b38012e0a22004b831d8012e01fa004b80228012e067a004b825c8012e065a004b80348012e0e52004b80928012e00ce004b80408012e0096055c8033c0d9c00cf03eb0033c017400cf03e50033c0fe400cf05670033c136400cf02fb02704012e1372004b81988012e06d6004b84308012e10be004b842c8012e0042004b826f8012e0962004b826a8012e09ae004b82a08012e001a004b84a98012e000e004b826e8012e04ba004b801f8012e06d2004b81a28012e102a004b804d8012e1062004b83af8012e0ffe004b80668012e0016004b81b38012e0a22004b831d8012e01fa004b80228012e067a004b825c8012e065a004b80348012e1236004b80018012e001e004b82918012e097e) (ReplayFast.packedGroup 2 0x12e06d6004b84308012e10be004b842c8012e0042004b826f8012e0962004b826a8012e09ae004b82a08012e001a004b84a98012e000e004b826e8012e04ba004b801f8012e06d2004b81a28012e102a004b804d8012e1062004b83af8012e0ffe004b80668012e0016))))
def a16 : List (Nat × Nat) := [(31,0x32f87141fe0e6066831c082031), (34,0x32f87141fe0e6066831c17c041), (36,0xf907b03a01cc0d006783341900c705c027811c0860420184082021), (37,0xcbe1c507f839819a0c705802b8082010), (44,0x65f2e907141f80b604f02400e2061024810407c010), (51,0x3b585e028010107f83000e206702080f806e030), (52,0xe406a034019e0cd064031c18a0b0050024411c084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b0011c1d7c004705110011c12c4004705230011c12fc0047089d0011c1ca40047033f0011c0974004702610011c00fc0047047f0011c0d3c004702230011c1234004702270011c1194004706f70011c225c0047004b0011c1784004703610011c0bb4004704750011c0bac0047047d0011c1364004703f90011c1d54004700810011c1384004703030011c1d1c004707770011c0284004700950011c035c004700490011c0414004701430011c1e24004707530011c0cdc004703e10011c12ec00470023004bc17c4012f05fb004bc15d4012f01df004bc025c013f062f004fc11540a11009782918025e09be0097844e8025e091a0097825d8025e09ba009783bb8025e044e0097812e8025e0962009781b58025e00d2009782e18025e065a009780b78025e025e009782a58025e0f3a08548024c26e4009308970024c1944009309ad0024c0cb4009300170024c166400930049004bc0324012f0175004bc00a4012f08a901d44025613720095844b802560c7a0095807f80256020a0095832f802560ca20095818d80256065a009582cc802560092009580ba825a2010300d30040c102c0f49004b84dc8012e10c2004b80108012e09be004b801f8012e044e004b844b8012e1236004b826a8012e09ae004b842c8012e0446004b837b8012e0a46004b82328012e091a004b81a78012e09ba004b812e8012e0016004b81b38012e06d6004b81b48012e068a004b840a8012e0a82004b80068012e12a6004b804d8012e000e004b83af8012e1062004b82888012e097e004b842f8012e113a004b83948012e067a004b817a8012e0096008182708020607e200818069802060102009583a38025605fe0095826c802560eaa0095843980256024a063c8040c034c010303670040c0d34010300a90040c184c010303370040c00bc010308810040c10ac010301a70040c1084010301a50040c17040103088f0040c1c0c010302bf0040c13440103098b0040c24240a09004b84dc8012e067a004b84308012e0042004b826f8012e007e004b81138012e112e004b826a8012e09ae004b82918012e10b2004b81118012e08ca004b82468012e069e004b826e8012e04ba004b848d8012e10be004b84188012e0006004b81b58012e06d2004b81a28012e102a004b80068012e0a82004b84a98012e000e004b80058012e001e004b81b38012e0136004b83af8012e0a22004b82588012e0e52004b817d8012e0606004b826c8012e0e8e004b81fc8012e0eaa004b83bb8012e0cee004b80258020602ea008180408025600fe0095809780256066e0095819c8025600d2009582e18025602de009582e9802560a9600958259817a2010309b90040c225c010301750040c0cf40103032d0040c0064010300690040c25a4010308a90040c0cdc0103054b0040c1c1c010307a90040c00a4010303eb0040c24240103020f01da4012e1372004b801f8012e069e004b826a8012e09ae004b82a08012e001a004b84a98012e0ebe004b83948012e0016004b817d8012e09b2004b83aa8012e07f2004b81818012e0e8e004b817a8012e067a004b84308012e0042004b826f8012e044e004b844b8012e0a46004b842c8012e0446004b82328012e09ba004b81308012e04ba004b81b38012e06d6004b81b48012e068a004b840a8012e0136004b80038012e1062004b82888012e0962004b825f8012e00960081802980206008a0081800f802060032008180248020607d60081810880206034e008183d4802060bc60081801780206051e037e8025c26e4009704d50025c135c0097000b0025c0c0c009707470025c0bec009705230025c2164009700210025c137c0097003f0025c088c009704650025c089c009704dd0025c0974009705410025c0034009709530025c001c009704b10025c21840097020f0025c0834009704510025c01240097007f0025c0cdc0097062f0025c262c0097043302844012613720049844b80126065a0049800b80126003e0049800c801260192004981bc8012602f200288022c1574008b001f0029400fe0042003f826f800fe09ba003f8130800fe04ba003f826a800fe09ae003f8430800fe1236003f842f800fe1062003f842c800fe0006003f81b5800fe06d2003f81a2800fe102a003f8006800fe0a82003f84a9800fe000e003f8005800fe001e003f81b3800fe0136003f83af800fe0a22003f8258800fe0e52003f8291800fe0ffe003f8066800fe007e0045831d8011601fa0045809280116008a0049819e8012605ea0049825c8012600ce00498040801260e8e004980548012609c20049817d8012609b2004981fc8012600ba0049833b801260672004980258012604220049810480126041a004980248052a009709b90025c0084009700450025c0cf4009704d50025c135c009705410025c0034009709530025c0dac009703690025c0d14009708150025c13740097009b0025c217c009708310025c1d7c009707ff0025c03340097000b0025c0d9c009705110025c00fc0097063b0025c03f4009707290025c0204009707470025c02a4009704e10025c0bec009704d90025c0fe40097005d0025c0f84009703390025c19dc009704b90025c007c009701250025c019c0097032d0025c0bd4009701450025c148c009708950025c137c009702610025c0974009708610025c246c009708590025c000c009700070025c003c009704b10025c22740097004b004ac0254012f0049004bc082c012f020f004bc025c013f0897004fc1324013f0175004fc1c3c013f08a9004fc1f54078d009782068025e082a009782d88025e04b2009780bf8025e0d1e099c8024c26e4009300190024c007c0093032d0024c12fc00930049004bc0894012f0415004bc1194012f05b1004bc095c012f015102f140256003a0095800c80256003e0095800b80256065a00958303802560aba009581078025606de009581bc802560f7a00488040c0d9c010302ff0040c0c0c010304d90040c1384010303f90040c0fc400b9) (ReplayFast.packedGroup 3 0x659003ec0cdc00fb0037003ec0d6c00fb052d003ec0dd400fb045702f44012e0136004b83278012e020a004b80628012e0c76004b83378012e0cbe004b819b8012e006e004b818d8012e0a5a004b80358012e0722004b84c28012e08a208408024c1d7c009305410024c01f4009300cd0024c193c009307550024c050c0bc9003f811d800fe047a003f837c800fe09ca003f8056800fe01c2003f8049800fe0bca003f803e800fe0286064e8011c26e4004704d50011c135c004700210011c21840047091b0011c217c004708310011c2164004700030011c0dac004703690011c0d14004708150011c0034004704df0011c1504004709530011c001c0047000b0011c003c004703670011c13740047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4981b0801260a82004984a9801260136004983af801260a46004980248012e0126004b80708012e0eaa004b80758012e09ca004b81a78012e00da004b824f8012e0096007d81a3801f6014e007d803e8025610ae0095819680256002e0095800f8025600320095805d8025602560378803ec0fe400fb0105003ec050c00fb063b003ec19bc00fb) (ReplayFast.packedGroup 0 0x1260eee))))
def a17 : List (Nat × Nat) := [(17,0xcbe1c507f833418e041), (31,0x3ab1cb4db60cf066832c10007d03d01c40dc06102f0140092045), (34,0x197c38a0fc05b02400e2061024810407c036), (36,0x1cb4d620fb07c83d81e00ee07403781b80d406782f812008e046021010007d03701840b8054027812408a041), (64,0x10007d03d01e40e206e036014009203c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd84188003606d2000d83af800360a22000d804c8003601d2000d80ac80036094a000d807e80036024a000d80a280036001a000f83a38003e04ea000f80078008e067a002380328008e065a01268007c26e4001f05410007c1ca4001f04d90007c0564001f00e90007c0d64001f03f90007c148c001f04bf0007c2274001f08eb0007c1384001f03f10007c2144001f092b0007c0d84001f032d0007c07f40b3d000d80ac8003601d2000d81fc800360162000d83f2800360f96000d841c8003607c2000d81b08003609c2000d83d480036067a09b68005c26e4001700030005c1354001704d70005c148c001708590005c0084001704df0005c12fc0017085f0005c2274001708310005c1504001704ed0005c246c001704eb0005c1374001708610005c0dac001703690005c1ca40017075f0005c0d14001708150005c0034001709530005c1444001700070005c026c0017000b0007c0d9c001f000f0011c008c008300410022c252c008b033d0022c0124008b07470022c1ddc008b004b0022c093c008b02530022c09cc008b00950022c1364008b03f90022c0164008b02130022c0194008b00fd0022c03dc008b00170022c007c008b00190022c0174008b03dd0022c0fac008b0045004bc083c012f020d004bc081c012f0379004bc0e24012f0387004bc1d5c0255005984dc8016600160059801080166001a0059826a8016609ae0059826f8016610b20059848d8016609d600598418801660a820059842f8016609da0059829180166113a0059825f8016606d6005981b480166068a0059840a8016612a6005983af8016609ba0059828880166000e0059804d8016600460059802480166012a005983098016610c20059800180166001e005980208016612960059819e801660e8e005983bb801660096005981398016604a60059812880166066e0059801b80166005e0059802c8025e012e009f84c28027e08aa009f82198027e1092009f835b8027e0bf2009f82c88027e08ba009f844b8027e03a2009f80368027e06fe009f800c8014a012f09b9004bc1354012f04d7004bc1504012f000d004bc254c012f0033004bc00dc012f0095004bc0084012f04df004bc0da4012f036b004bc2184012f085f004bc2164012f091b004bc13ac012f0831004bc13b4012f0523004bc12fc012f0003004bc0d14012f0815004bc1d7c012f04dd004bc1444012f0007004bc026c012f000b004bc003c012f0023004bc0104012f094b004bc0cf4012f089d004bc0124012f0747004bc1ddc012f004b004bc09cc012f0253004bc093c012f0211004bc0834012f0053004bc005c012f0019004bc04ac06f1005984dc8016609aa0059826b801660a82005980068016612a60059801980166006e0059804a8016600420059826f8016606d2005981b58016610c20059842f8016610b20059848d8016609d6005984188016609da0059829180166097e0059800180166068a0059840a801660ebe0059826e801660a22005980038016601360059800580166001e00598011801660082005984a580166067a0059844e801660092005983a3801660eee005980258016604e6005984c5801660e120059810880166041a0058804ac26e4012b0021004ac137c012b04d5004ac135c012b0369004ac0dac012b0861004ac217c012b0859004ac246c012b04eb004ac20c4012b0541004ac13b4012b0523004ac12fc012b0003004ac0d14012b0815004ac0034012b075f004ac1374012b0953004ac1444012b0007004ac026c012b000b004ac003c012b0023004ac0104012b094b004ac0cf4012b089d004ac0124012b0747004ac1ddc012b004b004ac09cc012b0253004ac0944012b024f004ac0d9c012b0729004ac0bec012b04e1004ac034c012b00a9004ac0cdc012b0037004ac01f4012b098b004ac0844012b0209004ac08340221007d822f801f60afe007d82248177a009709b90025c148c0097089d0025c1504009709530025c0124009707470025c0d9c009707290025c1d7c0097026f0025c08fc0097024d0025c08f4009708970025c2254009708bb0025c0704009704130025c06f40097003f0025c1364009702fb0025c1384009700d30025c02a4009703370025c170c1309003f811e800fe09ca003f811d800fe0df2003f8094800fa009303670024c1504009307290024c1d7c009302ff0024c0c0c009302710024c1364009304e10024c09bc009303f90024c08ec0093023d0024c1be4009304e50024c04a4009300e1004040106137200418011801060016004181b38010606d6004181b480106068a0041840a8010600420041826e8010609aa0041826b801060a82004180068010612a60041804d8010610b20041826f80106000e004183af80106106200418288801060a460041825f8010610be0041844e8010609da004183948010606c2004181768010609b2004181fc801060082004983a3801260606004981388012609c2004981378012601020049811e8012601c204e48020c26e4008304d50020c135c008305410020c1ca40083000b0020c0bb4008304d90020c0fe4008302f50020c0d84008300230020c0084008308610020c246c0083085f0020c20c4008308590020c000c0083036b0020c0da4008303450020c20540083000d0020c137c008309530020c001c0083000f0020c0d9c008304dd0020c026c0083075f0020c1444008305230020c12fc0083089d0020c13b4008304eb0020c0d34008307770020c184c0083003f0020c09bc0083024f0020c094c008302730020c0124008300ad0020c02cc008306f90020c25ac008302e70020c0bac0083047d0020c0284008304e50020c22ec008300e10020c012c0083007f0020c1944008303370020c00dc008300350020c050c008307530020c0f840083012f0020c01b4008308550020c1574008308bd0020c0104071d006d844a801b6037e006d828b826120097032d0025c005c0097001f0025c0074009700bb0025c0dbc009703790025c10c40c3d) (ReplayFast.packedGroup 3 0x4580a1801161072004582898011609c2004581f080116136e0045819e80172008309b90020c148c008304bf0020c2274008305410020c1ca4008307c30020c0c14008309c90020c1af4008304630020c160c008304bd0020c090c008302e70020c1254008300830020c0a0c008307430020c185c008305790020c11dc0083000f0020c19e4008300230020c155c0083026f0020c05b4008308b5038a4008e1372002381328008e0442002382fd8225a001f09b90007c2264001f08b90007c17ec001f0221044b400361372000d826a8003609ae000d82a0800360e52000d826c800360016000d8485800360df6000d82918003610b2000d80108003609be000d825f8003610be000d844e8003609ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b80768012e09ca004b81c28012e0722004b82fb8012e009a004b82838012e066606368024c056c009300b10024c12ac0093066b0024c006406f1004581fc801160186) (ReplayFast.packedGroup 0 0x4b805f8012e0a82004b82768012e0e52004b83af8012e008a004b81aa8012e01ca))))
def a18 : List (Nat × Nat) := [(5,0x65f0e283fc19a041), (6,0x197c38a0ff07e01c4082030), (7,0x7903901bc0d006783281920af0550268118084), (17,0xcf065032418e0aa04d023010804f), (31,0x1d58e5a6db067833419608003e81c40dc06102f0140092045), (32,0x6b107f83f01e20e807203841a80d006783301920c0048021009e030), (34,0x76b0b083fc1f40ee06f030010007d0360170082030), (36,0xb0027813809003e81840bc0500278134082010), (37,0x1ac42c20ff07d03b81c80de065030015c0ac04f024010007d032017009e04d02080c002000e), (54,0xf207803a81c80b70538240082031), (62,0x3f41f40ec06e02c015a08c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4981b0801260ffa0049819e826da0083053b038d4000613720001826a8000609ae000182a0800060e520001826c8000600160001837d80006128a00018485800060006000182918000610b2000180108000609be0001825f8000610be0001844e8000609ba00018418800061236000184308000606d6000181b480006001a000183ba800060a7600018020800060e8e000183bb80006140e000180588000602b60001800080126003e004983fd801260cf6004981f880126067a0049827080126060208ec8000c26e4000305410000c1ca4000304d90000c14ec000300410000c1d1c0003015b0000c02c4000307770000c0fe4000305230000c12fc0003089d0000c13b4000300490000c0ca4000300010025c0c7c0097004b0026c0c04009b08ed0026c27fc009b06bd0026c0cf4009b009b0026c15dc009b067b0026c0174009b041f0026c005c009b07950026c025c0709004b818f8012e0652004b80ad8012e0162004b83bb8012e0a76004b81fc8012e0a46004b844e8012e0a82004b83948012e0ebe004b82708012e07e2004b82058012e0ff6004b80238012e06aa004b83b48012e01ca004b80768012e0b7e004b82728012e00b2004b80268012e06c2004b8025801ce0c9e00738091801ce0cba0073820181922009709b90025c0074009700170025c0cb4009705410025c1ca4009704e10025c102c0097015b0025c148c009704bf0025c0d1c009700a30025c2434009706f70025c1f540097021d0025c01cc009705bb0025c012c012b026f004ac0344012b0247004ac05a4112d005984dc80166065a005981f8801660a460059809d8016602860059802e801660c9e0059819e80166068e005980518016614020059845b801660dee005983848016601a20059810e8016602ee005982dd8016602d208968023c1504008f07290023c1384008f015b0023c02c4008f08390023c050c008f013f0023c27bc0c89000184dc800060a82000183948000609b200018020800060e8e000180ad800060162000183bb8000607f20001829180006113a0001804a800060136000183fd80006065a0001800b8000600020047844c8011e116a004781c38011e01a2004782188011e013e004782708011e10720047809d8011e02860047802e8011e0c9e00478023801660146005982ae801660dee005982278208a000309b90000c0104000307470000c1ddc000305410000c1ca4000304d90000c02c4000305230000c2274000300950000c026c000307fb0000c005c0003032d0000c0ca40003015b0000c12fc0003075d0000c1d6c000300970000c0164000300d10000c2284000304310000c133c000304e90000c027c000304e10000c20e4000301430000c04fc0003064f0000c27bc000300a30000c2434000306450000c1bdc000303490000c00040143021d0050c1724014304e30050c09bc0143042d030f4027e0602009f81438027e08ae009f82f38027e0b4e009f82af8027e059a009f81658027e02d20680804dc056c013703f9004dc0ce4013703e1004dc0fac013703f1004dc144c0137055d004dc138401370143004dc0b3401370301004dc193c0137034702f34025e1372009782918025e097e0097844e8025e0a82009783948025e012e009b81f58026e07e2009b82ae8026e09c2009b81078026e060208ec804bc26e4012f015b004bc02c4012f03f9004bc148c012f04bf004bc1504012f0729004bc1fec012f032d004bc0074012f00bb004bc0cf4012f0211004bc0174012f00c3004bc04ec012f064f004bc20e4012f0513004bc0d1c012f04e1004bc0d6c012f0301004bc1b0c0cf1009584dc802560652009582a0802560e520095826c802560e8e009580588025606aa00958076802560b7e009581808025609c2009581f8802560ff60095819680256003a0095802c80256116a004a802cc005c00b3032d002cc034400b30385002cc04ac00b30431002cc117400b3097d02e44012e1372004b82a08012e0e52004b82708012e0816004b81f88012e02b6004b81fc8012e0a46004b825f8012e0176004b81058012e041e004b819e8012e05ee004b82ae8012e00ba004b808e8012e0276004b84168012e1292004b83e98012e068e004b83ea8012e0dee004b81bb8012e043a004b80c58186a009309b90024c1504009307290024c13640093053b0024c0104009307470024c056c009300b10024c0fe4009305230024c12fc0093089d0024c13b40093075f0024c171c0093004b0024c012400b30143002cc013400b30361002cc011400b30355002cc039400b30059004ac1394012b0261004ac0874012b0221004ac17dc012b0465004ac225c012b042b02f1401261372004980ad8012601620049829180126097e004983af801260eb6004982a08012609560049843c801260092009581968025600320095805d8025604160095810880256041e0095838580256067a009581c08025606fe009582ae8025609d2009582838025607d6009582868244200b309b9002cc148c00b304bf002cc09bc00b30541002cc1ca400b3075f002cc0d5400b30769002cc039400b300ed002cc16fc00b305bd002cc0d3c00b304e5002cc0c0400b30243002cc091c00b304e1002cc119400b30897002cc0fc400b307fb002cc0cb400b30017002cc006400b3001d002cc0df400b30379002cc0db400b301eb002cc07cc00b300bb002cc083c00b3018b002cc05a400b3069302ca4012e1372004b82a08012e0e52004b826c8012e0e8e004b80ad8012e0162004b829d8012e07f2004b82918012e097e004b844e8012e09da004b83af8012e0642004b844c8012e116a004b81318012e0092004b80618012e0286004b80268012e06c2004b80228012e0096005981aa8016601ca0059835e8016609ca00598180801660bee00598270801660852005980e78016607e2005983438016600ba005982f180166067a0059842a8016608ca00598169823ca009b05410026c1ca4009b08510026c1794009b04e10026c0c0413fd) (ReplayFast.packedGroup 3 0xa250024c193c0093050f0024c1ffc009300a30024c2434009303530024c1bdc009303490024c0b44009305a10024c15ac009302050341400761372001d80108007609ba001d85038007609aa001d826b800761236001d83bb80076066e001d8005800761216001d837d800760006001d82918007610b2001d826f80076097e001d842f80076113a001d84308007606d6001d82a0800760082001d84a980076000e001d801b80076006a001d8017800760066001d802480076065a001d800c80076003a004d8025801360176004d810880136130a004d84c58013606ea004d822a8013602da08408025c005c009700d10025c0e14009703830025c10cc0e6d004981fc801260f260049833a8012607c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d845d801360252004d819a80136065e004d80fc801360d96004d832a801360aba004d8008801360fc206ac8024c1504009307290024c1364009304e10024c102c009303f10024c056c009300b10024c1ddc0093034d0024c0d940093075f0024c0d64009305110024c03a400930a1f0024c184c009301450024c050c009301470024c22340093) (ReplayFast.packedGroup 1 0x1360646004d809b801360a82004d83948013609b2004d83af801360a46004d8272801360b06))))
def a19 : List (Nat × Nat) := [(0,0x197c38a0ff07e0240082030), (14,0x65f0e283fc1f209003e8184082031), (32,0x3fc1f20f107703901a80cf0648314160084), (35,0x35883e00fa06c03081500a004f026811408200c), (36,0x6b107f83f01f00ee07203781a80c003881900c2054028013c09a041), (37,0x3e41920b004f02400c204101600a0042010), (38,0xe5a6b10be83f01ec0ee07683a81d00e4066031817e09704801780b805b025010403c01c0080034014004), (79,0xff07c83c41d00c90500278132094)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8058800b61126002d83af800b60a82002d823f800b6069e002d827b800b6124a002d8212800b60286002d828f800b6065a04aa8008c26e4002303370008c09dc002308a70008c1504002307290008c1364002303f90008c148c002304bf0008c22740023001d0008c254c002300e90008c0564002300350008c00bc002300330008c0044005b026f0016c00b400b30465002cc1be400b309c9002cc09e400b30303002cc16ec00b304e1002cc14d400b308e7002cc059400b3016b002cc0fc400b30871002cc109400b3042f002cc091c00b3013b002cc147c00b30895002cc161400b3032d002cc06d400b302d1002cc148400b3061b002cc0cf400b30697002cc263400b3053f002cc22fc0789002d84dc800b60a46002d844e800b6114e002d813b800b604de002d81b2800b60a82002d8394800b608c6002d8121800b608f2002d8122800b6112a002d844b800b611ce002d82dd800b60b66002d8142800b60536002d80da800b6125e002d82b5800b60cfe002d824581652002309b90008c229c0023089d0008c09840023021d0008c08840023021f0008c08b4002304650008c225c002308950008c1c44002302e70008c108c002301730008c15cc0bed000184dc8000609aa0001826b800060a82000183948000609b20001800580006121600018001800060a460001842c8000600420001826f80006097e0001842f80006113a000184188000609da000184308000606d60001800080046066e00118008800b60e8e002d813a800b6003a002d84a9800b6000e002d80ac800b6006e002d8016801661392005982318016600b60059802c801ae04de006b8110801ae043e006b8114801ae045a006b8429801ae1006006b83a1801ae0b3e006b8497801ae0106006b8345801ae0d22006b8108801ae08aa006b843d8169200b30523002cc227400b30365002cc150400b30729002cc11e400b3005902b54016e1372005b82918016e04ea005b825f8016e1392005b82a08016e066e005b800e8016e12a6005b801b8016e0e52005b826c8016e02b2005b844e8016e0ebe005b802d801ae04de006b8121801ae00b208ba802dc26e400b70523002dc09d400b704bf002dc272400b70463002dc0cdc00b7001d002dc227400b70541002dc1ca400b70221002dc087c00b70229002dc225c00b70895002dc214c00b7092f002dc020c00b7006b002dc07540b81005981ae8016607f20059829180166113a005982a0801660e52005981218016608f20059823980166112a005982cf80166125e0059830c801660c2e0059816480166067a005982ae80166065a005981a38016609c2005981f58016600b60059808e81f12005b09b90016c1354005b04d70016c1504005b07290016c1364005b05230016c0dac005b08610016c2164005b00210016c137c005b00030016c0004005b03370016c0044005b07470016c0074005b09530016c0564005b00070016c1d7c005b08310016c1374005b05110016c002c005b090b0016c09d4005b06fb0016c12fc005b085f0016c2274005b091b0016c13ac005b03690016c0c0c005b04e10016c0fc4005b002d002cc02bc00b306f9002cc25ac00b30929002cc1ffc00b3021f002cc09bc00b30245002cc225c00b3004d002cc17f400b302f7002cc204400b30985002cc262c00b30433002cc22c40bfd004d80e080136037a09848016c26e4005b05410016c1ca4005b04d90016c0c0c005b04e10016c102c005b03f10016c254c005b00330016c00d4005b00370016c0564005b00e90016c0264005b075f0016c1444005b02750016c0fe4005b05230016c12fc005b089d0016c13b4005b08390016c04ec005b01450016c04dc005b013f0016c051c005b088d0016c20dc005b0a250016c143c005b06450016c1ffc005b03530016c0c7c005b021f0016c1614005b026f0016c00b4009b033d0026c0bdc009b099f0026c22ec009b032f0026c01b4009b00610026c1574009b00470026c1bdc009b04630026c09e4009b04f70026c1c5c009b042f0026c10b4009b07dd02e54011e0cda004780868219a005b09b90016c148c005b089d0016c12fc005b021f0016c09bc005b03370016c00b4008f04650023c11e4008f02450023c252c008f035d0023c2044008f07c50023c2614008f03470023c22c40b75002d84dc800b60a82002d84a9800b60066002d801a800b6006e002d819b800b60ebe002d8291800b608c6002d8168800b60a9e002d827b800b61176002d8206800b6117e0060800ec0c141199001184dc8004600020011819b8004609aa0011826b800460a82001183948004609b200118005800460df600118001800460a460011842c8004600420011826f80046097e0011842f80046113a0011826e8004610620011848d8004610c2001181b5800460eee00118503800460162001180ad80046003a00118270800460092001183ba8004611fe001181aa800461072001180a1800460956001184dc8004600420011826f800460016001184858004612360011826a8004609ae0011842c800460a82001183948004609b20011800080046003a00118270800460df6001180588004609ba001183bb80046140e001180ad800460a460011842f80046113a0011819b8004610c2001181b58004600060011841880046097e00118024800460eea0011847f8004606aa0011841c800460286001183278004601460011837b80046043a00118486800460692001181a38004606d200118023800460116001184a28004609da001183af80046002e0011800f8004600320011801680046112a00118272800460b06001181688004602520011819a800460c360011836580046079a00118026800460caa0011829e800460022005982a981ab2005b09b90016c1354005b04d70016c148c005b085f0016c0084005b04df0016c2274005b03370016c2184005b036b0016c2164005b00030016c23fc005b053b0016c12fc005b04930016c0adc005b026f0016c22d4005b00050016c00b40709) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x261001ac0874006b0221001ac087c006b022d001ac1194006b0897001ac2254006b05c3001ac0b9c006b0171001ac1084006b05c702f1400b61372002d82a0800b60e52002d826c800b602b6002d8058800b60eee002d813b800b60a46002d825f800b6113a002d8276800b60ebe002d8137800b60686002d8016800d6048600358122800d609ca00358473800d601ca003582dd800d60b86003581a3800d6063e00358327800d6018e06448016c26e4005b05230016c2274005b02770016c12fc005b026f0016c1504005b07290016c1364005b015b0016c1ddc005b04eb0016c1194005b06f90016c00b4006b0895001ac124c006b0247001ac16f4006b08e7001ac254c006b05bb001ac09fc0091) (ReplayFast.packedGroup 2 0x8c26e4002300210008c137c0023000b0008c242c002300010008c09dc002308610008c229c002304d50008c1bec002300030008c135c002305230008c2164002304bf0008c246c002304eb0008c1374002308310008c217c0023036b0008c0cdc00230011001ac1d1c006b0a07001ac00b4006b))))
def a20 : List (Nat × Nat) := [(0,0xcbe1c507f83f0120041), (8,0xcbe1c507f83f0082031), (14,0x1fe0f207883a01c20d40678314160084), (22,0x6b107f83f01d00e406a033c1980c9063030016009104701900c2054028013c09a041), (35,0x5e026c0b604001e40e805701f00e006e026), (38,0x3c01ce0a7048021c082031)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8610008c0dac002303690008c1ca40023075f0008c229c00230011000bc1d1c002f0777000bc281c002f001d000bc0874002f0221000bc087c002f0229000bc1194002f06f7000bc2254002f07ff000bc0d24002f02e3000bc0114002f056b000bc020c002f092f000bc268c002f04a3000bc241c002f067d000bc2414002f05a9000bc1b0c002f043b000bc1a7c002f09b5000bc24cc002f02b3000bc0d2c002f0477000bc254c002f0511000bc0584002f002f000bc0414002f04ab000bc21e4002f032d000bc005c009300190024c166c072d002f81aa800be1356002f8252800be066e002f80178012600660049829780f12008b07770022c1504008b07290022c1d7c008b03670022c0bf4008b02fb0022c254c008b04e10022c2434008b05110022c032c008b01090022c173c008b01250022c048c008b063d0022c023c0c9d001d84dc800760042001d826f800760016001d84858007604ee001d843080076114e001d8000800760006001d826a8007609ae001d82918007610b2001d825f8007610be001d844e8007606d6001d813780076003a004582dd801160a6a004584738011602ca004580b580116048a004581238011608ca0045844a8011605a2004582fe801160c3600458022801261332004981768252a008b01f90022c1a5c008b0211034a400761372001d826a8007609ae001d82918007610be001d80108007609be001d844e8007610c2001d8453800760016001d84858007604ee001d842c80076097e001d8137800760686001d826e8007606d6001d8418800760a82001d8276800760006001d8000800760022001d83a380076140e001d848d800760eee001d837d8007606ca001d8275800760e52001d81a380076046e001d800e8011608ca0045837c8011604fe00458234801160156004582708011607e2004580af801160c9e0045806180116008a004982b58012605c200628022c26e4008b04d50022c135c008b091b0022c0084008b04dd0022c0dac008b08610022c217c008b08590022c137c008b08310022c1504008b04ed0022c000c008b000b0022c242c008b00010022c0044008b07470022c1ddc008b0a070022c057c008b064f0022c031c008b01050022c030c008b03f10022c09dc008b08a70022c1bec008b05230022c12fc008b089d0022c1d7c008b02fd0022c0bb4008b09530022c1784008b05110022c27f4008b033d0022c0cdc008b05c30022c16cc008b031f0022c0cb4008b099f0022c1914008b03e50022c03c40f45001d84dc800760a46001d844e80076114e001d813b8007604de001d83a3800760eee001d81b2800760a82001d8276800760e52001d83af800760692001d81218007608f6001d823c80076048a001d823980076112a001d844b80076003a0045845d801160ad6004582f0801160382004580de8011606ce0045817e8011605f60045819e8011612a600458270801160de2004581f880116005a0045819680116036e004584a380116139a00458061801161286004581fb8267a005b05b30016c16c4005b018502fa400761372001d844b8007604ee001d8453800760916001d8164800760cca001d837880076032e001d80cc800760a4a001d823081dca002309b90008c09dc002308a70008c148c002304bf0008c2274002303650008c1504002307290008c0bfc002305290008c2764002308fb0008c06d40023000d0008c09bc00230011000ec08dc003b0279000ec1194003b0243000ec11e4003b0245000ec2254003b092f000ec15ac003b0897000ec19fc003b048b02ca4004613720011817f800460a520011813b800460a460011844e800460ebe001182dd800460c2e001184738004602ca0011826180046048e0011844a8004605a20011845d800460c36001180fc81a5a001b09b90006c0874001b02290006c130c0c2d000184dc800060016000184858000600060001826a8000609ae000182918000610b2000180108000609be0001825f8000610be0001844e8000610c2000181b5800060a8200018394800060002000d84538003604ee000d800880036001a001d83ba80076005a001d800e801160f86004581828011603ea0045825e801160b06004584e48011609260045817380116092a004582318011604de0045804180116044200458114801160fd60045844b801160c2e004580c38011608ee05fa8016c26e4005b04d50016c135c005b00110016c0034005b07750016c0084005b04df0016c002c005b090b0016c0004005b02770016c2184005b08a70016c1504005b07290016c1364005b03f90016c1bec005b00030016c148c005b08590016c12fc005b085f0016c2274005b08310016c13b4005b091b0016c13ac005b04dd0016c0dac005b07470016c1ddc005b0a070016c02c4005b015b0016c0124005b026f0016c00b4008b01f50022c07dc008b01ef0022c011400b30465002cc1be400b30059002dc124c00b70247002dc127400b705bf002dc239c00b70301002dc16ec00b704e1002dc0d1c00b70469002dc0fc400b705e1002dc20b400b7033d002e401660e8e005980ad801660162005983af801660a460059844a8016609ca0059827b8016605a2005980728016612460059820680166085a0059845d80166028600598099801660d2a00598327801660956005983358016610f2005981a380166065a005982dd8016612ea005980b5801660736005983b88016610fe039e8022c26e4008b015b0022c02c4008b02770022c1504008b07290022c1d7c008b02430022c11e4008b02450022c1394008b08e70022c0394008b05bb0022c011400b303470327401261372004982a0801260e520049826c801260e8e004980ad8012601620049813b80126114e0049829180126097e0049844e8012604c20049810e8012604420049810f80126045a0049823280126112e0049844a8012605ce0049801a801260b6200498196801260ff60049833d8012607e20049819e80126136e04e0801ac05c4006b0421001ac171c0bc5) (ReplayFast.packedGroup 3 0x1d82a0800760e52001d842f80076113a001d80008007605c2001d82b5800760596001d8232800760486001d8251800760016001d8485800760006001d81b5800760ada001d84c0800760566001d821d8007612a6001d82d480076000e001d8117800760452026e800cc26e4003304a3000cc005c0033034b000cc26040033043b000cc16a400330347000cc08bc00330229000cc19440033026f000cc22d401a1001782558005e10f20017800f8005e0032036c8008c26e4002300010008c002c0023090b0008c1354002306fb0008c000c002304d70008c148c002308590008c0084002304df0008c12fc0023085f0008c2274002303650008c20c4002305410008c13b4002304dd0008c246c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x85f0017c2274005f00010017c0b84005f056b0017c0b2c005f04650017c090c005f04a30017c24bc005f08fb0017c002c005f090b0017c2184005f036b0017c08bc005f02290017c09bc005f08b90017c22d4005f00070017c1874005f062b03ba400761372001d80108007609be001d826a8007609ae001d82918007610b2001d825f8007606ca) (ReplayFast.packedGroup 1 0x17c26e4005f00210017c137c005f04d50017c135c005f05230017c2164005f04bf0017c0d94005f05410017c1ca4005f))))
def a21 : List (Nat × Nat) := [(0,0x65f0e283fc1f8041), (6,0x2000fd07903841bc0d0067832418e0c5), (8,0x65f0e283fc122041), (11,0x2c009c04c024010006102f01700a0041), (12,0x16008003f41f20ee07583a01bc0cf065032418a09c04c024010808003081780a0041), (14,0x32f87142000ff07c83ac1b8041), (22,0xf0068030015c0a8050024411c088), (23,0x32f87142000ff07c83ac1b2041), (26,0x3f01f40e006f036c1a80cc065024411a08b), (34,0xd6210107f83f40ce06403081680ae054028013c09a045)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1780828005e024a001783ac8005e002e00378323800de01a200378230800de07ca003781ad800de0422003784d2800de1306098a800fc1354003f04d7000fc1504003f075f000fc20c4003f0021000fc1374003f0511000fc002c003f06fb000fc02ac003f015f000fc281c003f091b000fc1ddc003f03f1000fc0044003f0033000fc0414003f0125000fc1d64003f0879000fc191c003f001f001bc0f94006f07f101b8400ce09aa0033826b800ce0a82003383af800ce106200338010800ce09ba00338288800ce02be00338503800ce000200338170800ce002200338005800ce0df600338291800ce10be0033826f800ce113a003384fe800ce13f600338446800ce00660037801b801260c5e004981aa801260716004980e6817da005f09b90017c1354005f04d70017c1504005f07290017c148c005f085f0017c2254005f00190017c1384005f08310017c1d7c005f07ff0017c032c005f00210017c1374005f05110017c0074005f07470017c057c005f0a070017c246c005f07770017c2164005f04df0017c12fc005f03650017c2274005f00010017c0b84005f056b0017c020c005f04690017c002c005f090b0017c0874005f04630017c0fc4005f035d0017c0044005f00030017c2184005f025b0017c124c005f02470017c16ec005f056d0017c225c005f08b10017c1734005f01690017c1184005f05dd0017c0d6c005f06470017c2094005f01250017c27f4005f09fb0017c00dc06e1001d84dc8007609aa001d826b800760a46001d842c800760042001d826f80076097e001d81b2800760a82001d83948007610be001d844e800760002001d844a8007605c2001d82b5800760032001d80418007608d2001d8005800761216001d810e8007609c2001d847d80076067a001d8008800760df6001d80018007609ba001d84188007610c2001d81b5800760ebe001d813a8007613b2001d82dd80076065a001d800e800be12a6002f8288800be000e002f80ae800be04de002f8123800be112e002f8458800be02d2002f838a800be0422002f84c2800be10ca002f807e812e2003b02b303e14006613720019826a8006609ae001982918006610b2001980108006609be0019825f8006606ca001982a0800660e520019842f80066113a001980008006605c2001982b58006605960019823280066003a0019800c800be05160746800cc26e4003304d5000cc135c00330541000cc1d7c00330831000cc0084003304dd000cc0004003302e1000cc128c00330003000cc00bc003305a9000cc1a7c003302b3000cc254c00330511000cc0d540033000b000cc242c003306c3000cc148c00330859000cc137c003304bf000cc0d9400330729000cc217c0033089d000cc15ac003302cb000cc119400330905000cc24bc00330907000cc090c003309a3000cc00440033091b000cc21840033036b000cc1ddc00330a07000cc0584003300190024c0414009309ab0024c18e4009300330024c00dc0715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x19000bc020c002f070f000bc0074002f0747000bc02ac002f04e1000bc057c002f0365000bc15ac002f0471000bc11a4002f090b000bc0874002f0831000bc1d7c002f07ff000bc23ec002f04dd000bc0dac002f0007000bc032c002f002f000bc09bc002f0233000bc005c003f001f001bc0414006f0759001bc0cb4006705b70019c10fc0b69001f826a8007e09ae001f82a08007e0ebe001f84188007e0042001f826e8007e0a22001f81ac8007e02be001f80008007e05c2001f80088007e0016001f837d8007e0006001f82918007e10be001f826f8007e113a001f84fe8007e111a001f80198007e066e001f81aa8007e0f9e001f82298007e0bee001f80f28007e1082098a800bc26e4002f036b000bc002c002f090b000bc1354002f04d7000bc148c002f085f000bc0084002f04df000bc2274002f0859000bc001c002f0541000bc1ca4002f04bf000bc0004002f0895000bc0b84002f0019000bc020c002f021d000bc00bc002f026f000bc08cc002f04e1000bc20c4002f075f000bc1ffc002f00cb000bc1374002f0511000bc0d64002f06fb000bc246c002f070f000bc0074002f0747000bc02ac002f015f000bc281c002f0777000bc0d94002f056b000bc0d74002f08fb000bc0cf4002f0011000bc000c002f001f000bc005c006f09fd001bc2234006f0337001bc0d54006f069f001bc17dc006f0841001bc180c006f01e504c54005e06b2001780af8005e07e20017819e8005e01fa) (ReplayFast.packedGroup 2 0x1780108005e09be0017844e8005e10b2001784308005e06d60017844a8005e002e001983ba800660a7600198159816fa002f09b9000bc1354002f000b000bc1bec002f04d7000bc246c002f0541000bc1ca4002f0523000bc217c002f0021000bc137c002f089d000bc2164002f04bf000bc0004002f0895000bc0b84002f))))
def a22 : List (Nat × Nat) := [(11,0x1ac4cbe1c508003fc1fa0f207403981c8041), (25,0xd8050026412c088)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1302 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1302 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1302 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1302 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1302 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1302 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1302 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1302 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1302 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1302 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1302 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1302 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1302 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1302 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1302 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1302 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1302 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1302 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1302 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1302 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1302 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1302 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1302 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1302 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1302 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1302 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1302 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1302 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1302 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1302 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1302 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1302 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1302 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1302 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1302 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1302 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1302 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1302 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1302 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1302 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1302 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1302 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1302 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1302 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1302 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1302 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1302 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1302 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1302 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1302 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1302 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1302 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1302 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1302 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1302 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1302 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1302 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1302 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1302 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1302 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1302 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1302 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1302 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1302 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1302 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1302 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1302 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1302 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1302 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1302 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1302 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1302 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1302 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1302 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1302 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1302 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1302 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1302 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1302 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1302 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1302 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1302 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1302 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1302 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1302 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1302 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1302 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1302 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1302 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1302 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1302 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1302 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1302 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1302 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1302 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1302 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1302 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1302 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1302 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1302 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1302 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1302 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1302 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1302 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1302 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1302 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1302 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1302 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1302 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1302 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1302 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1302 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1302 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1302 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1302 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1302 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1302 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1302 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1302 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1302 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1302 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1302 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1302 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1302 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1302 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1302 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1302 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1302 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1302 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1302 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1302 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1302 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1302 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1302 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1302 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1302 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1302 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1302 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 61, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1302 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8893) : outRef i%2≠0 → outRef i/2<1302 ∧ newAt (outRef i/2)=i := by
  by_cases he0_69 : i<4416
  · by_cases he0_34 : i<2176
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
      · by_cases he17_25 : i<1600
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
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_29 : i<1856
          · by_cases he25_27 : i<1728
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · by_cases he32_33 : i<2112
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
    · by_cases he34_51 : i<3264
      · by_cases he34_42 : i<2688
        · by_cases he34_38 : i<2432
          · by_cases he34_36 : i<2304
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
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
        · by_cases he42_46 : i<2944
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
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
      · by_cases he51_60 : i<3840
        · by_cases he51_55 : i<3520
          · by_cases he51_53 : i<3392
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
          · by_cases he55_57 : i<3648
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
        · by_cases he60_64 : i<4096
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
          · by_cases he64_66 : i<4224
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · by_cases he67_68 : i<4352
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
  · by_cases he69_104 : i<6656
    · by_cases he69_86 : i<5504
      · by_cases he69_77 : i<4928
        · by_cases he69_73 : i<4672
          · by_cases he69_71 : i<4544
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
        · by_cases he77_81 : i<5184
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
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
              · by_cases he84_85 : i<5440
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
      · by_cases he86_95 : i<6080
        · by_cases he86_90 : i<5760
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
    · by_cases he104_121 : i<7744
      · by_cases he104_112 : i<7168
        · by_cases he104_108 : i<6912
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
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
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
        · by_cases he112_116 : i<7424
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
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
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
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
      · by_cases he121_130 : i<8320
        · by_cases he121_125 : i<8000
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
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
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
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
        · by_cases he130_134 : i<8576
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
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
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
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8893 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8893 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8893 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8893 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8893 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8893 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8893 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8893 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8893 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8893 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8893 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8893 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8893 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8893 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8893 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8893 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8893 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8893 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8893 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8893 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 22, newAt (1280+i.val)<8893 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1302) : newAt i<8893 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
