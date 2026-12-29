import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1654adc2b6c5bf246e2a38a3a2752fb628d89d02b527e82b30ac89f60ac09f427cc2af89cc97a201417505d07f91fd87f505c45ff17e435208a043808ac347089844610dc42f0a4028f0d4c0d90d4434c0d2c0d603542860a082810a0023808c424608e423308c80ca052c14a0520147 else (if page < 2 then 0x1f087c32044e5820292582040e5720392291890f35188c6334088632184863843346373c9461a403862d3c122da8b2e2b38a9a29189e22ca8aca2a58a422773e102c40b0c2c10b00f7d8ac62a48a3e27637f8e520604e4a05fce4805f8e4717f45aa16a45cc172cbee17745dc253094b else 0x554955156c95b1587842356d03690d9c2ce0b2d5728a55554094d4de062418653c410a53aa2f98bca2e88b762ce8ada2a98a5227b31351253364ce63394cd63384bfb2fe0c064388bf948cd0d743690e18bc62dc8ad62a88a4d33e2730a06280133f2814a033e293218b9a2b48a9e292)) else (if page < 5 then (if page < 4 then 0x43e5110591d64940e103741115c94108f4b3d28f5455a0f4f5da0f5155997818cb23058bae2d18aea2ac8a5e27f5b6567459d56778c3d70c30a0c1758e56c758d56372c74b292c715bf2c80b2756e96db26849ae268155e26a09a75aa955926a89a9556c65e195465919615b61969621 else 0x6b99ae46399a50693da4d692da0567fd9fe658995e657149552717475275748527d74b5f5d7495d323468c262d58afa2b08d3e3458c222fe8bba2af8a693558d3a3448c1e2ed8b8e2bc8aba29949952645b2926f5b357878d0e3298c1a2f58bb22e28b4a2ad8a62280464d0fa43dd0f8) else (if page < 6 then 0x49e127c7061ef170b1c127b65c347051ee37d05c256db5f7b7a75f4c6bf1a836a05a807c71e6f7a65a167a899986659e966eb1ddb762dbce72c9cb46d6dd666d79cb06be1af47205a7269c1d6069bda096835cad660597f72a997e6ff5a016d95b636d59b516d41a5c6b8d8eb63a9aec else 0x781218976d1dbe76cdd427531d4184f612f7155c54713a132714615c84b9b4e57ed65c598d6625999668599e11985bdb066c161476a26134687a0fa68720f4843d99c648946351e546478fa0b277bdf8277c9f857fcdf7f77e5f897fee05475553084c1136b7275208480927449d9275))) else (if page < 10 then (if page < 8 then 0x5ef57aa5e5174f5c557015b8d683572958455a93fd4ec52bc46891163e50f553988e1034a0c2b2ca8a0b26c48171e94665119836d0b4025a062c112839e0e983920e883aa20188e20eb880a23982ea1a0868a21e868e21f7e6df9a7e8a1957d81f5f85e9f067c161cf866e1ce7815e0c else (if page < 9 then 0x36ecd9635b4d5f2f44bcf2f20bc02eacb982e2cb732d8cb512cf8ac42b04abf2ae8ab02aa0aa02a20a602948a4228c88ff23f48f523bc8dc23248b922608551c987241c807131c086ea1b806d31b0c6b515945631570542145850613d84e7135447883c54dc608d820606d80a5f997dc else 0x3600cd053c0d48e558015ff57d05f297375cd172f5ca55e357755d456ad5aa56a15a1566943c50e543550b5425505940e4be12f04ba52d747c91cc42d50b342c50a8428508741c9066400d0013ffcffa3fccfea3f88fcf3f08fa83bc8ef00000ee83b88ed83b44ebb3ac0e9439ecdbd)) else (if page < 12 then (if page < 11 then 0x638d8d55acd6b25fb9583560979d5e6ca0928216c854696c353e16ac5aa00b92c5d02d2c393a44c94b13409d3232668f3b26212b03ce922c2644f381e8ce0f1e64e0a38252ab46c0e050404e010400dff3548d511e580ef1e400ee1e382c70a1027f061017805d8157053014904080de else 0x1ecccbc5170cb732e53d3456d148725db9265515507f7623c88ee23a88a621a883a1e287221b3632d4d976b5f557679dac7d52050768e04f74d1d2574cdef97fbdd2c7bcdfee71c9c8579e5c8880e591779b98fc71f9a746985a536939963658191863f58ef63a58e2637d8dc6361966) else (if page < 13 then 0x5dfd7980138125601547d82fd417583604d4c75fec488981f60623858e123838e063808dfe37e8df637c8dee3798de003473712b7557d54877d9a334c2d30a5179ae277ae12a8011ae5821dcd6789961406cd2076cf595382c21266acc3d32741b3e85f47af432213171cd0c5431d157 else 0x760dec174f20d58339f715cc8bda6179f3b68ed2fc3071f357ae57fb88f965f406d899485608c82cd0b05c6138f3d600061f68d3b4c510116ab007d002000a71d007b3321dd382b59154835dc94ad1df87611a436909a3500387751dbc76c1db521c42dd0073bd147a4c657455a38ac8)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x634cefd2fa5a0465091fc63ddb4682a1b3c75d5bc6342ccca605d68400c1dc715c606a5d41a9173c581630820de88fe08b2bad5f05d28f407a1117750fc64f51654364018bd96bd60af0491be077418217ad215a554d64530660e071260d75e993b04eadeb275f20ca73283024aedac1 else (if page < 16 then 0x8296d275fa1576691b3b0cd99e967a99ee66f59a378c5e3567020ae6c95b1d6cb99d084a1ec27af1b906b29ac66139f3d7cda18e828e06c672e0df6b248c5879112664a007107b93320c0d26b05ad2677035f9300dc95e377527f716450973dc07981e937460a1c150ff53f4541c28d else 0x6683b90f003d40fd166e457515e0ee03f310201bb06582da07547300745b0e1d442f906819b863c60d17e359c3719daa56a91934770de370761b7c6e3e0c06a8e0c17dd21f96df5cc66359b89674d9de6769ad56b5db887abd9e767a1ad66b6e03880c21ed822208a7361cd48495cd3)) else (if page < 19 then (if page < 18 then 0x27a87ec09e87e409cc75678d81637e8daaf6049f6e03e1cd076719904839a6575ee0606419d9d8365f927a4d94b68f994e62d994559a8c5d3cf491066b59102be496f1cb598a4a8d1521d1c1610a99b1e2eb421d08792a15c1c3fb32e8cc032e0202377c32408102014a752a50d10197 else 0x78d021664b977686955b04024ef6586d6a75ba547c4c6d21e42e52c807a42ab0b285b257fc9bf15e1e5c4e4e07849a07a70c05095276c0840dddaa663d592b5340dd77d587be4055d3938610171d382074d81a2f65ec0eb3715cde03949130b6027504f414104fc2741e1c7800300781) else (if page < 20 then 0x396822104c0f8e73c8e96074c305088c642642422d39a45c707b422254b5cf5640190a6ca03870801abf1a9c9766c8808624b638e07405a87265d4308902f60bb472e6d2856f5a5190801c9a4605a00e1059e39115f97515a19f4518605f25a2190b0d95d007959d1607a87bd78c83d5 else 0x15dcc8f063875c0ef81b551740e90a8cde73795e8640a926e261101d48294d22b31cee25dd1867498d0861f864a6254d0d6ab9eb1334920f5d6c1b1595e23d7e540734eb6023641c1f4038dc580ae99b34519d866e58d143440e2608947d24e2474407243b733105234d2df571fe0e5b))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x4988ad33d0c5c1182d2926f41c7064153164859cd27031a7a7a2095663954772c8df33815d81012b9ce314b04c31258857288d7ce7eacdc40024f121019121280406e0fe43fa105430c0b481920794c7f0af4f2c16d8e1319bc74b037db9c06f02a417792520b4c120255c3db1058990 else 0x398c38644e212b16797540e005b707bc3bc0ffc72f06b4e19102c57925a01a908b828b04a90c1023825e07e89673cf81c00c3430f16b00fb162c1aa1834230179061b06307b71d181f725980f207b112d07589b907909d41f1c17a1934f6324edab10c5c29d45709380f102aa1ce9353) else (if page < 24 then 0xf49cdb19309a605f465d3e3ce5c4354061786c92983de12338789330b79e1d5dd162819701b015b81154c15bea64b13f24fa53eb4a79e5016916230c516b805bde1903889460849a243e543f839e59bf1df0f2f0fdc41d635c04d69ee0956451a6e18a5ac001fc39e7b1113d430cca0 else 0x7adca0022025f6c8439f0e245961920acd698dda619a066b489d226324ccb401560be77dc838297ccae6e6209840d1a0a03a82a81ee495f4f9c56a2420bdc2b2c66d353cd502cbd8315d8462c1d211590dd81d90df4f326e643b50e55c371d3dcda322016966a9c0951a0570082405f)) else (if page < 27 then (if page < 26 then 0x251c7502f9425c0fd87bc583860c5dec9492b695cb341c85a15b0de966381136d01d586b0cd266cb1acd7860591054816516b5e1230fc03d179828c04ae0e57278c586fb17d57b316916ded9dd049de6d68f4f17303812824b10c62c309d60850961165de157e2c22f48103bf020c1c7 else 0x5f69e763425bb91034d0a717cd06497932a680188860e595062d58a660fdba4623407e60dd88662bd7d301318a767c50ba61558723489bf342a55e961dd93761e1ff56c3d8761a5c46861e982a66b9ad144c1e8c4359290451cafb742c1b22c7c75b06e495a5a1c0322d4c1d42660752) else (if page < 28 then 0x7790d2943701c16385b9e65658386f35ba863b9b0d6ea5bcb445d4a618058ac0f5c41262903d917f85fc513c60017e987d743da5529f104522a5ce81455dd73444d036eb4ce36f4ddbf73d06035d089095145da77195450349cceb33a9ba73455bb825e58543a5d0c942fd0c2209028e else 0x8e593a678a4cdb334d0bd3408d17336198734918593494d2360e8cd03368d2a48b9daa17ecce9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x50f87e51f4cf5f022c66116450275de0580692457f66d00a146545ae173c5d36d39bda26e498f189462427a46744b91a10272c9bc6a8c95f3c456a615dc5b21641779172cb482bdc2a717441b850ec5de8ef85a42728b49510493f175143a1f7d73a35223be000547b05d53ff0535480 else (if page < 2 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8ef86298ef86561344770692e3be04bc03208b41c516649a100e23be258daf28efa3be6bb4671171441a17045d0100457c19be3be07c45cd021c9ba170857b2e18c5d0a540883d3c61d4f35047084066302340554450d46 else 0x8efa3be53663be8efa3be8efa3be8efa3be8efa3be8efa3be8ef8d318efa3be4f523be78923be779e3be8efa3be8efa3be8efa3be8efa3be8efa3be45a94878efa3be8efa3be8efa3be8efa3be8ef8d428efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be)) else (if page < 5 then (if page < 4 then 0x8efa3be8ef915c8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8ef9d1a8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be66d63be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be201e3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be) else (if page < 6 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be))) else (if page < 10 then (if page < 8 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else (if page < 9 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be)) else (if page < 12 then (if page < 11 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be) else (if page < 13 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else (if page < 16 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be)) else (if page < 19 then (if page < 18 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be) else (if page < 20 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be) else (if page < 24 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be)) else (if page < 27 then (if page < 26 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be) else (if page < 28 then 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be else 0x8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be8efa3be)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x8403e019008e1010807c03b0404201f00ec201f00e8046100f80740331f08ec7c2331f088c101f808403f1d08cc742236c07601b005db01d807c0376c03e01b005f601f00d802ed80ec03a01bec03a01b005db00f8074037d807c03a01bf807403600b8c844708164042019ae03700f805eb807c02e007dc03e017003d701b806402f5c03e01900bee01f00c805fe01900b801f08144042011820310108046880c402200dc402200d004d1018804401f8804401e009c402200f006c401e00d004cf017807c01f3c05e011007de01f008803ef008803c017f008803c0174409a011006da01d0068016680b402200d9a01d0088036d00e804401b6804401a005e804401a0059a01d006802e6804401a00bb402200d005f402200d005e20290088026100c804401324052019004c9014804401324032011004d201900880272011004801648064012007a4032009003c9008802400f48044012007,0xacc0a9f0a710a430a1609e909d309bd09a709790963094d091f08f108c308960868083b080d07e007b4079e07700742071406e706b9068b065e0632060405d605a8057b054d052004f304c70499046b043e041103e503b7038a035c032e030102d402a8027a024c021f01f301c60199016b013d010f00e200b60088005b002d0000) else (if page < 2 then (0x4d80ec03e01c00dc06402600b4d816c03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc0ee03f01bdb80fc06e017b701f80dc04f6e03901b805edc07e03901bf101880a4023c4082031014c101880a4023c406202d008f102080c405b0406202d008e202d0148047880c405e011e204101880be080c405e011e203101780a7101780a4023c406202f016e202f0168047101780b40532f096cbc2532f08fcbc23b2f08ccbc2232d094cb423f2d08ecb42332d088fe03b01780af580bc05600bec05e02b005f602d015802ef01680ac017d80bc05a02b94847e5211d94846652111d20290138097380dc05e027dc05e027003e701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027c20410108047080840320118202100c80470808403a0118202100e80470810404201fc202100f80460808403e011c202100f80660808403e019,0xa7f0a1b09b709880959092a08fb08cc089d086e083f081107e307b507870759072b06fe06d006a206740646061905eb05be0591057b0565054f05390523050d04f704e104cb04b5049f04720444041703ea03bd0390037a0364034e0338030a02dc02af02810254022601f901cc019e01700142011400e600b8008a005c002e0000) else (0x38814409e049c205102781278814409e04dc205102781370817c0a204fa701b80bc050027812808c00ec205d02881376813408a00da204d0228036d813c09600b9e04d025802f5813c09a04ba48467081640a2049b20490228026c812408e045ae04f023801e7812408e007c502a813408b8a0490228017140ca049022d042774109bd0425f41096d042534108fd0423b4108cd0422340060010407c03c01c00c004140060020008203e01e00e00618204101880870408203f010c0810407e0218203f0188086080fc07a021fe03f017807ff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc05f0407e037017c101f80ec05f3b09bcec25b3b08fcec23b3b08cff03d80fc0773a05d00f807803b01900a80357607b01d806eec07602b00ddd81ec07e03bbb01f80ec0377603d01d806eec07a03b015dd80fc07a03b9b84be6e11f9b84766e119,0xa9a0a6c0a3e0a1009e209b40950092208f408c60898086a083c082607f807ca079c076e0740071106e206b3069d06870671065b0645062f0619060305ed0589052504f604c70498046a043c040e03e103b303850358032a02fd02cf02a1028b0275025f02490233020501a101720143011400e500b6008700580042002c00160000))) else (if page < 5 then (if page < 4 then (0x71037813c05ffc0e206f017f1037819c09fc40de06b027fd036813405bc40da04d016fd03881b405bf40e206d026f103681ac05be40d2049014f10348124053e40e2069014f903881a4093e40d2065014f903881a40cbe40d2067014f9034819c093e40e2069033d8429f610a0d8425f61094d8423f6108ed8423361088c081840ba059c205d02c81470817c0b2051c205f02e8146be1458103f81840bffc0c205f00fe102f813c03ffc0c205f027ff030817c0af840be057027e102f816c09ff40ba04d00efd030817403b840ba04d00efd030817409b840ba05500ee102e816c03b840ba05b026c081e40c2059f20590248067c81840b2019c20590248067c81840b2049f205902a8067081640aa019f206102c8157081640aa049f205902b8067081640ae019c205902b8127881840a2011c205102480478814409a011c20510268047881840a204dc20510278047881840a204f,0xaab0a7d0a4f0a2109f309c509970969093b090d08df08b108830855082707f907cb079d076f07590743072d0717070106eb06d506bf069006620634060605f005c1059305650537050904db04ad047f0451042303f503c70399036b033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x66827412208dad04e824411b3a09104682173413a08d045d6827411a08bcd04882341173a091046822f24152091044e48264122089a904c824411392099044821f24122089043cc82441120878103c8184083020790388106040f2071030c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81c40c30207f03c8186fe161bf8506fe129bf847efe11dbe85c6fa161be8506fa13bbe84befa11dbe8467e81ec0b603bbc85c6f2161bc8506f212fbc84b6f211fbc8476f2119fe07702b80dfc81dc0ae037f2077033815ff81e40ee037fe07903b815ff81e40ee067b88586e214db88506e2137b884bee212db884a6e211db88466e2111e206902880c7f81bc09e02fde06702780bf781ac09e02f,0x8c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e04780462044c04360420040a03f403de03c803b2039c038603580342032c0316030002ea02d402be02a8027a024c021e01f001c20194017e01680152013c0126011000fa00e400ce00b8008a005c002e0000)) else (if page < 6 then (0xb905b829c06f7e0b905b80dfc41620a9048f883041620a9f105882b4123620ad0548247041620ad054f882c415e091b105782a4123820b105782a7c41620af056d882bc15a091ef05782ac11fde0bf05882bec415e0ab053f883b41620adb1056829411b760af055822eec15a0ab045d782b415608bbb05782b4157d20b10548297a41620a9053d882a414e089bf05b82bc14f6e0af053821edc1520a7043db82bc1520a7a104e8264123c20c1050827f8414209f04ed0827c13a091df04f826c12fbe0a104f825e8413e097047ef828413e09ba104f826c11f4209f04d825f7417a09d046ee827413608da104e826c12b7609f04d822eec13a09b045dd827c13a09b9f04e826c117b209904a822764132097044ec8284132097b704f825c10f6e09904b821edc13e09904bcf826412e087d10588284123620a104882277c19e09f047e782bc13e08fcf057824411f9e09f048823ebc13e091047e7824411e08ba104e824411b9a09d0468216b413a08d042e682b412208d,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1c20df067827ffc1c20df067fe837419a09dfd070837413bc20dd0668277e41b20c904cfc83841b2099e106c8324133f20e106c8327841a20cd064f8834419e091e1068833c123a20cf0648247841a20cf064e8833c19a091e1068833c19ba20cf0668327b81bc0d0067832818c08eee068033c1940c6047013bbc19e08f027f7833c18e04fdf067831c09fde0cf065813fbc1a20cf027ef834419e04fef068833c18ffa0ed06e8337b419a0c5046ee833418a08dd106783341979e0cd065822f841b20d1064ec832418a089d9068832418b920c70628227641920c7062e8833c1920c7cf064831c10f9a0c906282170417c0bc05c02c014004080030417c0bc05c02c00810006082f01700b00500102020c10588286020ff06082fffc17e0b704fff82fc16e0afff05f82ec13ffe0bf05d82bffc17e0bb05bdf82ec16e0afff06082fc13ffe0c105f82bffc1820bf05bff830417e0bbfa05f02f01760b2055026be817c0bc05d82c813403afa05e02ec1640aa04d00eaec15609b01dfb02f81700b7059029812dec0be05c02dc16409601b7b02e016e0b2053025806d6e0a704b80defc16e09701bdc82dc12e037,0xd710d420d130ce40cb50c860c570c280bf90bca0b9b0b6c0b3d0b0e0adf0ab00a810a5209fc09a609770948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05a4054d04f604c6049604670438040903da03ab037c034d031e02ef02c0026a021401be018f013900e3008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0x1de06fed036f481a7840c3be05fdd02eec8167440a39a04dcb025e48126fc07f7a03db901cd880c6bc05f5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e00785002c041fa0f1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c041fe0fd070c041fe0fd078c041fe0ef05fc041e20e9068c041e20ed068c041e20ed074c041e20ef068c041e20ef074ff83bc19e0aff1077833c15ffe0f107782bffc1e20ef067fe83b419a0adf1076833415bfa0f10768337e41d20c9054f883a41920a98083841ba0d9e106f83741a3c20df06e8367fc1be0cf04fff83841be09f,0x85d08480833081e080907f407df07ca07b507a0078b07760761074c07370722070d06f806e306ce06b906a4068f067a06650650063b0626061105fc05e705d205bd05a8059305630533050304d304a304730443041303e303b303830353032302f302c3029302640235020601d701a80179014a011b00ec00bc008d005e002f0000) else (if page < 9 then (0x1f00f303c008fcc180040011f982b0058023f305400a0047f80f304f01f003df00f304f01e003de60f004f01c003de60e004f018003de60cc04f013003de60c004f010003de60ba04f00e803de60ae04f00b803de60ac04f00b003de60a804f00a003de609e011807bf81e609c03f0073f01e609c03e0073e01e609c03c0073cc1e009c0380073cc1c009c0300073cc19c09c0270073cc19809c0260073cc18009c0200073cc15c09c0170073cc15809c0160073cc15009c0140073cc13802300e7e03cc13007c00c7c03cc13007800c7983c013007000c79838013006000c79833013004c00c79830013004000c7982e813003a00c7982b813002e00c79827813001e00c7e03cc0f8013f807981e0027e60f0038004fcc19c04e009f98300080013f305700b8027e60ac016004fcc150028009f9827803c013f304e0070027f80f304801f0021f00f304801e0021e60f004801c0021e60cc0480130021e60ba04800e8021e60ae04800b8021e60ac04800b0021e60a804800a0021e60900118043cc120013008714189c5022404103fe07ffd03efc81e7cc0e7e2071,0xce10cb20c830c540c250be90bad0b710b350af90abd0a810a450a0909cd099e0962092608ea08ae0872083607fa07be07820746070a06db069f0663062705eb05af0573053704fb04bf049004610432040303d403a503760347031802e902ad0271023501f901bd01810145010900da00ab0095007f00690054003f002a00150000) else (0x5401a005a802400b6007b002f6a3abff03e01e607e03c7e03e01e607c03c7f03cc1e007e0387c03cc1e00780387f03cc1c007e0307e03cc1c007c0307c03cc1c00780307983c01c00700307c03cc19c0780277983c019c07002779838019c0600277f03cc19807e0267e03cc19807c0267c03cc1980780267983c01980700267983801980600267f03cc18007e0207e03cc18007c0207c03cc1800780207983c018007002079838018006002079833818004e02079833018004c0207e03cc17407c01d7983c017407001d79838017406001d79833017404c01d7983c016c07001b79830016c04001b7f03cc15c07e0177e03cc15c07c0177c03cc15c0780177983c015c07001779838015c06001779833015c04c01779830015c0400177982e815c03a0177f03cc15807e0167e03cc15807c0167c03cc1580780167983c015807001679838015806001679833815804e01679833015804c0167983001580400167982e815803a0167982b815802e0167f03cc15007e0147e03cc15007c0147c03cc1500780147983c015007001479838015006001479833815004e01479833015004c0147983001500400147982e815003a0147982b815002e0147982b015002c0147e03cc0f8023,0xe3f0e200e010df00ddf0dc70d8b0d4f0d130cd70c9b0c5f0c230be70bab0b6f0b330af70abb0a7f0a430a0709cb098f0953091708db089f0863082707eb07af0773073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d30197015b011f00e300a7006b002f0000))) else (if page < 12 then (if page < 11 then (0x4582161c10bf40ea055f207502afd03c81d7d81ac097bc0d604bf606f035fb03681aef816c037740b601bee05f02bdf02b811ef81640afd40aa045b6055ae055a203100c804c0240114009f407a01dfa03d016fa02d00efd02080f7e80f4077e80ec03be80ec05b0407a03bf203900cf901c80a790148067c810407304072029f203901bf203700cf2037014f500af5012ca015f404bc8097d01cf6037019e50168096d0128017280a404b4809400b680a404b3808e5011d500e8057a015002d500c80572015002f40320159602b005ec01a00bf006802e3809c00f1c02e0079c02e007b803c00f3802400f7004801e2809400b1401a005,0x7bb07a607910770074f072e070d06ec06cb06aa0689066806470626060505e405d005bc056505440523050304e204c104a104810460043f041e03fe03dd03bc039b037b035b034703330320030d02fa02e702c702a60286026502450225021201ff01de01bf019e017f0160013f0120010200e100c000a000810061004200210000) else (0x23c05e01f008003e01a00b58010006102f01700a00208003841820be05e02e013e040b001840bc05c02c01400416003c81c40c205e02c01400417e04001fc0f407602f00fae008003881b00d00500185c010007103701b009e04d0186f02f814009f04d025aa414009904b0250123cc0d6067031c10dc50268127cc167f60f3f7079fa83cfcc1d7e60e7f3072f9836fcc1afe60d5e406a03301900c50427203501980c50420113f417a09dfd05e82b6f415a09dc105e82770417a0adfd05e82eef417609dc105e82efe4172099b9054826704172099c105c82a7e41720b7b905b8266e416e0a9c105c82dfd01780b805902901294a095bd052dc8256f41735a0a5042d682a414b3a095042ce826412b5609b045d5823c1179608d045cd82341174e089043cb822410f8a0a5042e2825410b8a08d042ca823410b8a089042d2822410b2a089042c6822410b16087,0xa6a0a1309bc09580901089d084607ef078b074206f906bd069a06850670065b06460631061c060705f205dd05c8057f0536051404f204d004ae048c046a04480426040403e203c0039e037c035a0338031602cd02b802a3028e027902570235021301f101cf01ad018b016901470125010300e100bf009d007b0059003700150000)) else (if page < 13 then (0xe58717073019bab1cb41d406aaa808a0420028009550114086005001bb583e00f1c506701038a0ce06071409c040e2830009dc405d710075c405b71006ddac1fc07eed60fc03e6b0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da82c0da62bfd54043021000c004dc0608274134099f807982d8082039f807982600c2059024f983200910007f83cc19e0bb04ff9827813809b0457982f817609f04e80ebcc17c0bc05d827813803a80030415a0a90500103cc1900c505d026c12208dff079833c15e09ff807983c01d20c8f907983a01b00b7f3064031413a091046fe83cc1d80dc05e7983801b20c804c4001fe0e106e033c19a0a0f307703781a00cf065032009d1003881840520200088038011e60b805b82bc12c036ee05d82c015e0a60477303581900c70434001fe0f307702fbe01e60e006c83237017209d04d0232000c205e02c014007c02000f806801d3a03d00f807803b015006bb817c0b0057829811dfc0f007783a81cc0ceb082000f207602c0080032016b802000e206c030813c06002fe28334193e80c105d82dc148094b802000e2068027812406002fb802000e2068030813c06002fb801e40e206e03401840a0030,0xe180de60db40d750d360d110cee0ccb0ca80c850c6f0c590c430c2d0c080be30bcb0bb30b9b0b830b6b0b530b3b0b230b0b0af30adb0ac30a840a480a0c09c309a10957091b08d2087c083207dc07a00764072806df06a30667061005ad0549050004b7047b043e040203c6034902f202a9026001fc01980175012c00c800640000) else (0xfc079837419809cf807983a41900a8f90798384182099f907983841b00c1fd079838419a0c1f307803bc19c0aef307603801b80c103e0182e803cc13c01ef306803241600a004e824411c084f307803b41980acf305702b015608af305e02ec11a08b01d6af07981840be05400fc001fa0f307803141780ac8003e41e60f005c02a3b5840418207c03c70235783cfcc19e0be05e02ec15c0ac027dc0100071037013c09a030016f9834419e0c50488213cc17c0b805b82b81500368003f41e60ec05e7101820bff806d03581a80ae03c00bbcc1c006a03301900c17c04001f40e806c02e00f25807103280f006002d0154e0170088024010007802800c0049b01bc0ce03e01c00dc064016fc07c03d81a80cc06402d008bcc17c0bc05d82a80752c038819407602f016e08274134099046554042013c05e00f0027903901a80d202901100480140060027203881b40cc02d01100480140060027982f01700a404a554042013c03e00f0027003401800b004f027012208e0460083f81e60e006f827bfc1e60f106f02fbcc1780b8054827410be60be05c02dc13c09801b7f83cc1e20e006082f813df00f304c0104073fe0f3078833c17c09ffc07003741b40d404e75036819c0cb0457503681980cb0456d02e813c09b0457203501980c8022009002800c004b081d007803801900900292903a00f007003201200523207401e00e006402400a4740e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403ae046ed07001836d1abc1ac0d402b0152d415fc13801c,0x1268122c11f011b41178113c110010aa107810080fcc0f900f470efb0ea40e5a0e1b0df60d930d2f0ce60c900c530c300bda0b910b3a0ae30a740a1009ae0965091b08df08930817079b075f07130696065a061e05d5057f052904ed04a4045b041f03e303a7033802e1028a023301dc01aa01780146011400e200b0007e00320000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x7883901a80d106783141092e03700f806e03001780a80536004001840b004f024808003fc80d40660314152091044eb02781300970437982e016e0af04f026010c036b705782a4122085ee05f02c015e0aa0477f83cc1dc0de05f7702f815e0aa053023bcc1980cb04dc001c20de0648264123e60e004e0240082021e006f030017c09f04e02681300960105a707e03cc0f9e60e003001680ac054aa800a0030013cc1e20ce05f02bc13d18030812407001900a0047f41e60ec06e02efcc1e007003501980c9e60cf06682a41400910470233cc1780b70520274133dac2000f306682ec0f9abc1e607f02f815003ffa0f30760370183ac41e7fa0f307603841791c030815407601f00ef983b81bc0cf065023810c04eed60f306782f8102071030f983841800b703881a4080029cf05f02c015e0aa0537983c017609e02000c78a0f30600214081e60f005702a0062011f306702780810107f83f41e607802079833817c0bb04f00b3cc19c09e00f79833415a09e04d8237fc1e60ee07082faaa0214014006f307402f816e0af0548278123fc0f3067027bf81fa0f807983801b80c005d8203e41e60d806402dc151f80f307803b4199e60f0048014409e049e060f303f81bc0c804fe046c3079817c09e01fff07983b81bc0c1f30608247e41e60e806c0307cc1980ac03e81c40dbf80f3056027007bf80f304e010407bc5079830417c0b705702a3fc1fa0f30700304139fe0f90798324183c507f83cc1820b704f0262f00ec06e01f00e8064019f00f305b0260073780b005682a814808c,0x11fb11a5114110dd1087104b0fe80fac0f630f270ede0eaf0e650e1c0d9f0d6d0d240cf20ca90c520c160bcd0b6a0b210ad50a890a4d0a3509f909af094c08f30890084707fe07c10778074906ff06b60687063e060205d0056d053e04ce04850449040003b40368032c030a02ce02850249020d01b6016d013100da008500490000) else (if page < 16 then (0x9401a00600290130022f008003c81d80d0058e006e83681a80cc04e7e03801ba0da06a0333401600910470230111dc0b005782a814c08e9601b006002d0150033a01b00c90630310111d00d80680324188088e806c03401920c60446c02e013209604a0223401400910470230111c20de06e03601a00a08003841bc0d80680283601700a004c82501110007f83e81ec0de05f6f02f814009f04b023b7814009f04d025811dbc0be050027c13408eb805802a414c0a40447c03c01d20e60720323e01e00e90730390151e00e907303901900a8f0070034419c0cc0487602f01600ad0550233b01780b00568290119980ac04e0234114084fc07803b41d40e40567803b41d40e406602b3fc1e60f1070833e000ff079833c17dfa0f30788370177b00c104e8264111fa0fa07c8370183d80c105682a4119720b703c01000310007e83e81d80dccbc6350a0030010003e01e00e0061c50648216aa007c02200f0024600c205701b8080032008bf02000fe076030816c07c03b8e00ec03e01d00c8032f008003c81d00e206701bcb807c03701800bc054011003de0100079038819c0b0037f106782f815e0a6048f101fa0f106082be50072035019006e03001680a402400a0040012f011807c02dc10007902c00e006e02501000665804d01e00c005a02a01271416e037d805c028013209604a5b024006c01080030417c0b004e8266aa00bc03e00f0024001fa0fa07a033418a0bce282ec077900a804c022410c084ee06782f816e0af05482465c03e01b80c005e02a014803b8804101ff1018a045e2047807c02000f806401c00b,0x1270122611dc1193114a110110b8106e10250fdc0f930f4a0f010eb80e6e0e250ddb0d920d490d000cb70c6e0c250bdc0b930b4a0b010ab80a6f0a2609ea09ad0971093508f908bd0881084407d107ae076f071806b4066a061305af0558050f04d2043a03a2034b032802df02b00266022701d001ad0164010e00aa008700640000) else (0x4400a003000880380180088f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03001780a804c00eb802000e206e03601a00a17004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c8058028008cf06482c0140099048823a3805c01e008003a01a00a4700b803c010007402800c88014006002000880300116e0af0548290122088d0062828012208e042ff83cc1e20de0678306000ff079833c1820afb805002741320960446e02f014009d04d02537017809d04d0250119b80a004e826812808cce057024011e08a0436002fc1740b6057027a000e106f03701a00a08c016004001900b0023801800a104e0260121e00e006883381900908083f01f00f00700302f014009d04d02501190107f03e01e00e00607f03c01de0ea07302ba020fe07e03e01e00e0e0060028413c09804870030014209e04e026310148094046022010be00c005882b8150090e805c02a414c0a40447402e01600a90530223a01700b00548290111d80d0066832818808cec06e034019a0c40467803001620ac0540243c01800b105702b0151b00d00648318188088e8068032418c0c404476037019a0ca0620233b01b80d006683281190007c83d81e80e805c4001f20f607a03601710007f83e81ec0ee06f7e83e81e80ec06e02f2000fd07d03d01b80bcf807003641ac0d404c7c03641ac0d40640263e01c00d906b0350191c00d906b0350190098,0x136f131812c1126a121311bc1165110e10b7106010090fb20f5b0f040ead0e560dff0da80d520cfb0ca40c4d0c040bbb0b720b280adf0a960a4d0a0409bb0972092808de0895084c080207b9076f072606dc0693064a060105b8056f052604dd0494044b040203b90370032702de0295024b020101b7016e012400db009200490000))) else (if page < 19 then (if page < 18 then (0xb081e80bc05c02d81280356103b01780b0057023005ac204a015006801c00c005c7c0ec05e02c015c08c0168f812805401a00700300171c02e00ec04001f00e8053e41c20de06e03401411802c007c032011003f101fa0f106082e0161c20cd05e027413208ced60f306682b413a07c8003fc1e60f005f02ba3802d01000740340058003e41e60e005c0263b019a0c105682a413be60be05b82a413e087f305f02dc13e09901b5d828013a094048822e000fd079838017609c8003f41e60cd05df982f0152099042f8833415a0a904eff83e41e60d8060ff83cc1e20c1057f302d815c0a8053f302b81500a70437502e815c0ab0457302d815c0a70437202b01500a50426b02d813c09704371019e04fc004001840bc05c028010407c0300106002000e206e028012408203e01e00a63c05e01f00dc04001f00d0067cc17009f04e826412208d0447983141780ba050027813a085b002000e206102f013404001db002000c205e02781240400198c012407002000c8058029e60be05b828013a099043de010007903b01c40ca038b802000e206c034013c06118030815c06e02000c8052300370100064028011003c700b803c010007402800bff06782f813e09a04b023abc07e02f81680ac04e00f5200d00580280124088008a401a00b005002481180117804001e40ec07402c00e2fc08003f81e80ec06e02f4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801480980480089601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008bc02000f207403401600717804001e40ec07403400e29806c02e014009a04a0064400a00200088038018008,0x144013e91392133b12e4128d123611ed11a31159111010c4107a10300fe60f9d0f540f0b0ec20e780e3b0dff0dc30d870d4b0d0f0cd30c970c5b0c1f0be30bc00b430ac60a6209ff099c093808d4087d082707d00779072206cb0674061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x3f41c20de06c0340141280388194070030014802357071410bab838a065dd80da06b03535703300997e015802cbf00a80146ae067013b6103500a9b6c1b405acb80c002065c05d00eb1a02d806d8d015c02ecbc0c005d0100075c409404600b00300148080032008e200c005e029010007c03200b9d01ac0b603e01e00ec017c409404600b00410148064023dc0de06c833c1940c9047013a3c06102b80f806e02000f806a30058014807c032016008fe03c01d40e405e02c015a0aa0525f010007d03d01e40b803cfe07e83e81f00f407003701800bcbc01e40ec074038816006f1802c00dc04001d00c805a3803c01000740340190066b006702b809c02ee284e80f403e01e00ec06e01aaa811e01f00dc03e01a00c80440091e01f00dc03e01a00c804401dc20bc04e826812808cbb04f8274122085e2833410bc406081065007103380dc0600290124001e20ee06803341820ad8f01fc0b603b010007c02dc409701c40ce03e01780b6000e106f03401920c104cca00e206501c00c0052026b802000e204f02680bc05b1c02680f004001d00d00525003701800b40520260045f010007d03a01c40d603bf305f02f016e0a904c822bcc1b00be05b82641280879600f006002d015004400b2802480e00600290130093cc1b00c105b027813a0998e00f004001d00d004400b1e027810406e01f00d006620049018008002200e0064bc09402a00d003801800b97811804c016007002000f71023009802c00e004001e92046013005801c008003cb409402a00d003801800bbc81d00b805802a81100291903a01700b00550220052320440120050018008002c740e805c02c0154088014,0x132612dd12861261123c120a11e511c0119b11761151112c110710e210bd109810590fe80f840f2d0ec90e660e020dab0d3b0ce40c740c1d0bc60b6f0b300acc0a5909f509ac0970094d092a08d3087c082507ce0777072006c90672061b05c4056e051804c1046a041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 20 then (0x18d8ba20ae05400dc04f55004e00d0050026aa047007602d015808003a01a00363405702b007602be203cc14809d04ce340e203c41dc0aa01700a38807f02b809804001900a00238811901800b404802000e80640195500520110050026e008003f81c40d804f0180047341920ad04c8216aa071007801f00e8064022009c680cd05d80b8058028aa8110027812406002000e80463005702480dc04001900455400c8044014009d6065d0e28130091c407c832415209d04cec032417009904b0217d018a0bc05c02c8132085de05d82dc13e09a04c823aaa04400a004d01800800320110074a0070030014808c011d80e1067833419409d0464600b003801000640276004001fc0c20570280080033c4070827c13a09604755408f02780bc04101b808003e01900880123807d02d80ec04001d00cf3e376c6007002000c804c0111802a812407002000c8047880e106f027c13a096f907983c4192099aa804900880280131c030813407802000e805001955022005002781140600200088032000c205e02c014007002000c8058029c4078833c15e0ad0474600b004901c0080032014008eaf06d03581a807f030817c0a9e60bc05c02b4132085aa802f008803c009760a004e825011808b88013c092030010004400f1002800c004001100700162005002780c0052020008801fb51c0e3c05e02780f804001f00b00478183900e406a0330193b501c80d406603201680ac054f1074033c19a0af056d5409704a015c06501f00ec07003701800bc052011b002000c205c02a8124040011e040f302d01580a9d00d80680334192099042df010007d03a013408a03c006f083781b80d80680274133e20c905b82bc1520a4e106f037019e0c905002678811d05401a006002901000640111e030816c07c03b010007c02dfe0e106e03601a00a08f01fc0c203e010007c03400e,0x155d151114d2145f142013e3138a132612b51276121211d61170112410be106710280fe90f9f0f560f000eaa0e370ded0d970d4d0ce90c9f0c120bbb0ba30b590b020ab80a7c0a3d09d9096608e9089f083b07d5078c074d070406ad065605f205da0576052a04c4047b03d40370033102db0277022101d80182011100ad00640000) else (0x10006102c013407801d00a0047f81d80e206102c013c07c02088014004001d00880380160088e01840b603b01000740291e02f00ec04001f00b003a20050016808002200e0047c83841820be05e027c0812801c00c005202600880165803b01800b4048011005cb00fa06b01d80c005a0249601c40d603b01800b4049e20ee05f02ec15e0ad0535f010007d03a01ac07602dbc02000fe07903a01a006f28038812407003001680a40337004001f40e206802780c005b8d01ec0be05c02c812c036e283e41e6041e283f41e60cc06402e0039fa0f3066831414009d04ceaf0b003cc10007d03081780a002000cf983c015009002080c7e41e60c90548267cc1c00980480104043b80cc05e02b014009d04a0240109e60f005701040620118003cc1e20d006783341900c505782a0122084f30700278120041010ee02f014009d04c82338a0f305f02e016e0ae05479838015809e02080b0043fe0f305b827c132036e060fc07981c40da0660326e02800f806002f013008002200e0047f83cc19e0be047813f8b07141e7fe0f9079838419e0aff3057013c02200f0027e03cc15804101eff83f41f20f606482e3d01780b805902b41320858c01840aa03801000640111801c00800320160088017880f9048cb0076030016809003a00bd805c02741320910445c0100071037019c0c20490187101fe0fd07c8380139b80bc04e8268128091f30700278138041010f9838013c09802080865c07103580f8076030017809aaa00a403200a004f1026c12e03380e006002f015005af808003e81e80c205501e4001840bc05702800dc04001900a554088014006002f0100074022008f806002f015009804001f00d005801dc403f81f4041e60e003001000217c04001f40e205b02680ef880f9078830415b7403880af04e824404401900be3405702a006e027,0x152114be145c13f813a1134a12f3129d124611ef1198114110eb1094103d0fd90f750f1c0eec0e950e3f0dbf0d760d3a0cf10c810c380ba00b570b0e0ab70a610a1809bf094308fa08d5088c0843080707be0768071106ba0697064005f705930549050004b7046e040a03cb035a03030293022001a50175013900e200a5003f0000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x2f00f803e81e40c205701bc700c205501d808003e01db801e40e206c0278104053c401800bc05a01f00e8046000e206e02480a404c011bc01f40f207102c0124071c405f02bc13e09d048f083341820ad04e8253d01780b2054826410be60be05d82bc15a03af305f02dc15e0a901b7c83cc1e20e00608263c419e0bb0578298123760b0056829013a08be203c41dc0af056829a3006102a80dc03e019bb050027c13a08c042ff83f41820b70580102f808003e81e80aa01dfd07983701980bb0567e83e41e60cd06082ef9f83f81f807e03e5d204e0240038010c905b827c13a099cbc0c0048010002174813c09000f0042e902601200180085d204f026003c018ba409e04e0078039cfc1f80f003e01c3880e106082c381808e5807203881a80cc03c01800b4054022009002800c004b883401580a004882380d806801e00e006002d014e002000dc04101f00f007003001780a801d8008003881b80d805002080f80780380185f02580bb04001f40e203b01800b403755025c06e03380f807603001780380090007103701a009a03e01800bc04c00e8003881b80d805001f00c005e0260074001f40e807103580f8076030017803bd00f807603001680a804001d00d0032800f006002000e80680280110070033801800a404c024010004401c00c0044a02300b703400dc06002901000640110007903a01a00c205e02c01400700209d04b00f403e01d80c005a024005de02500b704001e40ca03701800a65811c01800b405402000e8068023f40e206e01f00ec05e02d014809bf01e40e405f02d016409c0190094001e40e8051024811404001900a5001e00c004001d00d004401c005f306f02f81760a704f826412c0918801c40c2030010004401c0089700f8076030017809802200be204b80d603e01780a403e011bf01fc0f2071037017807c0378801c40c203000f804401c00ce405a02b0088032015005001afe08003c81d80c203700f80663c05e01f00ec04001f00e803a5c07103580f8076030017803be81e40e206e0280124060019,0x1782172b16d4167d162615d01579152f14e6149d1454140b13c21379133012e6129c1253120a11c01177112e10ef10b0107410350ff60fb70f780f390efa0eca0eb20e000d5b0cd10c470bc90b490acc0a4f09d2095608da085f07e1076406f30682061105a2053304c3045403e40380031c02b8025401f0018e012a00c600620000) else (0x18d016c0ae054009e2007102480c0040019008803a000fa07403881b80b805002681040610007f83f01c20da06c035019e0cc064f102680f005a0290100064023c0c1d40e607201a80cc06490037014007c03701780a4040019008803a000fa074038817005a02000e80680237808c02dc10007902c00dc0400190046e02f00f806002f013008003e0160075701a007603801b80c005e02d014803a000f207603a016007002000c80580292003801680a404c02000e804401c008bc04a010007903b01c4070030014809a000fa071037014007c03b01780b401d2808c02600600290130080032016008de02300b704001e40d005801b80800338409e03e018007c02c0110070022aa014009e03b0180074032011004d001e00c003e01d00a004401c00baa811c01d808003a01a00c804400dc40bf04b810007f03380f806002faa812e01f00dc05e02a014804400955025003801800a404c024008802b8817808c02000f206101000640110007903081780a004901480800338007903881b80a004101f00f0053780b003e010007c0320160070022700ea03001680a804001d00d00325811c01800b405402000e80680198004101f00f00520260120064023c4096047006002d010007400b5500fa07102680c003a019008f1007c01f00e806402200e0045540e200f806002f01680a402355038811e01f007c032011004d54088014009e02d01480800232e037013c07c03701780a402355023005801b808003200a0044780fe06101d808003e01d00b46013005f02b80dc04001900a7903881840bc04901000640110007903881240600290100066a00600290130080032016002f102fa06801800a40400190047d03a01c40dc06102680f00618004101f00c003a01900b0022c208003e81e80b802000e806a5e05801800a404c02000c80227407f03580f807602d00d4d816c04101d80dc04c0169400dc060029012006400f8d03880fc05c01c40620119701fc0ce03701800bc0556004001840aa05000e8067b015a0aa050027413408c8e017007602000f80740191c01d808003a019008802ee007d03881b80d005001847013806102d80ec03a019e2047808201f00d006401d1c02680ec04001d00c802e3005801b808003e01900a5f010007d03a01840b603b,0x1a1919da197618f9187b181917c0173616b9163b15bf154214c5144813ca134d12cf125111e2116f1100108d101c0fa90f360ec50e550de50d760d060c950c250bc10b5b0af70a910a2b09c5096108fb0897083307d1076e070b06a7064505e2057e051a04c3046c041503bc0365030e02b80261020a01b3015c010500ae00570000)) else (if page < 24 then (0x11e030813c07c02000f806801d9a0c50608274134099bf40ac05401c4062011b002000c205e02e01400332803c8124060029012001f5707140a204f008df010007d03a01c40d603c015de010007d03c81c40ce038013f1410007903a01c40ce03e01d80e006e02faa8111037017807c030017808003e01900700138810006082823006102480a404001d00cc001f20f607a03a01c00d6064031758197438a0cc0645e025008003c81d80ce030014809a000c205e028013405a01d00cde02e00f807803b010007c03a00e0064001c20de06e032418a0a0d6065d0e2819758197438a071028813f58197438a051027804620050018007402200e0047f03c81c40920370100064028011d6065d0e28017e817c0bb0550268075c20de06e036019e09f048eb032e871410b8d8bf20b6057010407f740b6057010407f9781740b6057010407f7804001f40f206802c00e32418a0b805802a414c0a480030817809e04901800bc040019008eb032e87140c2051027c700b802000e8068019ac0cba1c502ac600b00380100064028007e203fc1c20c10507803801800b405402000c80580220058c01e40aa037010007c03380080034010407c03b01b80bc052008dc06d034019c0cd06202301159701740ae05600afc81a00ce04f02480f806e030017809801d7e814a08501600a3e01c00d4064030414009f04c82501116e08003c819407803701900c0052014e2030010007903281040600299700f807603001780b404c00eaa81c409702140dc03e01800bc01d6e0a004f8264110085aa811e01f00dc05e02000f8068014004e203cc15a09f045df80e203cc17be60bc05b82a413a085e203e81780af04d022eaa047c0dc03e01e00c005e02d0150046ec1600ad055029011955009e02f00780122007102680bc05a020008803bb01820ad05502a6e008003881b80ca0450186af0b803f8100071036014008a030017d8010006102a814008a020,0x162d15c91580153414dd1486144713e3137f12f4125a122a11d31162112310b2104f0fd30f7c0f4a0efe0eb20e5b0dec0dba0d710d1b0ce90c9d0c610c150bbe0b680aeb0a9f0a550a2309cc098f091408bd084007dd079e071506d6065905dc0578051404a1045803d8039b0369032002d60256020d01ce016a012e00d700570000) else (0xe205e40d00300148080032008e203d817c0af054825aaa071023c05b01f007c03201100255408880f807803701780b40540110057101bc09f04d025811d55022005002480c005a020008803a2006102480c00320110074a023009801b80c005202600f80640237e81580a802080c4023c407982f4039c407d02f817808f045ff03f41f40f807a038019a0c005e0277e41ec0f407883241800b8008c041f20f10600046f008003f81e40c205501c00def008003f81e40b005501c00df8814006002000fe04101058010006102f01540a0020aa81c4097047807c030017808003e0110070013880ff05fff83cc1dc0cf05f027ee8037817c0bb04f8258038018c680de06782f813e096017007358197438a16004001840bc05802780837015a0a004e8250123fe0fc07d03e01ec0e006f033c1800bebe02000fa079030813405bac09e04c025c1132c01e00bc05a02a00880163c03b017808003e016005c780c205e01f00ec03e01d00b5d004801b80a004f01f00dc05e02901000671a02b813c04101fdd00480042e8026003174013c01eba009c00e7f03f01f20c0008dd02d3808ae916a4045748b4e09e011007aec13e09b0430213f819c0ae03881bc0c95c08003e81c409e03e01d80c005e02d008c001f40f205701b8080032014b802000e206e0328140061400780300168074034019008803a30079030808003201600479030817807c037014807c0320110075c010007903881b80a0030014fe833414009d04a0246f017007c03b010007c03a0140074400c204d018008003a0110077f83781a00cf065031815e0918003081780b805001e008003a01a00a70837017809d04d0266800c003c818408203e01e00825006801800bc052011003e8033c15e0ad0488230111fe0cf05d82bc1520a6048c001fe0c105e02dc14004080030817809203800c8050023f40e206e03401400600290130022b810007203881b80c805002680f806e02f016804801c004,0x1670160c15c2154f14cf1485141213bb133d12f112c1127711fa1197115a10f61092103b0fe40f4a0f270ede0e780e120d920d490ccc0c750c390be20b8b0b270a9a0a5b0a360a1109ec09c7098b09660941090208c6087d07f30790073906ca067305f70593054a04db047704140397034e02ea0293023d01e70190012d00be0000))) else (if page < 27 then (if page < 26 then (0x38187102f008003f81e40e205801f008003e0198e01840aa03c0100074034014e2047410007f02d80f804001faa817903a01600780380190080032014006802a5c07101f00bc0540260074001f40e806102d80f807602000f805b880ff079830409d2e03700f805e02a01300478183f01e607d03881b40cdabc38817d06d03581a808003e81e40bc058010007c033c0cd5e5540e203681ac0d404001f40f207203881840bc02000f8077c01c00ce06402400a204eba409e04c0240082021ba409e04e026008202100c55408c017c076038010007c03601900a00471b17442500b605401a006002f0126f02f814009f04d021eaa07101700ad0548244110005be05b82bc15a0aa054823b880fa05782b4135fa0cd05e02b41540a40465d204f0270130090010ef02dc14009f04d023bf01e00e406e034019a0c40560233880fe07e03e01c00c10505540e204440e205001800a404001f00c80462007103080c004001d008803000fc408f00f804001f00e804400fc404001e40d006101800a4048019008f101820b00506b034383f41ba09d04001c40d006102c00c005a020aa811002800c00400170088020009ac0cba5540e2844009e0300148080023400760300100074032011007002eaa071025c12801800bc0520110037e83e41ec0e8060f141ec0b805b82c814c096e2050018004101e00c004100070836019e09f048f0307801c3880f105702b4153abc1e60e003c81680b2054e203041700b004f0270130090c105c02b41520a604455409601b007803b01800b4018006e406282b01500a5ed05882b815608ab801f40f207102780c005a029e200fc03f55008a01d008803400d1c030813407802d01000740337004001e40e204f02480c005f2c03e813406002d01500767407f03580f807803b017806a8208003c816009203801800a40115008003c812407003001480800333704c00dc060029013007c032011ff07083601a00cf0608283880bf057d540e2030008203e018007c032011004fb02f816e0a604b00db5784781c00d402a013c07c02000f805801d740aa811e05d827413603e0100058022004aa8110028013406002000f8064022008,0x18d2183817d4177016d6167f160215c5156e151514611386133012e4128b11fe118b114210dc108610490ff30fa70f5e0eee0e970e0a0d990d350cb70c870be00b6d0aed0a7e0a0b09cf0978092108d708b20875081c07b8076f06fc06c00684062005fd05b1054d04e90492042e03bd034d02dc0286026301e3019a010d00800000) else (0x1dac1e60f0062830415808103c81c79018a0c105882bc14b740130090020808758197438a0cf0580280132091e281f40dc06b01f00f007603701800bc01d74813c09c0480104043b00c90548280132094ba409c04c0240082021f804001f40f206102f01700ae05001bdf810007f03881780b604f01f00ef880ee06482bc142091044e8033c19a0cb06282801320910426f03581a00cc05b028013e09c04c024411c0880427883341760b0056821b880ee05802bc13e084dc05d82dc1520a004e82641099e0c9056828013a0910440212f01760b704e8268132091e406a033c18a0b00548280122084b0009e048013c05e00f0026783341400910460220109760b704e8264122084de06782f81760b7050027c109abc1e00da06b03500e1740130037011005c014004de06782f81760a004f82641099209104502271a15f826c12e09402d815c0a804201b809e04501f00e006e030017e8033c1600a00488230109c407702c015e08e0425d004e02600c2021e203c419e0af05002471b15541e00ae03800bb5815541fc0ce03f013abc13e08f0427602ec1600ad046021b3c13e08f0424001fe0e406a033c17c0b7d006682c0140099048823b3c12208f04257e2aa804ac015541200120086782bc11e0848a0430213c01a00c005702a01400910470223f41f40ec06e02c015a08ced60e106f03401800a004001f40e206e028013408203e0187141ec0be05c02dc1640a6e284e80fa06b01e00ec06e02fbc02000f206502c01140717004001c40d604f02680c3e81e80e206c03081780a002000eff83f41820b004f82662005001780a40400110070022c008003081780b005000ec001840bc05b02800ec04001d00a6002000a004101e00e00600200088038011c408f01840b601f00cf101fc0c105801f80f005a02b01523809c03901840ac03b016808804001d00c80500240110030013880fe06082c00fc061014807b8808003c81a00b00290100064028008bc02000f207603a01840700198e01f40c203c0100074034014,0x173916c6167d163e15d8154d150114b8146c13ef137e132712b7121311ca1180111d10ba10640ff40f9b0f450efc0e990e4d0df40d910d620c870c310be70ba80b5e0b120ac60a970a4e0a1f09c809720943091e08df08b0088e081e07c8070706b0064c05f5059e052f04e60482042b03bb033102e7027601aa014600c800640000)) else (if page < 28 then (0x1fe0f3070833817c0ae04fff03cc0432807983c416209103c81a8080037017fc03b01b80bc05a0290070023cc1780b804482178419e0bb050027c12c091de06d02e814009f04e0238112087de06b03401980a004f82701300910470234110084e283cc1c20d005e02ec14009f04e82478a0f807983841a00b7058828013e09c04c8247cc1780b80468217cc19e0c5058028013209104771419e0cd056828013e09d04c82478a0f8079838417c0bb050027c138091c003f81e40dc05e02080f807803801b80c3e01e60bc04e82040fe041f306002701300900108047880fa07082bc13e09d04263405d02b815806e01f00ec064030017806801d8d016c0ae05602a009204501f00ec06002f0077e03cc1c20de067833018a0a004e02641097e01e60c104d026411606e01f00ec06002f00e003b8a0fc07983c01c00cc05602a0138080037018009e021008f9838017409c01d0084023e60c506082f815e0a004e8264081f00f307002700f0021008f9838016c09c01b0084023f00f307003201820a805002641280900427141e60c105b827c133bc0d605b028013e09d04c02381179701e60c104f80e8039a1c1fa0f305e02740e206d016f983781820a004f827413008e04200d8031e60e1062830413e09d04cf982f813e09d04800e8021fa0e106c033c1920a004fdd004f0260082021f307802781300700208087880f30568274132091f3056027813a04101e8087cc19e0c5058028013a091fd07983c41c209de1064830415209d04cf9830013c09801080475783cc1c0060ba00dc06d03041740ad04f02740310007e83cc1820ad04e8264081fa0f3070830417809df305e02b415209904a4001e60f1062830414009d04c8103cc1c009e04e02400439701e609e04e0100043e60c004f0270120040010e5d0e283f41e60e1067833014009e04e026412374013c09c02080872e87141e60cf06602b4140099048dd204f027008202100cf9833c1980c5050026412208c04276b0a003cc19e0c005e02b8158084040013c08203c01c00c005e028cba1c50b803cc100079038813c06002fd5e0fc07c03cc1e00d0067831418008904001c40dc06c02a014008203c01800bf8a0f3078030017a0ae056027412208804001f40f207102080c005fe60ba05c02b808203f0178070031fe0f307802b80e206c027813406002f01680a801c00b,0x1af51a9f1a7d19ff199e1962190c189c17f8177a16e216a6164315d2155414ca1474141e13c7132d12931209116210a3104d0fdd0f870f310ea70e5d0ded0da10d3b0cb10c5b0c050baf0b700b1a0ad00a7a0a2409e8099f0956092408b1084d080407bb074a070106b5065f05c50586051304c70457037c02fc01fa012100b10000) else (0x7c03cc19e0cd050027812208e03c0104050021fc07c03cc1c20de06803341900a0048810407bfe0fd07083781a00cd0507e03cc19e0cd057027812204101f00f0070021fc07983841a00cd06002b813c080038810407c03c01c00c0043c5c1f80f80798300100071027812408203e01e00e006002ffc079838419e0cd04f02440e0041010f9838019e0ae0208087cc1e00cf05702441080410188087e01e60e005c028013e09d04c821ff41e60f0077037819e0c005d02d815c09f04e8244108021f3077037819e0c504e824411c08d0427e83cc1e00d0067827c13a09b04b824411c021f3067832414c09f04e8264122084010e802dc14009d04c824411c08804279838015009e02080a0043e60e005b0278082036010f101e6021bf20fc07c03cc1e00c005702000dc04101f00ec06ffe0fd079838417809dfc07c03cc1e00e005702a0138080030816009e0370108047cc1c009c04c0240080021,0xadf0a4809b1095b08c407f9073806bb06720602059204d4045703c0034302d3027d02270204015d011400560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1814 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9110 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x10800000000a000000000014002400001000000000000020000010200000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9111 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9111 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9111 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9111 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9111 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9111 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9111 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9111 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9111 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9111 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9111 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9111 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9111 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9111 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9111 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9111 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9111 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9111 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9111 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9111 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9111 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9111 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9111 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9111 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9111 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9111 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9111 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9111 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 22, refAt (1792+i.val)<9111 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1814) : refAt i<9111 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he21_25 : i<1600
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
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9111, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1814) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9111, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1814
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x127870e8049e01020127809b8049e0bb6012782ea8049e06d2012787048049e081e012781eb8049e051a012784298049e0ba6012786fe8049e06fa0127852e8049e0bae012783538049e024e016186af805861a96016181538058619a60dc48093c0584024f0e090093c2974024f0dfd0093c3874024f07c50093c0204024f012700d9c05ec036703d700d9c103c0367013700d9c36bc0367036900d9c0a340367085300d9c386c0367071700d9c19bc0367037d00d9c1d2c0367066100d9c1974036705d500d9c176c0367081b00d9c1de4036707e900d9c0f1403670e1500d9c0acc036702b100d9c0ffc03670def00d9c334c03670bc500ad405ee0bb2017b82ea805ee0bae017b84bb805ee138a017b80bd806ce09de01b3812d82b1202f7026300bdc097c09e5015b85198056e0282015b80a78056e042e015a80b0c387402c3008100b0c04dc02c3012700b0c176c02c305d500b0c0da402c30e0900b0c103c02c303d700b0c0a3402c3085300b0c174c02c30dfd00b0c1f1402c30e1b00b0c1c5c02c3066f00b0c0df402c3074b00b0c198402c3065d00b0c2f7402c30bcd00b0c102c02c3033f00b0c357c02c307e900b0c349c02c30a3300b0c0f1402c3027300b0c385402c30d2900b0c0ffc02c303a700b0c238402c30cdf00b0c0aa402c30bc500b0c050402c3014f00b0c085c02b7015b00b0c12c402c304c100b0c127c02c304d900b0c137402c300ad00b0c07cc0fe5015b82ec8056e0baa015b82eb8056e12ee015b84e28056e0276015b825a8056e158a015b82628056e094a015b80568056e03ee07f2809dc1b6c027705f1009dc1c4c095101378093804de0bb6013782ea804de06d201378704804de081e013781eb804de051a01378429804de0ba6013786fe804de06fa013782eb804de1bae0137837f804de179a0137819f804de1be207e88093c176c024f05d50093c0da4024f0e090093c103c024f03d70093c0a34024f08530093c174c024f0dfd0093c0df4024f05d70093c0eac024f097f0093c1f0c024f08410093c1da4024f033f0093c0c9c024f037906b3402061c120081838b802060cde0081870e8020606d2008186fe8020606fa008182078020607ae008183a5802060cc20081832e802060cb20081832a802060ca2008182f2802060bc6008182ea802060bb600818093802060102013781d5804de101a01378420804de06b2013781bc804de10a6013786c7804de19ca013783b48174a010301270040c3824010303d70040c04dc010305550040c1c3c01030db10040c198c010304dd0040c11dc010309a10040c17a401030081009dc1b7c02770641009dc11240277097b009dc09bc1abd0137809b804ee024e013b8704804ee0e2e013b8337804ee1bfa013b870e804ee0f8a013b852e804ee07ae013b82ec804ee0bae013b82ea804ee0276015b823a8056e09de015b83688056e09e6015b826d8056e0102015b803d8056e01b6015b80ff8056e04be015b82f48056e02f6015b80f88056e088e015b822e8056e0c82015b855c8056e0b3e015b81b88056e04de015b81f281f8a02770137009dc049c02770e09009dc1c5c0277066f009dc37f402770e1d009dc1f1402770139009dc02040277007b009dc04ec02b7016100adc098c02b700db00ad40586024e0161870e8058606d20161838b805861bfa016183e2805861c12016182078058607ae016182ec805860bae016182ea805860bb6016186da805861aa20161822d8058612f6016182cf805861a62016182e98058606e201618137805861ae60d2680adc151402b7071700adc050402b7021700adc01ec02b7008100adc382402b7066f00adc0da402b70dfd00adc0df402b70a5d00adc28e402b703d700adc362402b7003500adc388402b7065700adc137402b7045f00adc112402b7064100adc194c02b7092900adc1ecc02b7026f00adc357c12e5013b838b804ee1bfa013b83e2804ee1c12013b81eb804ee0e96013b84b1804ee0876013b8228804ee0cae013b86bc804ee1b22013b82cf804ee17ca013b840d804ee06e20d72801ac15dc006b0545001ac0504006b0243001ac08cc006b0217001ac0544006b0e09001ac19bc006b0a39001ac1034006b03d7001ac177c006b0403001ac1774006b05db001ac07fc006b0035009dc2e1402770abb009dc226402770bf3009dc2fc40277067f009dc26740277067d009dc1b7c027704f7009dc25d40277017b0691404e60a8a01398234804e608de01398239804e608ee013980ff804e602f60139806d804e604c6013980f882ae2026f0127009bc3824026f0717009bc19bc026f0e1d009bc0da4026f0dfd009bc0df4026f07c5009bc2974026f040f009bc1034026f03d7009bc1d2c026f0661009bc1974026f0659009bc1954026f0651009bc0fa4026f0139009bc04ec026f013700adc01bc02b70c3f00adc28ec02b7076f00adc11d402b7046900adc11bc02b7047300adc11dc02b7065700adc214c02b703ff00adc049402b7015b00b0c05ec02c3057700b0c07c402c3065b00b0c2f9402c30b7b00b0c1a1c02c3065f00b0c06cc02c30d8700b0c2b1c02c30d5f00b0c36140db9012787048049e0e2e012783378049e1c3a012781b48049e1bfa012781be8049e0f8a0127852e8049e081e012782068049e07ae012783a58049e0cc20127832e8049e0cb20127832a8049e0ca2012782f38049e0bc6012783048049e1272012783208049e1c36012780ac8049e1c4e0127870f8049e02fe012787148049e1c56012787128049e07d20127809d8049e00de012783b78049e0de2012782318049e084e0127823a8049e08d20127823b8049e07fe012783278049e185e0127864c8049e024e016185408058617920161832580586046e01618564805860b6a01618690805861a5e0161857a805860612016185228058607b601618165805861716016183248058602c2090d80b182436079a090c8715c38241c5709390715c34c41c570a5d0715c0f5c1c5705430715c15141c55) (ReplayFast.packedGroup 3 0x1b380b0806ce1a6601b386f6806ce0c8a01b38713806ce02f601b38714806ce0c8201b3870d806ce0cde01b3851c806ce0e9601b38330806ce0cba01b381f9806ce054601b386fa806ce178a01b380a0806ce036601f78710807de02fe01f7845f81212036704ef00d9c324c092101618704805860c1201618146805860e2e016186fe8058606fa016183e280586081e016181eb805860bae016182ea805861b5e016181bb8058604fe016185e6805860eaa01618402805861bce081a8093c3874024f03690093c3824024f040f0093c0f5c024f00810093c0a34024f08530093c1774024f05d50093c176c024f05d30093c04dc024f012700b0c167c02c3037100b0c2b4402c30e1100b0c35cc119d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b38093806ce1ad201b386fe806ce06fa01b382ee806ce0bae01b38304806ce0f8a01b3838b806ce1a4e01b38133806ce0c3a01b381ae806ce07fe01b381e0806ce14ba) (ReplayFast.packedGroup 0 0x1b38704806ce081e01b3870e806ce06d201b381eb806ce010201b38146806ce10a6))))
def a0 : List (Nat × Nat) := [(26,0xf307083781a00cc06002000fa079038810407c03c01800bc04201f), (64,0x3cc19e0ae04f0244082021), (147,0x3cc19e0cc0570244082021), (155,0x79838419e0cc04f8270122021), (156,0xfc07983c01980c005702780f204f02080f807801e), (157,0x5c01f80f306602b0100071037013c09a030), (173,0x7e03cc1e00cc06002e815c0ac04001b809e04101f00e006000c), (176,0x1f00f3070833c19a0ae04f8274122021), (189,0x1f80f807983c0102041), (217,0xf306c833c15c0a804c8244082021)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdfd00bfc387402ff015700bfc04e402ff0d3700bfc020402ff037d00bfc1f1402ff0e0900bfc297402ff03d700bfc1d2c02ff066100bfc197402ff065900bfc195402ff065100bfc315c02ff07df00bfc1f6c02ff03ff00bfc05fc03ef0d7100fbc35ec03ef02a700fbc193c03ef0d2900fbc0a7c02b5017f81eb805fe1bfa017f81be805fe1a6e017f83ed805fe0fbe017f8704805fe081e017f86eb805fe0532017f8153834a202b7017b00adc1d2c02b7066100adc197402b7065900adc194c02b7069100adc381c0d0d0157818d8055e076e07c2809cc34dc02730081009cc37f402730e1d009cc0df402730e09009cc0f5c0273074b009cc19840273065d009cc196402730655009cc1944027303e9009cc2f1c027307df009cc1f6c02730799009cc237c0273029f009cc35c4027302a706944023e0a9a008f82aa8131a001f0e090007c19bc001f0a5d0007c37f4001f0e1d0007c1f14001f017b0007c103c001f040d0007c055c001f00810007c2954001f0a390007c003c011f04ef0047c124c011f0543009c4003e1c12000f83378003e14ba000f86fe8003e1c3a000f83e28003e02f6000f82078003e081a000f80ab8003e02c2000f80408003e14aa000f851c8003e0a8a000f809c8003e096a000f820f8003e098a000f82488003e011e000f80078056e03da015b82228056e175e015b8520812fa027305df009cc1774027305db009cc05fc02730e21009cc07ec027301f9009cc258c02730b75009cc195c027306df009cc197c0cb5003580b0800d61bfa0035870e800d60f8a00358040800d614aa003581be800d61c120035852e800d6147200358207800d607ae003583a5800d60cc20035832e800d60cb20035832a800d60ca2003582ea800d60bb6003586ba800d603ee003582a6800d6006a01398320804e60ba6013981b0804e61c4e013981bb804e602f601398313804e6076e01398337804e60272015b80428056e00de015b820c8056e0842015b820f8056e0a8a0e20809cc05ec0273054d009cc11d402730469009cc11cc02730545009cc04941c4100358040800d602c2003580fb800d60a9a003583a5800d60cc20035832e800d60cb20035832a800d60ca2003586ba800d619ce003582cf800d60bb6003586fe800d61c3a003583e2800d60bba00358704800d614ba003583ea800d614aa003581be800d607ae003582f3800d60bc6003582eb800d60c12003581b2800d606e2003584c4800d6191a003584bf800d6036600358337800d61a5200358466800d602b600358131800d60b4e003583cb800d6118a00358690800d607d20035801a804e6027204748131c37f404c70e1d0131c1f1404c707210131c020404c708290131c382404c7066f0131c1d2c04c706610131c197404c706590131c195404c706510131c35d404c70ce70131c167c04c701610131c295404c70a5d0131c103c04c703d70131c176c04c708370131c167404c707cf0131c36c404c70ca50131c1d4c04c70bc50131c00d404c70139023a400d61c120035852e800d61bfa0035870e800d60f8a003580bd800d60102003581be800d6010a0035820c800d6084200358211800d6006a041e80fbc106c03ef008502354056e1c12015b852e8056e1bfa015b870e8056e0f8a015b80bd8056e0cde015b80408056e0e96015b83308056e0cba015b832c8056e0caa015b83288056e19ce015b86ba8056e02c2015b852a8056e06fa015b82078056e0bb6015b81e28056e04ee015b81598056e194a015b83a98056e0c8a015b84218056e178a015b83b78056e07fe015a80b0c176c02c30dfd00b0c387402c307c500b0c177402c30e0900b0c297402c307d500b0c020402c3037d00b0c0f5c02c3074b00b0c198402c3065d00b0c196402c3065500b0c194402c3078d00b0c058403ef07b300fbc0d9403ef012700fbc35d403ef0ce700fbc170c03ef059f00fbc0dc403ef01b300fbc34a403ef06e904d4406ce066a01b3813581fb202c3008100b0c382402c3040f00b0c0f5c02c3064100b0c17a402c3016100d9c24e40367058d00d9c10740367008500d9c022c0367046f00d9c2b7c08a9016186fe805861c3a016183e28058601020161852a8058606fa016187048058614ba016182078058607ae016183a5805860cc20161832e805860cb20161832a805860ca2016182ea805860bb6016182e98058606c2016187138058602f601618093805861aea016186738058606ee016182e1805860c4e016186088058611da016181db805860e5e01618337805861b6201618652805860dba016183a98058607d201618322805861c460161823980586010a041e8093c3824024f078d0093c37f4024f03d70093c1d2c024f06610093c1974024f06590093c1954024f06510093c0c8c024f0d4d0093c18ec1ae1008186fe802061c3a008181be802061c120081852e80206081e008181eb802060bb2008182eb802060baa008181b4802060102012781468049e10a601278093805860c12016180b0806ce036601f78402807de179a01f781a3807de1aae01f783aa807de0f1601f786f9807de06460de480d9c38240367012700d9c182403670e1d00d9c0da40367040f00d9c0f5c0367008100d9c0a340367085300d9c37f40367037d00d9c06cc03ef075500fbc09d403ef0d2900fbc0a6403ef0df500fbc18d40fb901b38704806ce14ba01b381eb806ce1c3a01b381b4806ce010201b38093806ce02c201b38146806ce1a6601b386f6806ce0c8a01b38207806ce10a601b386b4806ce1bfa01b383e2806ce06fa01b38713806ce02f601b38304806ce1c5201b38320806ce1c3601b3838b806ce0cde01b3851c806ce0e9601b38330806ce0cba01b382eb806ce0bba01b38693806ce04ce01b3830e806ce06ba01b381ff806ce036601f78659807de074e01f783ef807de1a9a01f781e6807de178a01f780a0807de02a601f780bf807de096a01f78262807de097e01f78248807de012a0b1a80bfc388402ff017f00fbc22fc0909) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x36500a9c05fc02a7032700a9c191402a7014100a9c054c04d702170135c07dc04d7064f0135c25c404d70c3d0135c35ec04d70dd70135c0dc404d701b30135c34a404d702a70135c1f7404d703cd0135c098c04d7065b0135c2f5c04d701f90135c197c04d706df0135c354404d709a10135c2d2c0ced0263832b8098e12ce026384b28098e16fe02638297803f203f3074b00fcc177c03f305d900fcc175c03f305dd00fcc175403f305db00fcc196c03f30bdb00fcc277c03f3065f00fcc1b7c03f30d5100fcc346c03f301fb05ba407de0cde01f7852e807de0e9601f78330807de0cba01f7832c807de0ca601f78347807de02b601f7832b807de040601f78100807de03fe01f785ed81d5a02ff) (ReplayFast.packedGroup 2 0x2a70e0900a9c37f402a70e1d00a9c00d402a7015700a9c19bc02a7016100a9c04e402a70d3700a9c176c02a707c500a9c177402a70a5d00a9c1f5402a7008100a9c295402a7037d00a9c103c02a703d700a9c1d2c02a705d900a9c175c02a705d500a9c05ec02a7008f00a9c003c02a7064100a9c182402a7))))
def a1 : List (Nat × Nat) := [(7,0x7e03cc19e0c005702a013e04902080f8078021), (26,0x79833c15c0a804f0210082021), (64,0x1e60cf0570244082021), (71,0xfc07982e808203d), (147,0xf306f033c17609f0480210082021), (156,0xf306782e815c09f042010407e021), (169,0x7e03cc19e0ae0540210082021), (171,0x1fe0f3070833c18209f), (173,0x2fc83f01f00f307803001740b605701b808203e), (176,0x3cc19e0bb05702a0082021), (217,0x3a01b00d00678324132087), (251,0x17e438a0fc07983c01800ba05b02b808203e), (252,0xcba1c50b803cc1e0080037813c090030), (305,0x65c09b02e816c0ae05400f8070016)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b82ec8022e0bae008b82018022e0baa008b82ed8022e0b92008b80a98022e06ee008b845c8022e0ba6008b81f58022e0e12008b81b88022e0e06008b80408022e0c9e008b83298022e0d1e008b83488022e0cae008b83438022e0cb6008b85ed8022e13be008b832f8022e0dbe008b86a88022e1342008b833b8022e0cc6008b812b8022e0aee008b80f88022e0aa6008b85f78022e0d9a008b84ce8022e04820d1e8040c30f401030c390040c01fc187500358207800d60e96003582ec800d60bae003582ea800d60cb6003584ef800d60cbe0035836f800d61aa2003584d0800d60cee00358331800d61afe003582bb800d603e20035809d800d6048e00358366800d60ab2003582a98126a001f0e090007c103c001f0dfd0007c1d2c001f06610007c1974001f06590007c1954001f06510007c1764001f05d50007c176c001f000f001ac19cc006b0717001ac00d401030bcb0040c020401170a490045c35d401170ce70045c17240117059f0045c022c012705d30049c23b401270af10049c2ff4012702790049c1a74012706eb0049c1e340127031503614022e1c12008b80078022e0ce6008b838b8022e0e96008b83308022e0cba008b832c8022e0caa008b83288022e0102008b86738022e1aea008b85248022e1bfa008b81b88022e1b56008b848c8022e062e070c8040c1d2c01030e090040c00d401030bcb0040c003c010306730040c1c5c01030a5d0040c103c01030dfd0040c0f5c010305e70040c1784010305d90040c1754010305db0040c0c6c01030dff0040c1d9c01030a510040c17240103059f0040c16ec010305af0040c386401030d290040c0a9c01030bfd0040c191c010306bf0040c1fe4010302770040c0eb401030d170040c3294010302f90372400d61c1200358007800d60ce60035809e800d6027e0035838b800d614ba00358207800d61bfa003581eb800d60bce003582f0800d60bb2003582ea800d60cae00358329800d612c600358327800d6187a003586bd800d602c200358042800d6011600358049800d60b76003582e4800d60e62003586e1800d613b2003586de800d6063600358270800d61c3200358019800d61a5200358153800d617fa00358323800d61baa003583fc800d607fe003581d68186a001f0e090007c2974001f0dfd0007c1764001f05d70007c1754001f0e1d0007c1f14001f037d0007c0204001f000f001ac00d401b7017b006dc05fc01b701f7006dc193c01b70c3d006dc35ec01b70a4d006dc021401b706f1006dc055c01b70125006dc19bc01b70127006dc04e401b7008f006dc036c04d706570135c259c04d709630135c00cc04d701dd0135c25cc04d70bab0135c09ac051b0d510146c13bc051b09790146c1514051b0abb0146c080c051b020103ab409ae0066026b80ff809ae1852026b855d809ae0a8a04f280eec167c03bb05cb06cf4036e011e00db83378036e149a00db852e8036e02f600db83a58036e0cc200db832e8036e0bbe00db82ec8036e0bae00db82ee8036e0baa00db82ed8036e0cb600db85ed8036e17ae00db832f8036e0dbe00db86a88036e134200db806d807760cee01dd83318077612c601dd8256807760a8a01dd82bb807760f6a01dd810b80776048601dd84918077616ea01dd80fd8077603ba087280fbc05fc03ef0e0900fbc297403ef0dfd00fbc387403ef07c500fbc020403ef000f00fbc00d403ef017b00fbc103c03ef03d700fbc1d2c03ef066100fbc197403ef065900fbc195403ef065100fbc176403ef05d700fbc175403ef05db00fbc194c03ef068f00fbc195c03ef065b00fbc2f2c03ef065f00fbc1b7c03ef0d5100fbc268403ef066300fbc155403ef01f70135c339c04d700db0135c0edc04d70dab0135c174c04d7037703134036e0b7a00db82cf8036e079e00db852e8036e0cb600db832f8036e0dbe00db84d08036e0cee00db82a28036e01b6026b83a5809ae1796026b81e9809ae07ba026b8337809ae1b12026b810b809ae0282026b86c1809ae0b86026b86cf8362a03ef0e1d00fbc020403ef000f00fbc00d403ef065300fbc195c03ef065b00fbc197c03ef06df00fbc268403ef066300fbc155403ef0e0900fbc297403ef067700fbc151403ef074b00fbc198403ef065d00fbc196403ef068f00fbc175403ef05d900fbc37f403ef07c500fbc175c03ef0d5100fbc036c03ef0bcb00fbc05ec03ef037d00fbc055c03ef012700fbc04e403ef066f00fbc050403ef021706c4405fe1c3a017f8040805fe001e017f801a805fe1bfa017f81be805fe0f8a017f8704805fe14ba017f83a5805fe0cc2017f832e805fe0cb2017f832a805fe0ca2017f86ba805fe1ae2017f80ab805fe024a017f8093805fe0272017f80b0805fe0c9e017f80fb805fe064e017f83cc8237a02c30c3d00b0c022c186d012582de804961c12012582078049607ae012582ee804960afa012583d9804960b22012582c4804960c620125841380496173608c8801ac37f4006b037d001ac3824006b03d7001ac1d2c006b0661001ac1974006b0659001ac1954006b0651001ac1794006b05e3001ac0eac006b0153001ac1f0c006b080d001ac35d4006b0d71001ac0c6c006b05bd001ac19bc006b0351001ac25fc006b0e27001ac0dc4006b0641001ac296c006b05e9001ac022c0839000f80408003e1c3a000f87048003e1bfa000f83a58003e02c2000f801a8003e0f66000f849c8003e1796000f83208003e0cae000f84b38003e0bd2000f83298003e12c6000f82a68003e083a000f83278003e024a000f80428003e0116000f83788003e08aa000f80ab8003e001e015382e783812006b0081001ac37f4006b0e1d001ac0df4006b0e09001ac103c006b03d7001ac1d2c006b0661001ac1974006b0659001ac1954006b0651001ac1794006b05e3001ac1754006b05db001ac00d402a7015700a9c19bc02a7015300bfc0eac02ff080d00bfc0d4402ff097f00bfc389c02ff084100bfc174c02ff037900bfc0dc41ae1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7986cc801e619aa0079832d801e617b6007985e5801e60df600798496801e60cbe00798320801e60ba60079836f801e61aa20079838f801e61c4e007984d0801e60cee00798049801e60c9e0079861e801e618720079803c830da012709a10049c198c012705770049c095c012701e70049c1d2c012706610049c1974012706590049c194c0127068f0049c1a44012706870049c150401270af50049c2fbc012702370049c28fc10e9008b81eb8022e1c12008b80078022e0cea008b86fe8022e06fa008b81db8022e0ce2008b838c8022e06a2008b84208022e07ea008b86468022e0f8a008b84748022e062e008b818a8022e07d2008b838b8022e081e008b83a58022e0cc2008b832e8022e0cb2) (ReplayFast.packedGroup 2 0x1e60e2e00798704801e6001e00798338801e60cea00798207801e61bfa007981eb801e60e9600798330801e60cba0079832c801e60caa00798328801e60bb2007982eb801e60baa007982ed801e60f8a007981be801e6076e00798474801e60e32007981f4801e6062a0079818b801e607fe007981a8801e6191a007981f9801e60116))))
def a2 : List (Nat × Nat) := [(7,0x7982b8082021), (26,0x197438a0fc07c03cc1e00cc06082e815806e02e013c090030), (60,0x1e60e106082b813c021), (64,0x5d004f0260120021), (73,0x38197e438a0fc07982e816c0ae03c81c40dc06402c014009203e), (169,0xff07e83cc1c209d), (176,0x5d004e0240082021), (238,0xf305682a413a099)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x653003cc2c9400f3068d003cc195c00f302f3003cc277c00f3019d07014019e006a006781eb8019e1bfa0067818d8019e1c12006780078019e0cea006781c18019e0ce20067851d8019e0fbe006783ed8019e081e006782f38019e0bc2006782e48019e054e00678033801e60b760079814c801e613b20d288033c0f5c00cf0dfd0033c382400cf000f0033c19d400cf00350033c0e0c00cf031b0033c19c400cf0a3b0033c1f6c00cf02a90033c1f0c00cf03ad0033c0ecc00cf07190033c0ffc00cf08510033c055c00cf074b0033c175c00cf05d50033c201c00cf0067003cc110c00f30447003cc10f400f3043b003cc111400f30c3b003cc112400f30577003cc154c00f300dd003cc193c00f30b25003cc194c00f30441003cc195c00f30939003cc196c00f309df003cc36fc00f3065f003cc067400f3054100934019e07ae006786fe8019e1c12006780078019e0cea0067801a8019e07060067818d8019e0ce20067851d8019e0fb6006781548019e0bbe006781538019e1196006781e88019e0fbe006783e18019e075a006781d98019e0e32006781ab8019e06a2006781ff8019e10a2006780ab8019e0bba006782ed8019e0122006782598019e1b4e006782748019e09d6006782618019e09ce006780198019e0cbe006784bd8019e17ea0067806e8019e0cb6006786948019e15020067832b8019e053e006782c98019e0c82006784b28019e0c12006783f68019e0252006782978019e0e42006783ea8019e170e0dda801ac1c5c006b000f001ac01e4006b0d9b001ac00d400cf00670045c022c027f013d009fc2824027f0471009fc01fc0885013d83a5804f60cc2013d832e804f60cb2013d832a804f60ca2013d806d804f6010e013d8048810e201b70acd006dc020c1595008b86fe8022e075a008b82e48022e1c12008b82078022e07ae008b86ce8022e1b4606e48033c13ac00cf04230033c021c08ed003586fe800d6011600358384800d61c12003583d9800d60c12003581f5800d60e2e0035803c800d61b36003582e4800d6001e00358338800d60cea003581eb800d60e9600358330800d60cba0035832c800d60bb2003582eb800d60baa00358203800d60ff200358033800d6027a00358327800d60ca600358347800d60cae0035832d800d613be0035832f800d61aa2003586d3800d601b6003580ff800d6035a003582dc800d6027e00358198800d607c600358179800d60dba0034809fc16e4027f0e09009fc19c4027f0dfd009fc0f5c027f0329009fc0c54027f032d009fc18dc027f03e3001a404f60b92013d838b804f61bfa013d81eb804f60bb2013d861e804f61872013d8040804f600fe013d82cf804f60b76013d8523804f6149e013d835b804f605be013d86d2804f6062a0330806dc003c01b70079006dc022c01b703eb006dc37f401b70709006dc019c01b70717006dc382401b70671006dc1d2c01b70661006dc197401b70659006dc195401b70651006dc176401b705d7006dc175401b706df006dc354401b70da7006dc2b0401b709a1006dc097401b70c31006dc19dc01b7064d006dc15dc01b70125006dc193c01b7068b006dc194c01b7068f006dc035c01b701e9006dc195c01b701ff006dc362401b709df006dc083c01b700db009ec2c94027b0329009ec14d4027b070d06704036e0e9600db80458036e07d600db87048036e0c9e00db83298036e0cae00db84ef8036e17a200db838b8036e00f200db86cd8036e0b9200db80078036e0ce200db833a8036e1bfa00db81eb8036e0cc200db832e8036e0cb200db83e18036e180e00db81f48036a024b0c3d0092c021c187100db832a8036e0c9e00db83458036e0d1e00db83488036e01ae00db804a8036e03d200db80ff8036e1ab20ab28033c1c5c00cf0d9b0033c172400cf0e090033c19c400cf06750033c103c00cf0dfd0033c0f5c00cf074b0033c198400cf065d0033c196400cf06550033c194400cf05d90033c175c00cf05d50033c0ed400cf06a90033c214400cf0d9d0033c301c00cf03e90033c0c5400cf03f70033c020400cf064f0033c194c00cf06910033c195c00cf06870033c196c00cf0bb90033c277c00cf05530033c197c00cf06df0033c369c00cf09a10033c2ef400cf01ad0033c19dc00cf05770033c096400cf0d6f0033c1a0c00cf096b0033c2c0400cf02390033c091400cf02410033c250c00cf0bf90033c019c1591008b838b8022e00f2008b86cd8022e0b92008b87048022e001e008b83388022e0cea008b82078022e081a008b86fe8022e07ae008b83a58022e0cc2008b832e8022e0cb2008b832a8022e0ca2008b82ea8022e0bb6008b83208022e02b2008b80458036e11a600db806d804960e0e0125838180496010201258327804960ca601258347804960d220125832b804960cb6012585e58049617ca0125832f804960dbe012586d3804961582012584d0804960c8601258618804960cee01258326804961ab201258092804f60cc6013d8093804f6076a013d81ca804f60d52013d83bf804f6062a013d8499804f60d0e013d8346804f60272013d8345804f6019e013d80f682daa027305b9009cc0be406590127838b8049e0bb2012782eb8049e0baa0127838f8049e1aa2012780ff8049e03ce012781308049e15ea0127811b8049e0c060127843a8049e01ba0127806b8049e01a6012781fe8049e082e0127847181052024b0e090092c103c024b0dfd0092c1794024b05e10092c0eb40f1d00db86fe8036e0e2e00db86cd8036e011600db84698036e0b9200db87048036e081e00db81eb8036e0bce00db82f18036e0bc200db82cf8036e0b7600db848c8036e0f7e00db84ec8036e062e00db86908036e1b9200db816880cc2011705c90045c38240117040f0045c37f4011703d70045c179c011705e30045c1784011705d70045c1774011705d50045c176c011708010045c18640117059f0045c16ec011703b30045c2044011705af0045c0cb401170d9d0045c0b540fa5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3d70022c0c6c008b03830022c19c4008b0a3b0022c1f7c008b02990022c2324008b05bb0022c1f0c008b03b30022c3734008b05d90022c0eb4008b05d50022c1a8c008b07db0022c102c008b07190022c0d4c008b03510022c0ffc008b08510022c103c008b05df0022c176c008b0d4d0022c34a4008b0dd10022c165c008b0045003cc0cc400f305ab003cc0f9c00f305c7003cc1f2400f30813003cc174c00f30bc1003cc1ce400f30dd3003cc023400f3045b003cc117c00f30455003cc15dc1649004586fe801161c1200458007801160cea0045801a8011602ae0045818d801160f86004581d98011600ce004586e6801160e2e00458700801161b8e004586e5801160a82004581d6801160816004581c18011610a200458338801160bb2004582ea801160bae004584bb801160bbe004582ee801160bb6004581f180116008a00798259801e61b4e00798342801e609d600798273801e6006600798094801e612f2007982bb801e617de0079855782dd2008b03e30022c019c008b0dfd0022c3824008b000f0022c19d4008b00350022c055c008b07170022c3804008b0dc70022c372c008b031b0022c1f0c008b03b30022c3734008b03ad0022c102c008b03830022c1c64008b03ff0022c2144008b06710022c1d2c008b06610022c1974008b06590022c1954008b008d0022c011400f30451003cc116c00f30c37003cc117c00f30033003cc04a400f3064f003cc15dc00f30553003cc2d8c00f3) (ReplayFast.packedGroup 1 0x22c00d4008b0e090022c003c008b07170022c37f4008b06750022c055c008b00670022c3804008b0dc70022c1774008b))))
def a3 : List (Nat × Nat) := [(26,0xf306082b813c021), (34,0x1e60c10570210042011), (51,0x1e60c10570274042011), (109,0x174813c0980480184042010), (146,0x5d004f02400c2021), (156,0x4001e20c105e02a4140040), (158,0x1e609e04c02400c2021)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b003cc2f6c00f30dfd003cc1f0c00f3040b003cc024c00f30d29003cc19ec00f30267003cc22c400f307e9003cc12f400f3027f003cc09f400f3062d003cc04cc00f304c9003cc127400f300af003cc045c00f304cf003cc07fc00f1011782058045e07c6011781d48045e05f6011784de8045e09a6011782448045e09a2011783c38045e047e0c4a8049c003c012700350049c1334012700550049c11b4012700830049c10fc0127059f0049c1d2c012709690049c3824012706710049c2ef4012703d70049c103c012706750049c36bc012703e30049c1cec012706d90049c34c401270bd10049c12bc0127042f0049c11f4012706610049c1974012706890049c194c0127064f0049c30cc0127064b0049c34bc01270b8b0049c1034012705e70049c178c012705dd0049c0f0c012705810049c09cc012708dd0049c1d7c01270d8d0049c1fa4012709610049c0fbc01270a590049c1d54012703c10049c04b4012709df0049c134c012704890049c2334012700970049c022c012704cf0049c0bdc01270dd90049c16d41a41008b80ff8022e03d60c02803cc12bc00f3042f003cc100c00f30267003cc22c400f307e9003cc12f400f3027f003cc09f400f30133003cc132400f30c01024e401561c1200558007801560cea0055801a801560e7600558698801561bfa005581eb8015607060055802a801e600f2008b83ed8022e0fbe008b81538022e05320d28803cc37f400f3000f003cc00d400f30067003cc0f5c00f30e09003cc103c00f30675003cc36bc00f303e3003cc19c400f3074b003cc25a400f30bd1003cc12bc00f3042f003cc11f400f30661003cc197400f30689003cc194c00f3064f003cc30cc00f3064b003cc34bc00f30b8b003cc1cec00f3040d003cc175400f305db003cc0fa400f30327003cc01e40117026f0045c09b4011706410045c174c01170de706ec401e61c1200798007801e60cea00798207801e6006a0079839d801e60db200798698801e607ae007982ee801e60fd20079845d801e60c5a007982de801e6119e0e10802ac37f400ab000f002ac00d400ab0067002ac382400ab0675002ac0e0c00ab040f002ac1cec00ab06d9002ac34c400ab03d7002ac179400ab05e3002ac175c00ab0055003cc134c00f300790045c0c9c01170dc50045c022c012703950049c0ea41019008b86fe8022e1c12008b80078022e0cea008b801a8022e0e76008b86988022e081e008b836c8022e00f2008b81938022e0b9e008b80338022e0f1a008b81c18022e07ae008b82f28022e0bc2008b82ea8022e0bb6008b870b8022e074e008b83c78022e0dca008b82e98022e1a960d5e803cc37f400f30383003cc0f5c00f306a5003cc1f6c00f30e1303ef4019e0e96006783308019e0cba006784b08019e0646063a802ac37f400ab0e09002ac003c00ab0675002ac0e0c00ab03d7002ac103c00ab0daf002ac00d400ab073b002ac1b6400ab0d31002ac19c400ab074b002ac25a400ab0bd1002ac12bc00ab042f002ac11f400ab0661002ac197400ab0689002ac194c00ab064f002ac30cc00ab064b002ac34bc00ab0b8b002ac015400cf04cf0033c0e5400cf06a50033c0bec00cf02f70033c385400cf03e90033c0c9c00cf04890033c127400cf07e90033c12f400cf03c106fc401560aa60055800780156006a0055821f801560e96005584b4801561c120055833880156099a005585de8015607ae00558207801560cea005586d78015607c60055832d801560cbe005585dc80156095e005582ec801560bae005582ea8015603fe0055812e80156008a005582688015600aa006780f88019e035a006784388019e0436006781238019e17f2006785038019e036e006784b581a0a00ab0e09002ac003c00ab0671002ac00d400ab04af002ac07fc00ab074b002ac25a400ab04cd002ac2ef400ab03d7002ac103c00ab0675002ac36bc00ab03e3002ac1cec00ab0d31002ac198400ab065d002ac1a2400ab04c9002ac277c00ab0609002ac09fc00ab0629002ac355c00ab0755002ac1c8c00ab03c1002ac122400ab0b7f002ac07ac180500458540801160aee004585928277a006b0e09001ac003c006b0671001ac19d4006b0dfd001ac0f5c006b074b001ac1984006b065d001ac1964006b0655001ac1944006b0717001ac00d4008b03830022c055c008b031b0022c2144008b07190022c1f0c008b0a3b0022c0ffc008b040b0022c0ecc008b03ad0022c1f6c008b07df0022c0f44008b0045002ac282400ab0c3d002ac104400ab0419002ac104c00ab0421002ac108c00ab041f002ac193c00ab0c31002ac15dc00ab0181002ac194c00ab064d002ac195c00ab0d2d002ac196c00ab0bd1002ac2f6c00ab0bcb002ac197c00ab06df002ac019c00ab02a9002ac0a9c00ab0dbb002ac34a400ab067b002ac154c00ab0299002ac0a7c00ab00b3002ac2b2c00ab0703002ac1e5400ab0055003cc14bc00f30129003cc024c00f30bef003cc045c00f309df003cc33bc00f30241003cc06b40d990067838b8019e187a006783278019e0ca60067832b8019e0cb60067832f8019e0dbe006783a58019e1c12006785e58019e17b6006785e88019e0822006783308019e0cba0067832c8019e0caa006783288019e0826006786188019e0c9a006786968019e1bfa0067833a8019e0636006783e18019e0766006782108019e075a006782118019e0aee006781c18019e10a20067820f8019e07ae006783388019e1476006783ef8019e079a006782058019e02ae006782ef8019e0bba006782ed8019e1c02006785698019e1b8e0067814c8019e1a9a006782ad8019e0f2a006783248019e0836006782a08019e013e006782978019e02520067807e8019e17de006780918019e1a3e0b748022c37f4008b0e090022c003c008b06750022c00d4008b031b0022c1f0c008b03b30022c055c008b07170022c103c008b03d70022c1754008b00670022c3804008b0045003cc1ecc00f3058f003cc16241749) (ReplayFast.packedGroup 3 0x11781eb8045e1c12011782078045e0cea011786d78045e07c6011783388045e0e96011784b48045e17a2011782578045e085e0117823e8045e0cc20117832e8045e0d12011783298045e0c9e011786198045e0c96011786978045e17160117839d8045e1bfa011781f78045e1b22011786c68045e093a011781398045e03ea0117833d8024e015e0d80803cc003c00f30035003cc133400f30055003cc11b400f30083003cc10fc00f3074b003cc25a400f30e09003cc19c400f30bbd003cc0f5c00f3040f003cc19d400f30daf003cc1cec00f306d9003cc34c400f30bd1003cc12bc00f3042f003cc11f400f30661003cc197400f30689003cc194c00f3064f003cc30cc00f3064b003cc34bc00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73b008bc1b64022f0d31008bc10bc022f047d008bc1984022f065d008bc1a24022f0653008bc193c022f0c33008bc192c022f0d2f008bc2f44022f04af008bc133c022f01170091c1324024709df0091c29640247027f0091c1d54024704d30091c1fa4024704890091c0f04024702670091c022c0247009703244045e006a011780078045e099e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x35008bc1334022f0055008bc11b4022f0083008bc10fc022f074b008bc25a4022f0e09008bc19c4022f0bbd008bc0f5c022f040f008bc19d4022f0daf008bc0f8c022f) (ReplayFast.packedGroup 0 0x8bc003c022f))))))
def a4 : List (Nat × Nat) := [(26,0x79830415c021), (34,0x358197438a07d03c81c40dc06102800f0060019), (42,0x3cc1c00ae04f8274122021), (51,0x3fc1e60c004f827408003a), (60,0x3cc1c00be0570274122021), (69,0xfa071028013c09203001780a404c008), (73,0xff07983c015c071036013c09a03001780b401c00b), (139,0x3cc1e00e00570274122021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cd004cc350c01330d8d004cc003c01330035004cc015401330453004cc0f5c01330079004cc0fbc01330e09004cc19d401330969004cc1d2c01330661004cc197401330689004cc194c0133064f004cc024c013304cd004cc350c01330d91004cc127401330557004cc176c013305d5004cc1cec0133040f004cc174c01330d31004cc2174013303e3004cc37f40133007d004cc11b401330383004cc19c401330bd1004cc12bc0133042f004cc11f401330c33004cc192c01330d2f004cc2e2c013307cb004cc0f0c01330597004cc1d7c01330cd3004cc1f6c013307dd004cc12f4013303e9004cc0c8c013303cd004cc027c01330961004cc27e401330b9f004cc14bc013300cd004cc041c0133079b004cc14cc01f90093803c8024e07de009380078024e006a0093802a8024e08a6009387048024e0e76009384b48024e0cea009382078024e1bfa009381eb8024e06fa0093809b8024e08da0093803b8024e087e009386ca8375a00f30e09003cc003c00f30675003cc103c00f30035003cc1cec00f306d9003cc10bc00f3047d003cc1d2c00f30661003cc197400f30689003cc194c00f3064f003cc30cc00f3064b003cc34bc00f30969003cc2f4400f304af003cc19c400f30dfd003cc0f5c00f304c9003cc01e4012703c50049c09d4012703470049c0a040127067b0049c1274012700af0049c024c013304cd004cc1f140133037d004cc389c01330627004cc23cc013304cf004cc134c0133040b004cc1344013300d3004cc07cc01330d89004cc08440fe5009380078024e1c120093801a8024e0e76009382648024e00f20093813a8024e1a52009383048024e00aa009382298024e0cea009386988024e0e96009383308024e0cba009383448024e0ca6009383278024e081e009386fe8024e07ae0093803e8024e1a86009382368024e07060093814c8024e0fbe009383ee8024e06460634803cc382400f3000f003cc00d400f304c9003cc182400f3074b003cc25a400f309df003cc015400f30453003cc19d400f3040f003cc1cec00f306d9003cc34c400f3042f003cc11f400f30661003cc197400f30689003cc194c00f3064f003cc30cc00f3064b003cc34bc00f30bd1003cc12bc00f30671003cc37f400f303d7003cc179400f305e1003cc175c00f305dd003cc351c00f307e9003cc1d5400f303e3003cc0f0400f30489003cc01e4012704cd0049c01f401270d430049c2ef40127046d0049c35a4012702670049c0e0c0127061d0049c19240127035d0049c025c012703950049c133c0127081b0049c07ac0127008b0049c1ffc012704d30049c083c012705cd0049c18140127040b03c7401e6001e0079801a801e60912007981e0801e60e96007984b4801e61c12007984ef801e6099200798338801e617a200798257801e6085e0079823e801e60cc20079832e801e60d1200798329801e60c9e00798619801e60c9600798697801e617160079832d801e60cbe0079836f801e617b60079839d801e60cea007986fe801e607ae007982f1801e60bbe007982ee801e60bb6007983e2801e606fa00798713801e6099e00798269801e617b2007980ff801e603d600798045801e61616007981ed801e616fe00798500801e601320079804b801e60426007985ba801e60c92007983af801e6016a007982c9801e610d6007981f48321a00ab0e09002ac003c00ab0675002ac103c00ab0035002ac1cec00ab06d9002ac34c400ab0dfd002ac0f5c00ab05d7002ac175400ab0daf002ac015400f307c5003cc0df400f300790049c1324012706090049c0ddc0127027f0049c1d54012708f30049c260c012707e90049c206c012708050049c0a94189d00798704801e6001e00798338801e6006a00798257801e61bfa0079833a801e600aa007983e2801e6099e007980ff801e60e96007984b4801e617b2007980a9801e609a6007981eb801e6081e007986d7801e607c60079839d801e60db200798698801e6085e0079823e801e60cc20079832e801e60d1200798329801e60c9e00798619801e60c9600798697801e617a2007982ec801e60baa007982ed801e607de007980f8801e60ba60079803c8024e0fd2009381e08024e04d2009381388024e067e009383248024e0912009385bc8024e012e009381d88024e1806009380f48134200f304cf003cc12bc00f3042f003cc11f400f3074b003cc198400f3065d003cc1a2400f30653003cc193c00f30c33003cc192c00f30d2f003cc2e2c00f3027d003cc09cc00f3049d003cc024c0cf5005581eb801561c120055820780156001e0055833a801561b5e005581f180156006a0055839d801560db200558698801560ce2005583a58015612d2005585e880156095e005582178015608fa00558330801560cba00558344801560ca60055832780156186600558325801561a5e005585c5801560bce005582f2801560baa005582ed80156099a0055802a801e608da00798041801e6087e0079803c8045e07d20117808b8048e05f60123817b8048e09120123824e8048e0246012781f78049e0ba6012786c68049e04de012781e28049e04e6012787078049e0cf6012783758049e097a012784218049e02d6012780578049e0f0e012783c68049e0b86012781878049e07a209108091c003c024700350091c0f5c02470e090091c103c024706750091c36bc024701170091c0bdc0247049d0091c0bec024704890091c01e4024703e90091c1334024700550091c11b4024700830091c10fc0247059f0091c0f8c0247073b0091c1b6402470d310091c19c40247074b0091c25a402470bd10091c12bc0247042f0091c11f4024706610091c1974024706890091c194c0247064f0091c30cc0247064b0091c34bc02470b8b0091c179c024705e30091c1774024704c90091c277c0247027f0091c1fa4024703c10091c099c024706490091c34a4024708cd0091c0574024700970091c2374024709610091c210c02470b9f0091c16d402470cb70091c0f34121d) (ReplayFast.packedGroup 3 0x64f0049c30cc0127064b0049c34bc01270bd10049c0f5c012705d90049c17740127059f0049c0dc401270d730049c2de4012704890049c102c012703b10049c21c4012704d10049c1f540127020f0049c07a4012701b30049c30340c91007982ed801e60baa00798007801e61c120079801a801e60e7600798207801e60ba6007983a5801e60cc20079832e801e600aa00798567801e60cea007986fe801e607ae00798229801e61b2e007986ef801e6011a007981c1801e6099a007986eb801e606e20db8802ac003c00ab074b002ac198400ab065d002ac00d400ab0689002ac194c00ab064f002ac382400ab073b002ac19d400ab040f002ac0f5c00ab0055003cc01e4012703ef0049c024c0133))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x350049c132401270dfd0049c3824012706750049c1f14012704cf0049c01e4012701530049c134c012701f10049c12bc0127074b0049c19840127065d0049c015401270acf0049c0374012706710049c07fc012705db0049c17540127073b0049c103c012705d30049c0d94012709690049c2f5c0127042f0049c11f4012706890049c194c0127) (ReplayFast.packedGroup 0 0x49c003c0127))))
def a5 : List (Nat × Nat) := [(42,0x7982b8122021), (60,0xf306602b8138021), (73,0x1e60e106602b8132021)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f30057c0fcc015f04d10057c079c015f0c990057c0844015f02370057c2f0c015f05310057c14cc015f05490057c1504015f04890057c12f4015f01dd0057c3584015f049d0057c2584015f01f30057c02b4111d009981eb80266001e0099801a8026600f200998269802661c120099833a802661bfa009981be802660026009981b0802660f8a0099826780266012600998257802660e9600998330802660cba0099802a80266159e0099806e8026612d2009981f78026613be009983388026617ae009985e880266085e0099823e802660d1200998329802660c9e00998619802660c9600998697802661716009982068026608a6009986cb80266013200af81d8802be09a200af80f3802be193200af8104802be046e00af85ea802be02c600af85e1802be0a8200af8520812f20133000f004cc00d401330079004cc134c01330453004cc156c01330055004cc365c013303d7004cc382401330675004cc37f40133037d004cc004c01330361004cc1f14013304cf004cc024c013304af004cc1d2c01330661004cc197401330acf004cc037401330671004cc07fc01330969004cc2f440133042f004cc11f401330689004cc194c0133064f004cc30cc0133064b004cc34bc01330b8b004cc196c0133065f004cc1b7c01330bdb004cc100c013305db004cc1f0c0133063f004cc1f94013303e9004cc0c9c01330961004cc0dcc013304bd004cc35dc013304d1004cc267401330577004cc150417dd009382058024e04ae009383f28024e06e604d0803cc004c00f30035003cc382400f3000f003cc19d400f30dfd003cc0f5c00f300790049c13340127037d0049c0d841c4d00798009801e6006a00798007801e60e9600798330801e60cba0079802a801e6159e00798704801e6081e007981eb801e6011a00798048801e608a60079852c810fa0027000f0009c00d4002709690009c3824002706710009c1d2c002706610009c1974002700550009c2b3c00270bd70009c2f44002704af0009c10bc0027047d0009c1a24002706530009c193c00270c330009c192c00270d2f0009c2e2c0027073b0009c19d40027040f0009c37f4002705e50009c178c002705df0009c1754002705db0009c174c002700790009c004c012704cd0049c0494012700910049c0e0c012700670049c10fc0127059f0049c2b44012704bd0049c04a401270093004cc173c013300990057c2034015f06d50057c0ffc015f03950057c0ff4015f07c70057c133c015f0d9f0057c0374015f0b7f0057c2ac4015f02610057c1344015f05bf05184026600f200998049802660b9e009986fe80266001e0099801a8026600aa009983a5802660cc20099832e802660d1200998329802660c9e0099800980266099a009980928026600ce00998257802660bb6009982ea802661c120099839d80266081e009982e980266159e0099804880266087e0099856880266097a00998094802660b3e009982648026612d2009983388026617ae009985e880266085e0099823e80266186600998325802661a5e009985c58026617b600998206802660806009982058026607520099839a80266099e009982a08026603fe0099806e802661b120099860080266041e0099810980266042a0099824e802661b3e0d488049c37f40127000f0049c00d4012700790049c01540127074b0049c19840127065d0049c1a24012706530049c193c012700130049c1334012701250049c019c012704af0049c176c012705d50049c38240127073b0049c103c012705d30049c2b3c012700910049c10fc01270ad10049c12f4012701290049c167c012706750049c34dc012703830049c1324012709690049c19c401270bd70049c2f440127042f0049c11f401270c330049c192c01270d2f0049c2e2c012703d70049c1794012705e30049c1764012704d30049c1fe401270093004cc0264015f0d730057c1224015f0b7f0057c0354015f00af005ac2034016b040b005ac02d401fb035d007ec1dfc01fb04cf007ec07fc01fb01f10558402d60b3e00b5819a802d6067600b58694802d60fc600b58153802d60b4e084a8057c0354015f03ff0057c0e54015f0b350057c133c015f02130057c0974015f01f103054026607ae0099803c80266001e0099801a802660e9600998330802660cba0099802a80266159e0099800980266099a0099804880266087e009982cf802660baa009982ec802660ff200998049802661bfa00998344802660ca60099832780266024a009980338026609a6009982a9802661c120099833a802660e760099869b802660706009982ed80266081e009982e98026609920099825780266067a0099819c8026606ea00998268802660aee009981ae8026607fe009981ca80266099e0099806e82c92012705df0049c17640127076b0049c1a7c0127059904234004e00f2001382ed8004e0baa001380078004e1c120013801a8004e0e76001382078004e0ba6001382648004e12d2001383388004e0e96001383308004e0cba0013802a8004e159e001385eb8004e17a2001382578004e085e0013823e8004e0d12001383298004e0c9e001386198004e0c96001386978004e17160013833a8004e081a001386fe8004e0f8a001380a98004e099e001382698004e03fe0013806e8004e03e2001380498004e087e001386d48004e002600998033802660aa60099804c802be06de00af8268802be04ae00af82bb802be10e200af8104802be048e00af84c7821fa0133000f004cc00d401330dfd004cc01e401330153004cc134c0133074b004cc19840133065d004cc015401330acf004cc024c01330da9004cc019c01330553004cc132401330e09004cc19d4013307c5004cc133c013301f1004cc12bc013300dd004cc19c4013301ff004cc176c013305d5004cc1cec0133040f004cc174c01330365004cc25a401330bd7004cc0f5c013305d9004cc2de401330983004cc102c013303b1004cc0fd401330871004cc134401330247004cc15dc0d99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdfd004cc1e641481009380078024e006a0093803c8024e09a6009383a58024e12d2009387048024e0026009381f78024e13be009383388024e0cc20093832e8024e00aa009385678024e17ae009382578024e0cea009386fe8024e07ae009383e28024e06fa009381b08024e099e009380ff8024e01ba0093804980266087e009986ef802661502009981bb8026611e604d08049c003c012700350049c12bc0127074b0049c19840127065d0049c015401270acf0049c37f401270e090049c19d4012707c50049c133c012700dd0049c004c012703610049c0df4012700790049c134c012709690049c0fbc012709df0049c1cec012706710049c0f5c01270093004cc0264015f03770057c2634015f) (ReplayFast.packedGroup 2 0x2660252009982a980266171600998201802660bb6009980ff8026601ba0099812e802661aee009984ce8026614460099810982ad20123000f0048c00d40123074b0048c19840123065d0048c015401230acf0048c024c012304cd0048c02440133043f004cc1a2401330653004cc193c01330125004cc38240133))))
def a6 : List (Nat × Nat) := [(9,0x79833015c021), (60,0x7e83cc15c021), (72,0x7982dc15c021), (73,0x79838415c021), (76,0x1c0caa81c507981f40e2064030813c09203b01b80bc022004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9186f48024607c600918177802460126068a803bc382400ef0673003bc004c00ef0043003bc193c00ef0653003bc195c00ef065b003bc197c00ef06df003bc1d2c00ef066f003bc2f6400ef025f003bc101c00ef0dfd003bc003c00ef0633003bc103c00ef03d7003bc198400ef065d003bc196400ef0655003bc194400ef00770048c339c01230daf0048c0f8c012302ef0048c024c0d1500778704801de0ce600778009801de008600778327801de0ca60077832b801de0cb60077832f801de0dbe007783a5801de0cde007785ec801de1796007786fe801de001e007781cd801de0e5a00778190801de0cc20077832e801de0d0e0077812f801de080e0077832c801de0caa0077802a801de00ee00918049802460122009983458026603ba068c803bc1d2c00ef0661003bc197400ef0659003bc195400ef00e3003bc295400ef01dd03464010e1bfa004380078010e0c66004387048010e081e004381eb8010e1b26004386db8010e1872004380428010e187a004381478010e06d20043842980152006b0577001ac37f4006b000f001ac0c84006b03e9001ac004c006b025f001ac1554006b0e09001ac19cc006b0633001ac085c006b0237001ac091c006b0141001ac1ea4006b03e3001ac010c006b00e3001ac03a4006b0035003bc195c00ef0653003bc193c00ef0973003bc25c400ef0d93003bc07741b6d00358704800d6081e003581eb800d60e96003582ef800d60bba003582ea800d60bb60035832d800d617b6003585e5800d60cbe0035836f800d616ea00358491800d60836003586ad8121a0027000f0009c37f400270e090009c19cc0027039b0009c18cc0027066f0009c1d2c002706610009c1974002705e50009c178c002705df0009c1774002705db0009c25a4002706890009c196c00270bdb0009c194c0027065f0009c193c002706df0009c004c006b0035003bc01dc01330acf004cc020401330125004cc2f5c013304cd004cc1f140133037d004cc28dc01330153004cc1cb4013304cf004cc2034013304d1004cc134c01330321004cc102c01330577004cc258401330091004cc1274013301dd004cc122401330093004cc08dc01330247004cc1ea40133092305ba4024e03d2009382f98024e183a009380fd833ba0123065b0048c197c012306df0048c1d2c01230bdb0048c07cc0123008d0048c21c4012305f30048c079c03f1008d82bb802360bbe008d82ee802360bb6008d811b80236048e008d83d48023614ce0b74803bc00d400ef0013003bc003c00ef0e09003bc19cc00ef073b003bc34ac00ef0dfd003bc18cc00ef046d003bc0e6c00ef066f003bc103c00ef03d7003bc179400ef05e3003bc1b6400ef0daf003bc0bc400ef02ef003bc0ba400ef04cf003bc122400ef049d003bc14f400ef0067003bc10fc00ef0083003bc133400ef037d003bc28dc00ef0153003bc203400ef04d1003bc134c00ef040b003bc07a400ed006787048019e0e96006783378019e12d2006780078019e07ae006782078019e0ce6006786d78019e05e2006782678019e17b2006781748019e093a006781778019e09120067839d8019e0db2006780098019e085e0067823e8019e0cc20067832e8019e0d12006783298019e0c9e006786198019e0c96006786978019e1a56006785e88019e0cb6006782f28019e0bc2006782cf8019e00aa006782668019e00ce008d81aa8023600f2008d80468024609a60091860d802460b9e00918372802461b8200918264802461b1a009183768024608160091845680246078a0091813980246101600918108802460432009183f9802460cf6009181fa802460a2a08828046c097400ed007981fd801e603d2007980f5801e609a200798320801e606ea0079813781fb200ef01f3003bc156400ef0abd05304019e1c12006782078019e0db2006780078019e1a56006786fe8019e0736006781eb8019e0bae006782ee8019e1c2a006786c68019e0fd2006783048019e1ad2006781338019e0c3a0c14802ac003c00ab03d7002ac382400ab040f002ac36bc00ab02e9002ac0bc400ab06d9002ac34ac00ab0dfd002ac0e6c00ab05df002ac176c00ab037d002ac054c00ab0e15002ac1f2400ab0d8d002ac35a413a100358009800d6001e00358704800d60ce60035839d800d61a56003586fe800d60c6600358236800d612d2003581cd800d60cde00358207800d607ae003583a5800d60bca003582f1800d608a6003586cb800d600fa0035803b800d60db200358266800d6087e003583e2800d606fa0035851b800d61af200358267800d6101a00358268800d605de00358174800d60756003582a0800d609120035824e800d60e2200358269800d61942003580f4800d603e60abc8009c003c00270e090009c19cc0027073b0009c34ac00270dfd0009c18cc0027046d0009c103c002703d70009c0f8c00270013001ac114c006b0d97001ac01dc006b0de9021f4004e07c6001383a58004e0cc20013832e8004e0d12001383298004e0c9e001386fe8004e001e001387048004e0ce6001383198004e081e001381eb8004e1b5e001385678004e0102001380928004e099a001383e28004e099e001380758004e01ca001382448004e03ba049c8007c3824001f0dfd0007c1d2c001f06610007c1974001f05e50007c178c001f000f0009c19d4002706710009c00d4002709690009c1a240027047d0009c10bc002704af0009c196c00270bd10009c2f6c002706530009c197c0027064f0009c1b7c00270c330009c192c00270d2f0009c2e2c002700550009c2b3c002700130033c0fbc00cf09df0033c01e400cf04d30033c024c00cf04cd0033c023400cf01250033c114c00cf03830033c019c01230091004cc12f401330099007ec133c01fb0395007ec203401fb0c65007ec134401fb00b5007ec035401fb00d1007ec122401fb08d5024e402d6025200b582a9802d60bbe00b582ee802d60bb600b5805a803f616ea00fd8100835da016b00a10057c077c1751) (ReplayFast.packedGroup 3 0x35003bc292400ef0a1d003bc20e400ef0daf003bc1f0c00ef03e3003bc0bbc00ef02e9003bc0fa400ef0141003bc383400ef0a43003bc085c00ef0ca1003bc11d400ef00890274400d61c1200358009800d614ba00358339800d6008600358327800d60ca60035832b800d60cb60035832f800d60dbe003584d0800d60cee00358704800d60ce600358009800d6008600358327800d60ca60035832b800d60cb60035832f800d60dbe00358007800d60e96003585e5800d61a5600358337800d617b2003586fe800d6073600358396800d604be00358203800d60c6600358207800d607ae00358330800d60cba0035832c800d60caa00358328800d6006a0077803b802461aea009186c78024619ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdaf0037c0ba400df0a430037c36c400df02ef0037c383400df03e30037c297400df066f0037c01bc012300890048c0504012304e90048c135c012302170048c07d415f50077823b801de011204ea801ac3824006b0013001ac2974006b0dfd001ac003c006b0673001ac18cc006b066f001ac103c006b03d7001ac101c006b0555001ac097c006b) (ReplayFast.packedGroup 1 0x37c37f400df000f0037c382400df06730037c18cc00df0a490037c0f5c00df040f0037c287400df))))
def a7 : List (Nat × Nat) := [(7,0x3cc15c021), (9,0xf3060010006e021), (26,0x7983c018007d03880e006e021), (33,0xba00f3070833c082021), (42,0x79838419e09d04c8244108021), (51,0x79830013a0990488100070021), (55,0x1e60e0066030010007102080e004201f), (59,0x3f01e60e004f01f0082021), (60,0x1e60d0063030013209103881a4080029), (70,0x1c0c2e20f304001f40f207103200ec06e02d), (73,0x38185c01f80f304001f40f2071028013c060029), (87,0xf2067027812407c03701800bc04c00e), (90,0x7030e283cc0fa079032013c09203b01b80c005e00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e3001ac0bc4006b02ef001ac0ba4006b04cf001ac1224006b049d001ac0984006b0067001ac2cac0c810011800980046087e0011839b80046051e0011823680046099a0011800780046006a00118207800460cde0011839d800461b5e0011836c80046037a001181788004605de0011817480046099e0011824480046093a00118033800460c8200118314800460022006f8391801be165a04d08033c0f8c00cf04cd0033c11b400cf066f0033c06f400cf074b0033c25a400cf0bbd0033c1e6400cf043f0033c1cdc00cf000f0033c0fac00cf06090033c277c00cf01f50033c019c00df05b70037c134400df0261002a4019e0bbe006782ec8019e0eea006783558019e0b020067819a8019e064a006781728019e0d3e0067835880d7200ab01a1002ac17dc00ab01e9002ac086c0be500358009800d6087e0035839b800d6051e00358266800d612d20035832d800d60cbe0035836f800d61342003582eb800d60bba003582ea800d60bb600358336800d61a8200358514800d619160035839e800d6099e00358403800d60e8600358021800d606ce0035801a801560b52005582d98015611ba005583ea801561a96005583f4801560fde0055813d8015604fe005583c181742006b0737001ac3504006b0a29001ac322c006b066d001ac1cf4006b04cf001ac25a4006b065b001ac197c006b06df001ac2684006b0743001ac010c006b0367001ac1344006b01a1001ac199c006b066b001ac14bc006b053f001ac11f4006b074b001ac1984006b065d001ac1a24006b0653001ac193c006b0a03001ac11b4006b0c9f001ac2e54006b028f001ac10bc006b0c33001ac192c006b0d2f001ac003c006b05db001ac00d400ab06ef002ac0bbc00ab02e9002ac122400ab08c7002ac127400ab01e9002ac1adc00ab054f002ac149400ab03cb002ac2e8c00ab0861002ac341400ab0073002ac029c00ab00bb002ac046c00ab0229002ac285c00ab0985002ac24d400ab0a6b002ac2f0c00ab0cff002ac1b141545004382688010e099e004380078010e0c82004383188010e16560043839481222006b028f001ac003c006b0773001ac09ec006b0df7001ac1224006b07e9001ac2cac006b036703204004e0e6e001381478004e099a001381638004e0b6a00138009800d60cda00358514800d613ee003586aa800d604f6003582c3800d60fd200358512800d606ce06188009c16d4002702c70009c1cdc0027028f0009c11b40027042f0009c11f40027074b0009c19840027065d0009c1a24002706530009c193c00270c330009c192c00270d2f0009c25a40027000f0009c103c0027066f0009c1cec00270bd10009c1e6400270d790009c1ad4002701bd0009c1b6400270e0f0009c3554002706210009c0f8c002702ef0009c0ba40027026f0009c099c002709610009c0f34002702a30009c12240027049d0009c1904002706490009c29dc002707230009c1494002700ab0009c2fdc09a1000f83a58003e0cc2000f832e8003e07ae000f86fe8003e1c12000f80078004e006a001383398004e0cde001383198004e0736001380098010e0f32004381928010e1476004385758010e0e5a004383b78010e069e00438021801560e76005582368015609120055826680156010e005580418015600fa0055856780156087e00558229801561c1e00558033801560b6a00558137801560a92005583108015609a20055815181c8a00870e090021c00d4008706730021c19bc0087000f0021c37f40087039b0021c004c008703250021c1dbc0087034f0021c1cb400870a3b0021c1754008705db0021c34d4008706330021c103c008703d70021c297400870a490021c287400870a1b0021c36bc008708530021c0f4c0087059f0021c16d4008702f10021c383c008708390021c09bc00870c1b052d4004e1bfa001380078004e1c120013801a8004e0ce6001383198004e0e96001383308004e0cba0013832c8004e00260043825e8010e0d22004387058010e0c9e0042801ac003c006b0e09001ac103c006b0dfd001ac0f5c006b0717001ac0c64006b0035002ac19d400ab0633002ac213c00ab03b7002ac366c00ab0dcf002ac04f400ab0443002ac282400ab007f0238400d61bfa00358007800d606320035838b800d61c1200358207800d60e9600358330800d60cba0035832c800d60caa00358328800d60bce003582f2800d60bc6003582f0800d60bb60035801a80156076e005583f0801560702005586ba8015619ce005582e4801560b3e005582dd801560f26005586be816ba006b0e09001ac2974006b0717001ac003c006b040f001ac37f4006b03d7001ac179c006b05e1001ac1764006b05d5001ac176c006b0a49001ac1d9c006b0a51001ac1724006b059f001ac16ec006b0e19001ac16bc006b09d9001ac34a4006b0d7d001ac0a9c006b0d17001ac2ff4006b07f903234004e001e001387048004e081e001386fe8004e07ae001383398004e0c6600138009800d614ba00358322800d6006a005583e28015614920055850e8015605e20dae801ac004c006b0dfd001ac003c006b0e09001ac19cc006b0633001ac1764006b05d5001ac175c006b0977001ac00d400ab0473002ac36d400ab0d51002ac32c400ab0085002ac01ec00ab0089002ac25ec00ab041f002ac116c00ab00550342400d6002600358007800d61bfa00358704800d60ce6003581cd800d60bca003582f1800d6006a006f8037801de06fa00778021801de101a00778327801de075600778329801de0cc60077832b801de13420077832d801de0dbe065e8037c382400df0a5d0037c37f400df000f0037c19cc00df06330037c19bc00df040f0037c0f5c00df0a490037c287400df0a1b0037c0a3c00df0daf0037c167c00df03e30037c0bbc00df02e90037c383400df0db10037c290c00df00770037c306c00df05cf0037c1b9400df040b0037c01bc012304750048c11bc012301e90048c17a4012301f50048c1904012308ad0048c0d9c1579) (ReplayFast.packedGroup 3 0xbd1001ac10bc006b047d001ac1984006b065d001ac1a24006b0653001ac193c006b0c33001ac192c006b0d2f001ac1cec006b06b5001ac2ef4006b0737001ac103c006b06d9001ac1e64006b043f001ac0a3c006b000f001ac179c006b05e5001ac175c006b01a1001ac00d400cf07f70033c0f0400cf0c490033c188400cf05a70033c16cc00cf00670037c09a400df06490037c011c00df0b490037c308400df03e90037c01cc00df0a770037c21f400df09610037c0f440621006782448019e0db2006780078019e0baa006782ed8019e0c82006782e98019e169a006785968019e0816006785258133a006b0737001ac1cec006b040f001ac1b64006b043f001ac0a3c006b04cd001ac003c006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3585e8800d61772003583cc800d6177a0035835a800d6037a0035801a8019e09a2006782db8019e11ca006783558019e0c42006782058019e07d2006781928019e079a006786428019e09aa006780e98019e139a0067845a8019e0bfa006783418019e13be006780d3825aa006b04cd001ac11b4006b066f001ac06f4006b0969001ac1d2c006b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x35832e800d60d1200358329800d60c9e00358619800d60c9600358697800d612d20035832d800d60cbe00358007800d60bb2003582eb800d60baa00358337800d60e76) (ReplayFast.packedGroup 0 0xd6087e00358236800d6099a00358217800d608fa003583a5800d60cc2))))))
def a8 : List (Nat × Nat) := [(7,0x1e6021), (8,0x1e60e006002dc15e0a004f0274122040), (9,0x1e60e006002dc15e09e04e8264122040), (26,0x7141e60e006002dc15e09e04c0244118040), (33,0x1f00f307803201800be05b82bc13c0910400100060019), (42,0x2000f207103601840bc05001800a4040019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f70041c277c010701710041c0f8c010702f70041c182c099d007f83a5801fe12d2007f8337801fe177a007f8007801fe0bca007f82f0801fe18a2007f82fc801fe0816007f812c801fe07ea007f8269801fe0b9e0808803ec133400fb066f003ec06f400fb0969003ec1d2c00fb0bd1003ec10bc00fb047d003ec198400fb065d003ec1a2400fb0653003ec193c00fb0c33003ec192c00fb0d2f003ec1cec00fb06b5003ec2ee400fb065b003ec197c00fb000f003ec179c00fb05e5003ec175400fb0c85003ec21f400fb0a77003ec0fa400fb03d1003ec258400fb05c30188401ee0a96007b80d0801ee154a007b829d826d200cf04d10033c133400cf042f0033c11f400cf074b0033c198400cf065d0033c1a2400cf06530033c193c00cf0c330033c192c00cf0d2f0033c175c00cf05d50033c0b1c00cf059f0033c16d400cf0e0f0033c0f0400cf026f0033c09b400cf02670033c190400cf08030033c122400cf06490033c07b400cf019d0033c1e5c00cf015d0033c025c00cf03cd0033c242c113d004380088010e095e004382368010e0e6e004382668010e085e0043823e8010e0e96004383308010e0cba004383448010e0ca6004383278010e1866004383258010e1a5e004384b48010e0cb60043832f8010e0dbe004384d08010e001e004383338010e0cd6004383368010e172a0043864f8010e1452004382688010e006a004380098010e087e004381638010e0b6a004386d98010e1aaa004386ae8010e1bee004383568010e093a004384fc8010e077a004381e88010e109a004385008010e0912004380678010e0f22004381e682832006b0253001ac01bc006b0c5903324004e09a2001382668004e0342001382368004e0cce001380248004e0a820013864f8004e0e96001383308004e0cba001383448004e0ca6001385ca8004e0cda001383358004e0e6e001382178004e08fa001383278004e1866001383258004e1a5e001384b48004e0cb60013832f8004e0dbe001380078004e0bbe001382ee8004e0baa001382ed8004e00ee0013862c8004e1a6a00138009800d6075200358267800d60e7a00358021800d6006a006783738019e15c2006782bc8019e0a36006780628019e0452006785b48019e110e006783d28019e01f2006780f18019e14320b748021c0684008700490021c003c008705df0021c1774008705db0021c01cc008700c90021c08b400870c210021c2c0c008707a50021c2d7c008704fd0021c078c008707910021c2a0c16e900358203800d6085e0035823e800d60e9600358330800d60cba00358344800d60ca600358327800d6186600358325800d61a5e003584b4800d60cb60035832f800d60dbe003584d0800d6001e0035853b800d60bfe003583c8800d6021a00358089800d60a3200358430800d6136a0035805d800d6039e003580c2800d6112a00358264800d607ea00358475800d60c560035824e800d607fa003582958223a0027046d0009c199c002700490009c01dc00270c590009c1344002704cd0009c068400270c9f0009c19b40027066b0009c1cdc0027042f0009c11f40027074b0009c19840027065d0009c1a24002706530009c193c00270c330009c192c00270d2f0009c25a40027065b0009c197c0027000f0009c1794002705e30009c1764002705d70009c1754002704d30009c3134002705530009c15dc002703f70009c33d400270ced0009c25ac00270013001ac29dc006b05ff001ac1e44006b0115001ac1464006b0a13001ac309c0d05001382eb8004e0baa001380398004e045a001385708004e15fe06828008c11b4002307370008c1334002309690008c196c0023065f0008c1b7c002309a10008c1d2c002306610008c1974002306890008c194c0023064f0008c11f4002305d70008c1754002305db0008c0a3c002300130008c10fc00230011001ac0a1c006b00350021c199c00870b950021c28a400870c8b0021c280c008704d10021c201c0087006f0021c01dc00870d350021c019c00870043003dc20e400f702f1003dc1e8c00f7036b003dc1fdc00f702ff06fb4010e0e6e004386458010e0736004383c48010e0912004382ea8010e0bb60043869a8010e12d20043832d8010e0cbe0043836f8010e1342004385148010e09a2004380378010e0342004383368010e050e004380078010e0e96004382ee8010e0752004382678010e0e7a00438021801ee0faa007b80f4801ee06ce007b86b5801ee0fde007b8605801ee0666007b824e801ee19860ad88033c1cdc00cf00130033c004400cf02870033c00d400cf0c8b0033c11b400cf043f0033c28a400cf047d0033c1d2c00cf06610033c197400cf06890033c194c00cf064f0033c280c00cf09690033c196c00cf065f0033c1b7c00cf09a10033c133400cf04d10033c01bc00cf00770033c0e6c00cf07890033c122400cf076f0033c0fdc00cf05d50033c176c00cf0d350033c068400cf05d70033c201c00cf0b950033c19b400cf066b0033c199c00cf028f0033c003c00cf0d450033c0f8c00cf02970033c0bc400cf02e90033c019c00f704cf003dc20e400f7049d003dc16a400f702ff003dc07a400f70cc3003dc1db400f7030d050f401de099a00778268801de0342007783a5801de0cc20077832e801de0d1200778329801de172a00778333801de001e007782f2801de0bc20077826a801de037e00778505801de044200778269801de0c1a007784a6801de07ea08948037c102c00df02530037c1f0c0cc9006785148019e09a2006782368019e193e006783338019e0e6e00678033801be07fe006f81cd801be0732006f826a801be099e006f8110801be150e0a8c8033c322c00cf0a290033c1d2c00cf06610033c197400cf06890033c194c00cf0b950033c1cdc00cf028f0033c179400cf05dd0033c176c00cf07890033c351400cf03e30033c0a5400cf02f10033c0ba400cf07d50033c010c00cf08c70033c1fb400cf06b70033c0cd400cf02af0033c2e441a51) (ReplayFast.packedGroup 4 0x10709690041c1d2c01070bd10041c10bc0107047d0041c19840107065d0041c1a24010706530041c193c01070c330041c192c01070d2f0041c1cec0107066f0041c1ad4010707990041c2ee4010704cd0041c196c0107065f0041c003c010705e70041c178c010705dd0041c01f4010703cd0041c297c010703070041c0fa401070bff0041c01940107043f0041c0b1c0107059f0041c383c010705ed0041c099c1199006582ec801960bae006582ea80196008e00658025801960ebe006583418019600ca096a8033c1cdc00cf00430033c1cec00cf0d310033c133400cf046d0033c19bc00cf01bd0033c25a400cf074b0033c2f4400cf042f0033c11f400cf06610033c197400cf06890033c194c00cf064f0033c30cc00cf064b0033c34bc00cf06b50033c2ef400cf040f0033c1b6400cf07990033c2ee400cf040d0033c004400cf04af0033c196c00cf065f0033c1b7c00cf09a10033c003c00cf05e30033c176400cf05d70033c175400cf04d10033c019c0107043f0041c06840107007f0041c074c0107021b0041c01f4010703cd0041c011c0107004b0041c19240107075f0041c1a0c0107096b0041c05b4010700650041c2ffc010703e90041c04b4010706ab0041c01bc01070c870041c2584010705a70041c16cc010705950041c1b0c010706dd0041c1224010703df0041c09f401070b4d0041c23ec0107))
def a9 : List (Nat × Nat) := [(8,0xf3070030016e0af04f0274122040), (9,0xe203e01e60e006002dc13c09d040010005e019), (26,0x1dac3880f306782040f2061), (33,0x1c407983801800b704f0274122040), (50,0x6af2aa03cc0a801f00d806402e004), (51,0xf807983801800b704f0274122040), (55,0x1dac1e60cf05f02040f2061), (59,0x7101fc0f80798380180080020007c032016), (61,0x8003c81a00c205e0280080032016), (62,0x1c508f03cc1c00c004e810003e016), (63,0x38a160079830013a07903081780b0040), (65,0x38a11e07983801a00c005c02dc15c09d048823808001f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc74803bc009c00ef0667003bc1d2c00ef0661003bc197400ef0689003bc194c00ef0b95003bc133400ef0011003bc002400ef0b93003bc122400ef053d003bc10bc00ef047d003bc193c00ef0c33003bc192c00ef0d2f003bc11b400ef0acf003bc0ef400ef07b1003bc168400ef057d003bc322c00ef000f003bc179c00ef05e3003bc178400ef05d7003bc0f3c00ef000b003bc1ddc00ef00770044c16dc011308e50044c0c2c011305af0044c3194011303db0044c133c01130a930044c0294011303d90444401de08da00778333801de009200778645801de193e0077839b801de099a007784b4801de0cb60077832f801de0dbe007784d0801de09a20077801a801de183e0077803b8022607ee008981cd81dba001305e50004c1d2c001306610004c1974001306890004c194c00130b950004c010c00130c8b0004c19b400130acf0004c11b4001307370004c10bc0013047d0004c193c00130c330004c192c00130d2f0004c25a40013065b0004c197c00130d2b0004c34a4001302cd0004c019c0013043f0004c0024011304890044c02240123000b0048c0b5c01230091024e400261916000983368002600120097824e8025e05ae0cda8004c322c00130d290004c0b34001300670004c10fc00130c9f0004c19ac0013042f0004c11f40013074b0004c19840013065d0004c1a24001306530004c193c00130c330004c192c00130d2f0004c25a40013065b0004c197c001300910004c2ce400130009004bc0034012f09e1004bc01c4012f00bf004bc1ec4012f0641004bc0064012f0a6f004bc2a2c012f03d9004bc262c099d00918335802460a9e00918333802460a7e00918024802460a5e0091864f802460cda009180078024601220097828c8025e1456009785d98025e0a56009780108025e00e6009784818025e0d2a009780898025e117a009782b181b9a01230c9f0048c1ec40123067b0048c1e04012300190048c01c410cd008983a5802260cc20089832e80226159e00898244802260016008986458022608da0089839b80226085e0089823e802260d1200898329802260c9e00898619802260c96008986978022612d20089832d802260cbe0089836f80226134200898007802260e7e008983b6802260736008981cc8022609aa0089826780226103a0089850580226031a0089847580226199a008986408132200cf05e70033c178c00cf05b50033c0a740615004383368010e05560b908013c1d2c004f06610013c1974004f00110013c2b3c004f046d0013c1cdc004f04cd0013c10bc004f047d0013c1a24004f06530013c193c004f0c330013c192c004f0d2f0013c25a4004f000f0013c19bc004f073b0013c2f44004f07990013c2f5c004f06b50013c010c004f043f0013c16d4004f00670013c34ac004f06210013c0f34004f029d0013c01f4004f0d290013c1924004f00710013c0224004f09a30013c269c004f08650013c1224004f09df0013c0774004f0027024e402260b6a008980078022607c60089804480246093a0091806f8024601ca0091824480246099e009181648024614ea000381e08000e00060091832080246071608248044c0f8c011301dd0044c0b64011304890044c03ac011304cf0044c0e64011307710044c0b3c0fe9006784b48019e0cde006783a58019e17ae006783cc8019e17b6006785e88019e0e76006782368019e085e0067823e8019e0cc20067832e8019e0d12006783298019e0c9e006786198019e0c96006786978019e0cb60067832f8019e0dbe006782578019e00ce0089804180226010e0089806a8022601a2008982448022603ba049c8043c16d4010f06b50043c003c010f05e70043c178c010f00850043c0f6c010f0cb70043c0f34010f029d0043c2d74010f0507032440216037a008585b68021611320085851e80216019200858061802160a0a008585ff8021610ca0085828981d7a010705df0041c1774010705db0041c080c0107020105ba4019e095e006782da8019e08da0067839b8019e0e96006783308019e0cba006781f48019e025a0067836b8019e12c2006780ee8019e0b8606dc8021c13340087046d0021c19bc008701bd0021c25a40087074b0021c2f440087042f0021c11f4008706610021c1974008706890021c194c0087064f0021c30cc0087064b0021c34bc0087073b0021c1ad4008707990021c2ee4008700110021c2b3c0087065b0021c197c0087000f0021c178c008703cf0021c010c00cf04d10033c068400cf007f0033c073c00cf01d30033c073400cf08f10033c01f400cf06490033c0f3400cf00650033c2ffc00cf03e90033c1aac00cf0c870033c16cc00cf02cd0033c122400cf04af0033c0354197d004381e78010e099a004382368010e0cde004380de8010e12d2004383a58010e17a2004382178010e08fa004383308010e0cba004383448010e0ca6004383278010e1866004383258010e1a5e0043839d8010e0d6a004385eb8010e0f32004385dc8010e0cb60043832f8010e001e004382ec8010e0bae004382ea8010e0b6e004384728010e0d56004382058010e18ca004381f48010e099e004380218019e12c6006783108019e064a0067818e8019e079a0067826a8019e12c2006784cf8019e03a6006781258019e139a006786b68019e12d606828021c06f40087074b0021c2f5c00870bd10021c003c008700dd0021c07fc00870bbf0021c2fb4008709d504ef4004608da0011839b80046099a001184b4800460cb60011832f80046001e001183a5800460bb2001182eb800460baa001180088010e0086006782078019e0cde0067839d8019e17720067836c8019e177a006780de8019e1a62006780338020e0b6e008380418021603a6008580428021e087e008784728021e0816008786288021e116a008782fe8021e0322008784ef8021e0d06008780d3825aa010b05b70042c179c010b05e30042c1774010b02c70042c383c010b026f0042c09b4010b02670042c1c8c010b08cd0042c0a8c196d) (ReplayFast.packedGroup 4 0x42f0004c11f40013064f0004c30cc0013064b0004c34bc001309690004c196c0013065f0004c1b7c001309a10004c003c001305df0004c1774001305db0004c002400ef03bd003bc168400ef0b93003bc1ec400ef0489003bc01dc0113043f0044c16d4011309f70044c26b401130df70044c0f640113049d0044c153c011300910044c0224013304d1004cc00d4013300990067c018c019f00b10067c0064019f0a6f0067c025c019f00c10067c0484019f022f0067c2424019f00f70067c03ec019f06130067c2a84019f05750067c2f8c16e9009982178026608fa009983a5802660cc20099832e802660d1200998329802660c9e00998619802660c960099869780266077a009983d88026612d20099832d802660cbe0099836f80266134200998007802660e56009984f780266013600998027802660c460099849280266099e009980558026610f6009981fb80266037e0099835781992011305b50044c10bc0113047d0044c1d2c011306610044c1974011306890044c194c0113064f0044c30cc0113064b0044c34bc0113000f0044c179c011305e30044c02240133030b004cc0f3401330097004cc27bc01330623004cc29d4013304cf004cc062c013309bd03204025e00c6009785378025e017e086e8048c14f4012300a50048c02e401230a6f0048c1cac0123009b05a8402260b6a0089829e80226001e008981ed80226060a008983f58022606ea008983208022603160089848d80226014a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x270004c322c0013046d0004c327c0013074b0004c19840013065d0004c1a24001306530004c2e540013066b0004c199c001300110004c2b3c001307370004c13340013) (ReplayFast.packedGroup 0 0x13))))
def a10 : List (Nat × Nat) := [(1,0xf307882e01600a90530044012007), (4,0xf3070030016e0af04f0274080030), (8,0x7983801800b704f0274122040), (19,0xe283cc1c00c005b827813a040), (33,0x3880fa05e02bc13a08b), (51,0x1e60be05b8298132087), (65,0xe060f3037819009e02f), (66,0xaa806e030814009e03e01800bc04c02000f804401c004), (67,0x2aa07141e60b704c82100dc061028013c07c030017807c022004), (72,0xaa811104280ec06e03001680a4048011), (75,0xf8076030016809004001f00b004401c00b)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x310059c327c016706890059c194c01670b950059c19ac016706670059c1cdc0167042f0059c11f40167064f0059c30cc0167064b0059c34bc016709690059c196c0167065f0059c1b7c016709a10059c003c016705d50059c176c016703f70059c06fc016706650059c316401670d350059c1dbc016707430059c0ffc016700cd0059c2ce40167043f0059c27dc016700b30065c0f64019704f90065c0f0c01970c450065c316c019709210065c03dc019700ef0065c03ec019700cb0071c08c401c704890071c2ac401c7092b0071c2d9401c709350071c1cd4147d00b384b4802ce0cb600b3832f802ce0dbe00b38266802ce0cce00b38335802ce193e00b38257802ce006200b38267802ce019a00b38217802ce08fa00b383a5802ce0cc200b3832e802ce0d1200b38329802ce0c9e00b38619802ce0c9600b38697802ce019e00b380598038e093a00e384fc8038e151600e382a7831e2019b018d0066c003c019b04030066c176c019b0a930066c28f4019b00c30066c0824019b00a10066c2a0c019b0c2504ce402ce099a00b38267802ce031a00b38018802ce193e00b383a5802ce0cc200b3832e802ce0d1200b38329802ce172a00b38217802ce08fa00b38327802ce186600b38325802ce1a5e00b384b4802ce0cb600b3859c802ce13de00b384dd802ce13fa00b38067802ce087e00b38244802ce0c8200b38558802ce093a00b384ee802ce1b820838800dc0634003704af000dc00c400370c9f000dc19ac00370667000dc10bc0037047d000dc1d2c00370661000dc197400370689000dc194c0037064f000dc30cc0037064b000dc34bc00370969000dc196c0037065f000dc1b7c003709a1000dc003c00370071000dc032400370865000dc2a4c0037001b0059c0fdc016701bf0059c199401670c590059c1dbc016703ff0059c21ac016708990059c02cc13f9001b82578006e0062001b80078006e00e2001b85498006e031a001b84328006e03a6001b80648006e12d2001b832d8006e0cbe001b836f8006e1342001b83a58006e0cc2001b832e8006e0d12001b80668006e019e001b85488006e003600e385008038e099200e380ee8038e11d600e3821f8038e04ba0a568067c10bc019f047d0067c1d2c019f06610067c1974019f06890067c194c019f064f0067c30cc019f064b0067c34bc019f09ef0067c2784019f04890067c0774087d00cd825780336085e00cd823e803360e9600cd8330803360cba00cd8344803360ca600cd832780336186600cd8325803361a5e00cd800780336093a00cd84fc80336003200cc8009c1d2c002706610009c1974002700110009c2b3c002700270009c0024002700890009c11b4002704af0009c00c400270c9f0009c19ac002706670009c1cdc002704cd0009c10bc0027047d0009c1a24002706530009c193c00270c330009c192c00270d2f0009c25a40027065b0009c197c002706df0009c26840027000f0009c100c002705db0009c004c019f049d0067c27e4019f054f0067c0264019f00cd0067c018c019f00190067c033c01c708790071c23dc01c700f70071c028401c70b8f0071c15cc01c700970071c14b4133900cd82a780336006200cd80668038e10f600e3805f8038e019200e3848e8038e0f4e075e8066c153c019b00310066c03dc019b004f0066c2e7c019b075f0066c0334188d009981fb80266037e009983328026618b2009981ca81dba0027074b0009c19840027065d0009c004400270acf0009c009c002700090009c0224002704af0009c1a24002706530009c2e54002706670009c1cdc002704cd0009c25a40027065b0009c197c002706df0009c268400270caf0009c2804002700cf0009c0264002705a10009c1694002706b70009c27dc002705b70009c10fc002704d10009c00d4002500cf82368033e006200cf864f8033e0cd600cf839b8033e12d200cf832d8033e0cbe00cf836f8033e134200cf80078033e00c600cf85488033e01c600cf80648033e072a00cf84c08135201330667004cc12240133053d004cc1d2c01330661004cc197401330acf004cc11b401330031004cc19ac0133052f004cc327c0133066d004cc13340133042f004cc11f401330689004cc194c0133064f004cc30cc0133064b004cc34bc01330969004cc196c0133065f004cc1b7c013309a1004cc003c013309ef004cc0264019f02e10067c033c01d30b510074c2aa401d300ab0074c029401d300cb0074c21a401d307870074c316c01d301870074c042c01d301130074c13fc01d304c90074c21e401d306970074c23ac01d3057b03734033e0cda00cf81ec8033e0a4e00cf84fb8033e0cf600cf84178033e055600cf813b8033e05b60b10804cc122401330031004cc327c0133074b004cc19840133065d004cc1a2401330653004cc2e5401330667004cc0264019f03d900674038e006200e3864f8038e0cd600e380078038e00c600e385488038e019200e3843c8038e130200e381fb8038e0cca00e3862c81dba019f053d0067c10bc019f047d0067c1d2c019f06610067c1974019f06890067c194c019f064f0067c30cc019f064b0067c34bc019f000f0067c27bc019f0b510067c2aa4019f00a50067c032c019f03c50067c21a4019f07870067c061c019f03df0067c1324019f039103e740266091200998336802660cce009982178026608fa009983a5802660cc20099832e802660d1200998329802660c9e00998619802660c960099869780266001e009984fb8026615ca0099821f802660092009985948026612ba067a8044c12bc0113066d0044c0354011300d10044c1cf4011304890044c32bc093900098013800260cda000983a5800260cc20009832e80026002200098567800260e6e000980048022607c60089839e8022607320089803b802261a560d44803bc1d2c00ef0661003bc197400ef0689003bc194c00ef0b95003bc199c00ef05a1003bc2e4c00ef0489003bc037c00ef049d003bc2b8c00ef05a5003bc0bfc0d6d) (ReplayFast.packedGroup 3 0x43f0008c1224002306410008c1994002305a30008c294c00230c590008c34d400230cd7041c4002608da0009826680026085e0009823e800260e9600098330800260cba00098344800260ca60009832780026186600098325800261a5e000980078002600220009856780026004e00098333800260cd60009833680026193e000980048004e095e001380188004e0112001380098006e099e001b80c68006e0036006380598018e14ee0063843c8018e01ee006380278018e00c600cb80898032e10da00cb83af8032e018609a48059c13340167046d0059c1d2c016706610059c1974016700110059c2b3c016700270059c0024016700890059c004c016704cf0059c006c0167018d0059c12bc0167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65b0008c197c002306df0008c26840023000f0008c1754002305db0008c199c0023066b0008c2e5400230af90008c15440023005b0008c127400230a970008c2e640023075f0008c01c4002300c90008c027c00230ccb0008c305c00230a0f0008c1e9c002308990008c0f14002304c90008c27a4002309ef0008c26ec002303df0008c07f40023) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x310008c0024002304530008c1cdc0023042f0008c11f40023074b0008c19840023065d0008c1a24002306530008c193c00230c330008c192c00230d2f0008c25a40023) (ReplayFast.packedGroup 0 0x2304cd0008c0634002304010008c11b40023))))))
def a11 : List (Nat × Nat) := [(4,0x3cc1c00c005b827813a040), (8,0x1c407983801800b704f01c408003e01800bc02200a), (59,0xe203cc1e20ee06002dc15e09d0428100062011), (68,0xe203cc1800ae04f0100062011), (76,0x3b587101e60f106781840be01f), (102,0xe060f304001c40dc06101f00ec06e030017804401c008), (103,0x79830015a09d0200044014009)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f000ac1b7c002b09a1000ac003c002b05fd000ac009c002b0035000ac16dc09a10011826680046001200118000800460022001581f18005608a60015823680056085e0015823e800560e9600158330800560cba00158344800560ca60015832780056186600158325800561a5e001584b4800560cb60015832f80056001e00158337800560e76001585e8800561772001585eb800560d6a001580de800560ebe0015800d8005600e2001580e980056002a002584408009614ea002581e280096004a0031824e800c60992003184ef800c60062005182fe801460bf20051801380146034a005180cf81ee2006305e50018c0fd4006301b10018c134c0063039306924009e001e002782f18009e0bc2002782fe8009e0bf2002782058009e07e6002780d28009e101e04d0800ac25a4002b066f000ac1d2c002b0bd7000ac10bc002b047d000ac1984002b065d000ac1a24002b0653000ac193c002b0c33000ac192c002b0d2f000ac003c002b00150013c2784004f09bb0013c1224004f043f0013c1904004f09df0013c294c004f01af0013c1344004f05fd0013c06940bf1001182298004608da001182178004608fa001183a5800460cc20011832e800460d1200118329800460c9e00118619800460c96001186978004612d200118007800460bce001182f18004609f60011827c8004607860011801680046002e0011802c800460c7a001180088009e0cde0027839d8009e17ae002785ff8009e0c920027803a8009e00e2002785dd8009e14f6002780d78009e002a002784ef8009e0912002780068009e0b66002781658009e087e0027814e832da0023046d0008c1cdc002309690008c196c0023065f0008c1b7c002309a10008c1d2c002306610008c1974002306890008c194c002305e50008c199c0023066b0008c19b400230b950008c02240023073d0008c322c00230cd90008c02640023049d0008c1c14002300df0008c10fc002309210244400060012000182298000608da0001839b80006099a000184b4800060cb60001832f800060dbe000184d080006001e0001800080046005a0011800b8004600b2001180088009e0cd6002783368009e0aa200278013800c6150a00318373800c601320031828f800c6099e003180c682d62004f000f0013c01d4004f00710013c2c3c004f0a8b0013c0fd4004f01b10013c133c004f07c1026940046085e0011823e800460e9600118330800460cba00118344800460ca60011832780046186600118325800461a5e001184b480046001e00118206800460cde001185eb80046136e0011803882ffa000300090000c114c0003046d0000c1cdc000304cd0000c10bc0003047d0000c1d2c000306610000c1974000306890000c194c0003064f0000c30cc0003064b0000c34bc000309690000c196c0003065f0000c003c000300110000c0004004f066f0013c1cec004f0bd10013c2ee4004f06b50013c1d7c004f001b0013c01c4004f0c170013c279413bd001b80078006e0bb2001b82eb8006e0baa001b86428006e17fe001b80288006e00ba001b84b581a0a0003042f0000c11f40003074b0000c19840003065d0000c1a24000306530000c193c00030c330000c192c00030d2f0000c25a40003065b0000c197c000306df0000c26840003000f0000c178c000306670000c19ac00030c8b0000c15440003005b0000c0004003707b1000dc245c00370075000dc02a400370013000dc0f34003700f7000dc03bc00370c7d000dc29c409110013802d8004e001e001382ff8004e1662001381fb8004e0cca001381cd81dba0003066d0000c199c000303e10000c10bc0003047d0000c1d2c000306610000c1974000306890000c194c0003064f0000c30cc0003064b0000c34bc0003000f0000c004c0003075f0000c332400030001000dc01c40037009b000dc141c00370c17000dc219c003704c9000dc008c13cd001383358004e00b6001382a88004e12d20013832d8004e0cbe0013836f8004e1342001380078004e122e0013854b8004e00ea001380c68004e150a0013804c8133a0003066b0000c016c0003066d0000c0f840003042f0000c11f40003074b0000c19840003065d0000c1a24000306530000c193c00030c330000c192c00030d2f0000c003c00030cc90000c01d4000300710000c02ac000300bf0000c305c000304c90000c004c000304cf0000c0e640001001386658004e1526001380118004e13de09e68000c19b4000306670000c0f840003074b0000c19840003065d0000c1a240003000f0000c0004002709e70009c27d4002703df054f40006079200018007800060a7a000180008004e0ffe001385b38004e07f6001384cc81272002300090008c114c0023046d0008c1cdc002304cd0008c10bc0023047d0008c1d2c002306610008c1974002306890008c194c0023064f0008c30cc0023064b0008c34bc002309690008c196c0023065f0008c1b7c002309a10008c003c002305df0008c1774002305db0008c12bc002300310008c0044002704cf0009c004c00370667000dc19ac00370af9000dc02640037052f000dc15440037005b000dc2a140037049d000dc01d4003700ab000dc032400370105000dc32bc00370917000dc280400370489000dc1d7c00370899000dc14f400370997000dc2a3c0037004f000dc1b1c16e9001380188004e085e0013823e8004e0e96001383308004e0cba001383448004e0ca6001383278004e1866001383258004e1a5e001384b48004e0cb60013832f8004e0dbe001380078004e0cde0013839d8004e17a2001385ed8004e17ae001380de8004e0ebe001380418004e010e001380428004e087e001382838004e17da0bd48008c11b4002300310008c13340023042f0008c11f40023074b0008c19840023065d0008c1a24002306530008c193c00230c330008c192c00230d2f0008c25a40023000f0008c0634002300110009c19bc00270bd10009c07fc0027075f0009c02140027050b0009c141c16b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa29001ec1344007b0035001ec11b4007b0009001ec114c007b066b001ec016c007b0551001ec1a24007b0653001ec2e54007b066d001ec199c007b042f001ec11f4007b064f001ec30cc007b064b001ec34bc007b000f001ec00f4008308f50020c14ec008303cb0020c1474008307eb0020c0f34008303050020c17fc00830cf50020c2b9c008300ab0020c047c008304d30020c12bc008308db0020c1e44008303a90020c0044008304d50020c32541bf5003d8335800f608da003d839b800f612d2003d832d800f60cbe003d836f800f61342003d8007800f60baa003d82ed800f6047a003d867d800f60cca003d862c800f61a6a003d81d4800f609a6003d811c8253a002305b50008c15440023000f0008c179c002305e50008c2f7c00230c190008c0f14002303cb0008c1acc002306b70008c1fac0023028f0008c34c4002302890008c0c0c002305a50008c18f4002306eb0189400060012000182298000608da0001839b80006099a000182178000608fa000183a5800060cc20001832e800060d1200018329800060c9e00018619800060c96000186978000612d20001832d800060cbe0001836f8000613420001800780006000200118008800f60cd6003d8336800f60aa2003d839e800f60132003d8012800f60062003d800a800f6007a0041802082f7a006303f50018c06c4006307c102694009600b6002582a88009603a2002580e980096122e002583d882a12002b0969000ac196c002b) (ReplayFast.packedGroup 1 0x1ec16d4007b0969001ec196c007b065f001ec1b7c007b09a1001ec1334007b0737001ec1d2c007b0661001ec1974007b0001001ec2b3c007b))))
def a12 : List (Nat × Nat) := [(0,0x7983801800b704f010007c011), (8,0x3cc1c00d8068033c1800bc05d82dc16009e04e026412208802f017007c03b01b807c03a00e), (9,0x3b584781e60cf05f02bc0c203e01d807c03a016), (10,0x7102c00f3067830016e06102f01700a0040), (13,0x35784781e60e0030815009e03e00f807401c007), (18,0x5540b0817807c03b010007c03a011), (19,0x160079830017006102f01700a0040), (24,0x7983c41800bb030817408001d), (30,0xe203cc1e20e006c03401800b704f026411005e02e016c08003e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5184b4801460cb60051832f801460dbe005184d0801460e6e0051801a8014608da0051800780146002a0051844980146032e06e6800dc010400370011000dc002400370453000dc11b4003704cd000dc10bc0037047d000dc1d2c00370661000dc197400370689000dc194c0037064f000dc30cc0037064b000dc34bc00370969000dc196c0037065f000dc003c0037066f000dc1cec00370bd1000dc2ee4003706b5000dc06f40037001b0028c074c00a305fd0028c009c00a305f90028c16dc00a301a502684006e001e001b85ff8006e00360051802c81d7a008300110020c1d2c008306610020c1974008300010020c2b3c008300090020c114c0083046d0020c1334008309690020c196c0083065f0020c003c008305d90020c175c008305d50020c0fd4008301ab0020c06a4008301b10020c06bc008306e70020c25ac008304d30020c1a0c008300410028c103400a309df0028c063c00a300510029c258400a705c50029c00c400a708db0029c1d6400a706390029c133c00a7073d0029c102c00a703fd0029c0c7400a7031f0029c225c00a704af0029c086c1705005180048014608a600518266801460356005182eb8014612d20051832d801460cbe005182ea801460bb2005180d48014612d600518341801460e96005180d78014608da00518330801460cba0051800080146159e00518008801460082005184ef80146031e0051839b801460e76005186988014617a2005182178014608fa00518344801460ca60051832780146186600518325801461a5e00518337801460d6a00518264801460c12005182078014606c6005180d88014609a6005183738014607ea00518007801460bce005182f2801460bc6005182f08014600b600518542801460c2a005180e9801460816005183c7801460f6e005182d380146071e005181a480146099e00518359801460bee005182688014611ca005185f3801460dc600518407801460eaa005181698014605420cb68020c1334008301ab0020c175c008309690020c196c0083065f0020c1754008305d90020c06a40083096b0020c1a0c008306e70020c003c008306670020c19ac0083066d0020c28a4008300530020c016c008300310020c1344008305ff0020c133c00830cad0020c074c0bed001183a5800460cc20011832e80046000200118567800460012001182298004608da0011839b80046099a001182178004608fa00118344800460ca60011832780046186600118325800461a5e001184b4800460cb60011832f800460dbe001184d080046001e001182ec800460bae00118201800460baa0011801e800460cce00118335800460cda00118514800460a5e001182a88004600b600118268800460a820011801a800460022004181fa801060356004180e28010602e6004180d480106036200418018801060392004182648010612d60041826980106099e0041839e801060d06004183ac8010612aa0041802980106044a004181c98010600ea0041805f80106020a004181168010601fe0041847c8010612960041824e801060f4a00418287801060a72004184738010614d6004185138010613f60abe8008c1d2c002309690008c13340023003d0008c199c002306610008c1974002300010008c2b3c00230a290008c1344002305410008c11b4002300090008c114c0023066b0008c016c002305510008c14bc002307370008c10bc0023047d0008c1a24002306530008c193c00230c330008c192c00230d2f0008c196c0023065f0008c1b7c002309a10008c003c002300110020c0fdc008306e70020c06fc008300990020c071c00830afd0020c147c008305790020c1994008304cf0020c2404008300750020c08ac0083094b0020c1a4c00830c590020c1dbc008300fb0020c140c0083039b0020c21bc0083079102574004608da001180048004608a6001183a58004612d20011826680046007a001183358004600b60011833380046085e0011823e800460cc20011832e800460d1200118329800460c9e00118619800460c960011869780046001e001180088010603a2004180e98010617760041847a80106150a00418621801060a220041828e80106009e075e801ec2ef40cdd001181f8800460e9600118330800460cba0011800080046159e001180048004608a600118236800460e6e0011826680046085e0011823e800460d1200118329800460c9e00118619800460c96001186978004612d20011832d800460cbe0011836f80046134200118007800460bce001182f1800460bbe001182ec800460bae00118201800460bba001182ea800460bb600118333800460cd60011833680046172a001185148004609a2001182a080046006a0011844a8004607e6001180cb800460342001180b280046195a0011821f800460c82001182da8004604de0011801e80046099e0011839e80046116e00118675800460992001183a880046106a0011862c8004600220041803a801060152004180638010604560041862180106079a0041807b80106009e0041807d801060fd6004181858010613b6004185b280106115e004182d68010609120041842a80106059600418257801060c920041850c8010619ba004185ba80106125e049c8008c1cf4002304cf0008c1d2c002306610008c1974002300010008c2b3c0023026f0008c16d4002304d10008c11b4002300090008c114c0023005b0008c1cdc0023042f0008c11f4002306890008c194c0023064f0008c30cc0023064b0008c34bc0023000f0008c2eec002308f50008c0f140023053b0008c0f2c0023051d0008c1adc002307eb0008c0f34002303050008c17fc002300ab0008c02fc002300c90008c08b4002307a90008c0144002304af0008c1e440023004100084014604de005182ee801460bb60051860580146181200518463801460faa09908020c25a40083065b0020c197c008306df0020c177c008305dd0020c176c00830a830020c2dd4008306c10020c2a840083049d0020c0bd40911) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11839b80046001e001182f3800460bc6001183af800460c920011802c8004617760011843e80046078a0011800b80046079a001185678004614be00118643800460db200118698800460b6a001182ca80046105a07e88000c0024000304530000c11b4000307370000c13340003042f0000c11f40003074b0000c19840003065d0000c1a24000306530000c193c00030c330000c192c00030d2f0000c25a40003065b0000c197c0003000f0000c000400230acf0008c004400370041000dc006c009f06670027c19ac009f08c30027c28a4009f04d10027c0144009f01d10027c074c009f07470027c2c3c009f08f50027c1b9c009f051d0027c2a14009f0c430027c1e44009f05110027c013c0d91) (ReplayFast.packedGroup 2 0x1180e98004603a2001182668004608da0011800080046193e0011833780046037a001184b4800460e96001185e880046085e0011823e800460cc20011832e800460d1200118329800460c9e00118619800460c9600118697800460e760011835a800460f32001182078004607d2001180048004608a6))))
def a13 : List (Nat × Nat) := [(0,0x3cc1c00c005b827808003e), (8,0x16107983801800b704f0170080006), (30,0xd6065d0e283000c2051)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b832f8012e001e004b867e8012e14f2004b86808012e195a004b82698012e144204d08020c003c008305d90020c175c008305d50020c145c008308ab0020c2c24008301990020c25ac0d05001d800080076099a001d82178007608fa001d83a5800760cc2001d832e800760d12001d8329800760c9e001d8619800760c96001d86978007612d2001d832d800760cbe001d8007800760bce001d82f1800760bb2001d82eb800760baa001d8207800760ce6001d839d8007617a2001d85dc800760f32001d801e800761a6e001d846f80076087e001d828b80076003a0041818480106079a0041814f801060c920041827d80106000e004183208010613be004180208012e07e6004b80d08012e0322004b82688012e0d06004b84728012e0c5e004b84b58012e0816004b81c68012e1a22004b85f08012e0dae004b84b08012e15da049c8020c145c0083042f0020c11f40083074b0020c19840083065d0020c1a24008306530020c193c00830c330020c192c00830d2f0020c003c008308610020c20fc008305310020c151c008303c10020c278400830c9b0020c26e4008304890020c2b3c0083049d0020c0f14008302f50020c1b640fed0007800380106033e083e800ec145c003b0969000ec1d2c003b0bd1000ec10bc003b047d000ec1984003b065d000ec1a24003b0653000ec193c003b0c33000ec192c003b0d2f000ec003c003b05e7000ec1794003b05a7000ec0f94003b05b3000ec16dc003b0489000ec1344003b0be9000ec0684003b09df000ec2edc003b01af000ec1d7c003b0b05000ec0074008309610020c2eec008303d101884004608a6001182668004612d2001183a580046002200418023801060ce60041801e80102008f05b70023c1344008f04cd0023c16d4008f043f0023c0684008f04530023c145c008f03e50023c0004008f09690023c196c008f065f0023c1b7c008f09a10023c1d2c008f06610023c1974008f06890023c003c008f06670023c19ac008f066d0023c04ac008f00f30023c2524008f01290023c1544008f010f0023c1994008f006d0023c258c008f085b0023c18cc008f001b0023c00c4008f04cb0023c26d4008f018102674004608a60011800080046099a001184b4800460cb60011832f800460dbe001184d0800460e9600118330800460cba0011834480046001e001180088011e0cce004783358011e0cda004780958011e0252004783328011e12c6004783198011e09960047800d8011e008e004b80258013e0e6a004f81d48013e099e004f80c08013e0bee004f80138013e18ba004f80d4832b20097066d0025c006c009706330025c132c0097074b0025c19840097065d0025c1a24009706530025c2e54009704530025c13340097000f0025c1764009705d50025c134c009706a30025c06c4009705fd0025c0fc4009701830025c0604009701790025c05f400970acf0025c133c009704c90025c19040097028b0025c0bc4009703970025c1dc400970d630025c0b7400970deb0025c0ccc17590047800d8011e08a6004782668011e001e0047846d8011e0c36004782698011e072e004780d88011e099e004780c0817f2003704cd000dc102c003708db000dc186c003704d3000dc0e5c0037025d0267400460002001182668004612d20011832d800460cbe0011836f80046134200118007800460e96001182f1800460bc200118339800460cde001183cc80046007a0011846f80046004e0011821f80046035e001182648004613be0011830480046116a001183148004608160011803780046101e04d08000c1334000309690000c196c0003065f0000c1b7c000309a10000c003c0003074b0000c1764000305d70000c1754000307370000c11b4000300090000c114c000300010008c0fa400230c9f0008c19bc00230bb90008c00f4002301bd0008c004400370041000dc009c003701a9000dc06c4003701af000dc25ac003704d3000dc277c00370683000dc006c008f018f0023c1dec008f01310023c102c008f07c303324010612d20041832d801060cbe0041836f801061342004182da801060b6e0041821f8010609a2004180d08010600de0d128008c13340023046d0008c000400230c9f0008c19bc002301bd0008c25a40023074b0008c2f440023042f0008c11f4002306610008c1974002306890008c194c0023064f0008c30cc0023064b0008c34bc0023073b0008c1ad4002307990008c2ee4002303e90008c0024002304530008c196c0023065f0008c003c002305d90008c175c002305d50008c074c002300110020c06a4008301b10020c25ac008304d30020c1a0c0083001b0020c04b400830a770020c258c008303cd0020c012c008306210020c16d4087d001b83a58006e0cc2001b832e8006e12c2001b82e2818e2002301d70008c074c002304cd0008c11b4002300010008c327c0023066f0008c06f4002309690008c1d2c00230bd10008c10bc0023047d0008c19840023065d0008c1a24002306530008c193c00230c330008c192c00230d2f0008c1cec002306b50008c1e6400230bb90008c2f6c002303e90008c0024002304530008c1cdc0023065b0008c197c002306df0008c26840023000f0008c179c002305e50008c178c002305d90008c175c002305d50008c176c00230011000dc13ec0037067b000dc006c00830a770020c21f4008309610020c0f440083005d0020c18e400830bcf0020c25ac008305a70020c0f9c008305c50020c0f7c008302dd0020c1a0c00830d210020c134c008304af0020c057c008303db0020c020c008301350020c21dc008306650020c0104008f073d0023c34d4008f03af0268401060bae004182ea801060bb2004184b5801060d0600418122801060dbe004184d0801060806004182ed8010600de004186568010611fa004184a7801060aee00418366801060446004182b7826720037074b000dc19840037065d000dc1a24003705e7000dc178c003703cd000dc011c00370a5f000dc16d4087d) (ReplayFast.packedGroup 4 0x11e085e0047823e8011e0e96004783308011e0cba004783448011e0ca6004783278011e1866004783258011e1a5e004784b48011e0cb60047832f8011e0dbe004784d08011e001e004782f28011e0f1a004781548011e0b86004783338011e0256004780948011e0cca004784b18011e0c66004785798011e17220047866c8011e0996004785678011e093a004780c18011e166e004782448011e172600478470834a2002300010008c1334002309690008c196c0023065f0008c1b7c002309a10008c1d2c002306610008c1974002306890008c003c002305e30008c114c002300110023c0744008f01cf0023c08d4008f001d0023c199c008f066b0023c19b4008f00470025c04ac009700f50025c03cc009701290025c04440097010f0025c1994009709630025c006c0097004b0028c252400a3043f0028c0a6c00a30c7d0028c122400a3004f0028c134c00a308db0028c0ea400a307350028c133c00a301e903fe4013e03620b208025c1d2c009706610025c1974009706890025c194c00970b950025c19ac009706670025c114c009700010025c1334009709690025c196c0097065f0025c179c009705e30025c176c009703f30025c01040097043f0025c0a6c0097030b0025c31f4009702cd0025c012c009f03cb0027c1adc009f07eb0027c161c009f0d290027c2e5c118d004b82298012e0cd6004b82a88012e099a004b84b48012e0cb6))
def a14 : List (Nat × Nat) := [(0,0x1e60e006002dc13c040), (3,0x4600c2049010006402c007), (8,0xf3070030017c0b704e017808003f), (13,0x1fe0f3070030017c0bb0578270102040), (14,0x71423811807983801800be05b817808001d), (32,0x1abc23811807982700c205901d80dc03a019), (35,0x8803cc1800be05d82dc13e09d030810007e03b), (39,0xb082000fa07a030808003a01a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4785cb8011e145e004784908011e1a52004782448011e077e004781668011e095e0047806a832ea0053074b0014c19840053065d0014c25a4005300110014c28a400530acf0014c16dc0053051f0014c06ac0053066b0014c1544005306890014c194c00530b950014c0fdc0053000f0014c179c005305e10014c216400530cfd0014c008c005303d10014c1274005309d70014c28bc1a6d001f82298007e0a3e001f82668007e0356001f84b48007e0022001f83358007e0aa2001f83a58007e0cc2001f832e8007e0d12001f83298007e172a001f83338007e0002001f82178007e08fa001f83278007e1866001f83258007e1a5e001f80078007e03a2001f80e78007e10b2001f84538007e0052001f82688007e1452001f82db8007e159e001f80118007e003e0047824e8011e0ebe004785cb8011e11520047833d8011e135a043e8014c25a4005304cd0014c00440053066b0014c003c005304530014c147c005305510014c074400530cfd0014c0454005301130014c0f44005302450014c08d4005301d70014c073c005301ab0014c199c0053052f0014c0fdc005300010014c196c0053065f0014c1b7c005309a10014c1014005305410014c00d4005301970014c15e40053094f0014c3184005306990014c2274005304d30014c19940053079d0014c03e4005308db0014c0ea4005306330014c10fc005304cf0014c12bc005309d70014c0f1c19ed001b84b48006e0022001b83358006e0aa2001b83a58006e0cc2001b832e8006e0d12001b83298006e172a001b83338006e07ee001b832d8006e0cbe001b836f8006e1342001b83278006e08fa001b80078006e0bce001b82f28006e0bc6001b82ec8006e0bae001b82ea8006e1186001b80bb8006e0376001b80db8006e036a001b83328006e12d6001b83578006e0ede001b83f08006e0d06001b837a8006e0816001b80d58006e0a3e001b800d800a603a2002980e7800a6048a0029842c800a619fa00298453800a607a20029808a800a606260029866c800a6142600298173800a6093a00298269800a613ae002980148011e0e6a0047821f8011e1a9e004780d082522003701ab000dc003c003705e7000dc178c00370893000dc2c4c003703f3000dc065400370197000dc10fc00370641000dc1ee40037029b000dc276c0037030b000dc34ec003702cd000dc30b413ad0005800080016099a000584b480016000a001b80088006e0cda001b80238006e0cd6001b82298006e12d2001b82668006e0022001b83368006e0cce001b81fb8006e0cb6001b832f8006e0dbe001b84d08006e0e96001b83308006e0cba001b83448006e001e001b82f28006e0bc6001b82ec8006e0bae001b82ea8006e0256001b80948006e0222001b80878006e0212001b83328006e12c6001b83578006e0fc2001b83198006e0036005382678014e0996005380c08014e036e005380da8014e12d6005383418014e03560053828f8014e19fa005380e88014e047a005384498014e15b6005380cb8014e0e6a04d28008c196c0023065f0008c1d2c002305d90008c175c002305d50008c19bc00230bb90008c06dc002301b50008c25ac0d050005800080016099a00058008800160096000580028014e008e005383368014e0f320053846f8014e087e005380298016609aa0059802c8017609a2005d80d0801fa00b3043f002cc1d2c00b30969002cc133400b3003d002cc2ee400b3066f002cc196c00b3065f002cc003c00b305d9002cc175c00b305d5002cc16dc00b308e5002cc009c00b3040b002cc22d400b309cd002cc277c00b30683002cc069c12d5005383a58014e12d20053801e8014e0cde005383398014e0cb60053832f8014e001e005382ea8014e0bb60053869a8014e0816005386288014e14ae005380d08014e0e6a04d28023c012c008f042f0023c11f4008f074b0023c1984008f065d0023c1a24008f06530023c193c008f0c330023c192c008f0d2f0023c1794008f078d0023c0aa4008f05c30023c011c00a706670029c029400a700b90029c03b400a700f10029c04a400a709630029c2bcc00a70b910029c336400a70acf0029c127400a700510029c122400a70b930029c23841a510051806f801460a4a0051853782d420097074b0025c19840097065d0025c18ec12c1000580ea80016039a000580e780016085e0005823e800160e9600058330800160cba00058344800160ca60005832780016186600058325800161a5e000584b480016001e000582f3800160bc600058023800160cda00058339800160cde0005839d8001617a2000583cc80016007a0005846f80016087e000580258001609aa0005808c80016025e000584b18001615d600058244800160a8e000580288001609a2000582db800161a42000581848001607b60005816680016079a0005832480016000a0053841f8014e10be005381f98014e0a6e005383178014e07f608908028c1d2c00a30bdb0028c196c00a3065f0028c1b7c00a3071d0028c2ee400a30bd10028c076c00a302510028c073c00a309a10028c003c00a305d90028c175c00a304030028c175400a305db0028c01bc00a30b4d0028c226c00a309df0028c087c00a3021d0028c1a0c00a3099d0028c25ac00a301690028c069c00a308ff0028c01a400a3075f0028c285c00a30c210028c142400a3050d00ba4012e0f32004b83378012e0ce6004b80eb8012e0436004b84b48012e0baa004b82ed8012e1a6a004b83198012e0706004b862b8012e0d4a004b82058012e095e004b81ff8012e099e004b805b8012e009600518244801460dae0051806b801460b6e005186c4813420097066f0025c10bc0097047d0025c1d2c009706610025c1974009706890025c194c0097064f0025c30cc0097064b0025c34bc0097073b0025c25a400970bd10025c1af4009706730025c34dc009705e70025c178c009705b30025c238400970d210025c34a4009703db0025c0a9c009708770025c1f6c009700dd0025c0b04159d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4782bc8011e0cce004782a08011e0a3e004783358011e0aa2004782978011e085e0047823e8011e0e96004783308011e0cba004783448011e0ca6004783278011e1866004783258011e1a5e004784ca8011e14fe004780c68011e0c82004782648011e099e004783528011e09aa004785058011e18c6004782698011e0456004784838011e071e0047842c8011e114e004783c18011e078a004780118011e193a0047867c8011e10420047824e8011e077e0047821f8011e0686004784f5834a2005304cd0014c06ac005309690014c0044005300010014c003c0053074b0014c19840053065d0014c28a4005305b70014c2b3c005300290023c10fc008f08e50023c0664008f040b0023c3194008f08930023c0634099d002983a5800a60cc20029832e800a612d200298008800a6145200298567800a60b6e0029800d800a6099600298344800a60ca6002985ca800a607ee00298217800a608fa00298327800a6186600298325800a61a5e002982f3800a60bc6002982f0800a6053600298185800a607b6002980148011e01520047805e8011e018e0047802380166093a00598029801660912005985778016612420059869b80166055a09d68029c19ac00a706670029c14f400a1004782f38011e0b6e004782f18011e0536004781858011e0e96004783308011e0cba004785148011e159e004783448011e0ca6004785ca8011e085e0047823e8011e0c9e004786198011e0c96004786978011e0bc2) (ReplayFast.packedGroup 1 0x11e12d20047832d8011e0cbe0047836f8011e13420047801a8011e001e004780d58011e032e004784498011e07e2))))
def a15 : List (Nat × Nat) := [(2,0x3cc1c00c005f02dc08003f), (8,0xcba1c507983000c205f), (13,0x3cc1800be05d82dc13e06102f813c08001d), (15,0xb083cc1c00cf06002ec16e09c02f815408003e), (20,0xb003e41e60e006002f81760b702f815408001d), (35,0x1c40b003cc19e0c005f027c0f206102a810003a011), (37,0x3cc1800be04f827408003a), (40,0x55409604a007603801680a404c011), (41,0x2aa071025812801680a404c011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9002ec03ac198d004783338011e0602004780008011e053e004781e68011e079e004781ef8011e0e96004783308011e0cba004783448011e0ca6004785ca8011e0cd6004782668011e085e0047823e8011e0c9e004786198011e0c96004786978011e001e004785148011e11ca004785678011e18ca004782678011e031a004780148011e1a52004782d08011e1726004786f58011e0d6e004784248011e0912004781ec8011e0b4a004780758011e093a004783758011e0122004782a78011e166e004785bb8011e0996004782648011e0c66004781bd830d2005306670014c14fc0053074b0014c19840053065d0014c1a24005306530014c2e540053066b0014c10bc0053047d0014c193c00530c330014c192c00530d2f0014c003c005305e50014c0f0c00530b970014c010c005309e10014c1274005304af0014c153c005300d30014c2ecc00530c790014c26ac1525001f83a58007e0cc2001f832e8007e0d12001f83298007e0c9e001f821f8007e05360c54800dc1d2c00370661000dc197400370689000dc194c00370969000dc133400370011000dc2e540037066b000dc0fdc00370005000dc00040037065b000dc197c003706df000dc2684003705e7000dc1794003705e3000dc177c003705d9000dc175c003705d5000dc176c00370453000dc006c003f04cb000fc007c005309af0014c1994005306af0014c1dbc005307e10014c18cc005304cf0014c0ffc0053040b0014c12bc005300290023c10fc008f05b50023c0a6c008f00590023c0c2c008f0acf0023c0f6c008f018d0023c0174008f0d370023c011c00bf08a5002fc134400bf0735002fc0c3400bf02ad002fc30b400bf04d3002fc248400bf0489002fc20a400bf0a9d002fc2bdc00bf049d002fc190400bf0951002fc0dd400bf05ad048f401760bba005d82be8017611ae08cc8023c18cc008f04af0023c0374008f029b0023c1d2c008f06610023c1974008f06890023c194c008f0b950023c10bc008f047d0023c193c008f0c330023c192c008f0d2f0023c34dc008f08a50023c0ab4008f0c2d0023c2484008f03bf0023c1224008f0c1d0023c083c008f0213065d400a6099a00298000800a608a60029800d800a60996002984b4800a60cb60029832f800a60dbe002984d0800a60bae002982ec800a60baa0029800f800a6135e00298332800a60c6600298257800a607ee00298357800a6099e00298008800a60cd600298333800a60a5e00298002800a6085e0029823e800a60e9600298330800a60cba00298344800a60ca600298327800a6186600298325800a61a5e00298007800a60a7e00298023800a6079a0029814f800a600ba002980d0800a60052005f84a48017e00be006180308018e00da0063805d8018e0202006384b58018e0d06006382b48018e01fe0063804f8018e0e56006383248018e0cf2006385cb8018e093a0063806982d0200bb0969002ec133400bb0011002ec199c00bb0047002ec0c0400bb03cf002ec000400bb0453002ec006c00bb04cb002ec196c00bb065f002ec1b7c00bb09a1002ec175c00bb05d9002ec175400bb001f002ec26bc00bb0665002ec18cc00bb04af002ec0fdc00bb05e5002ec178c00bb07e1002ec102c00bb076f002ec0ffc00bb06af002ec133c00bb066b002ec001400bb042f002ec11f400bb074b002ec198400bb065d002ec1a2400bb0653002ec193c00bb0c33002ec192c00bb0d2f002ec003c00bb04d1002ec1cd400bb0a29002ec2b3c00bb083d002ec063400bb0b17002ec354c00bb03bd002ec26ac00bb0cbd002ec27840199004782298011e0a2e004781e78011e099a004780008011e0036004782658011e12d20047832d8011e0cbe0047836f8011e1342004782eb8011e0bb2004782ea8011e003e004784d78011e0cca004783198011e095e004781fb8011e0ede004781ff8011e0d5e004782678011e0bca004782f18011e0fc2004780088011e0cd6004782a88011e000a004782178011e08fa004783a58011e0cc20047832e8011e0d12004783298011e0c9e004786198011e0c96004786978011e001e004783b28011e07a2004780148011e09a20047839a8011e1452004782db8011e09a6004785678011e107a004786808011e162e004786a98011e0fbe004780638011e078e0b9c8014c114c005305170014c0f3c005304cd0014c00040053001b0014c132c005309690014c196c0053065f0014c1b7c005309a10014c175c005305d90014c17540053001f0014c26bc005306650014c18cc005304af0014c0fdc005305e50014c178c005307e10014c102c0053076f0014c0ffc005306af0014c133c005300110014c199c005300050014c003c005304050014c3134005300290023c0fd4008f01c50023c06a4008f01af0023c1d64008f096b0023c1324008f03fd0023c0e4c008f06830023c1274008f0b2f0023c034c008f020b0438400a6034200298333800a60a7e0029828b800a60cd6002982a8800a6001e00298201800a60bb60029842d800a600da00298063800a603a200298115800a610c200298449800a616be002983d2800a601ee002980f1800a6040e0029850c82672003f04cd000fc0004003f0453000fc006c003f04cb000fc25a4003f0011000fc19ac003f0551000fc199c003f03f7000fc0014003f03d5000fc196c003f065f000fc1b7c003f09a1000fc003c003f074b000fc1984003f065d000fc06ac003f051f000fc007c005300290023c1344008f05410023c00d4008f01970023c15e4008f08930023c011c00bb0acf002ec016400bb043f002ec017400c703cd0031c03ec00c707650031c340c00c703d10031c08ac19f9005d82bc801760cce005d82a0801760a3e005d82b0801760abe005d8335801760aa2005d84a48017616d2005d8036801760452005d8482801760442005d842c801760f06005d868e801760a02005d854c801761146005d80b7801760386055c802cc179c00b305e3002cc16d400b3029b002cc2a540615) (ReplayFast.packedGroup 3 0x74b0014c19840053065d0014c1a24005306530014c2e54005302a90014c0c4c005300050014c196c0053065f0014c003c005305d90014c175c005305d50014c0f340053029f0014c0c04005300470014c1344005301a10014c00a400bb04cf002ec1abc00bb04d5002ec070400bb09af002ec088400bb051b002ec15e416d1002981e9800a6003e002982f3800a60bca002983a5800a60cc20029832e800a60d1200298329800a6172a00298154800a60626002981ef800a600ba00298694800a618d6002980148017e0fb6005f816082b3a00bb0261002ec1d2c00bb0661002ec197400bb0689002ec194c00bb0b95002ec24ec00bb05a1002ec2e4c00bb0acf002ec1adc00bb0489002ec0f6400bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d832d801760cbe005d8007801760bb2005d82eb801760baa005d80dd80176135e005d8265801760332005d869b8017618a6005d8148801761726005d8244801761402005d80058017601aa005d858f81e1a005309690014c1334005300110014c199c005300010014c0fdc0053001b0014c0f4c0053001f0014c14fc005305e70014c17940053) (ReplayFast.packedGroup 1 0x5d81e38017607a6005d83a5801760cc2005d832e801760d12005d83298017612d2005d800880176172a005d83338017607ee))))
def a16 : List (Nat × Nat) := [(13,0xf3070030017c0bb05b82700be040), (15,0x1e60de06002f81760b704f8100038018), (20,0xf3070030017c0bb05b825c0be040), (35,0x1c407c83cc1c00c005b82ac13a09a04b810007c019), (44,0x79837817c0bb05b827c132091), (46,0x79830017c0b704f827412c08f03f81840be04001f00a8032011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e10034c11b400d304670034c16940c0d0061839b801861186006182be801860bae006181e7801860eee00618334801860cda006182e1801861726006181de8018619160061833380186001e006183a5801860cc20061832e801860bca0061802480186193e006183d88018600c200698344801a609120069824e801a6001200698329801a600160069866c801a605ae006982d2801a6050600698327801a6190600698380801a600e600698055801a605d600698553801a60e8204ce8030c327c00c306670030c012400c305a10030c19b400c305c30030c14fc00c3066b0030c14bc00c306690030c0f3c00c3000f0030c1d2c00c306610030c197400c306590030c195400c305e70030c178c00c305e10030c33cc00c305b10030c181c00c3030b0030c0f6400c305a50030c2e9c00c303db0030c12ac00c3000b0030c222400c30c8f0030c282c00c300a70030c02ac00c300ff0030c12a400c3085f0030c21ec00c309310030c089c00c30da10030c146c00c301bf03b04017e0bca005f83a58017e0cc2005f832e8017e0d12005f83298017e172a005f80218017e1916005f83368017e0cd2005f82178017e08fa005f83278017e1866005f83258017e1a5e005f84b48017e0cb6005f832f8017e0dbe005f84d08017e001e005f86948017e059a005f802f80186099a006186ee801860e6e00618236801861a56006180318018600420061824e8018613660061816b80186099e006183b68018619b6006181cd8018609120061826a80186001600618666801861416006186408018611d604c88010c199c004300490010c14fc0043066b0010c0184004300b10010c27840043067b0010c008400d30a2b0034c015c10ad0063839b8018e07c60063839e8018e0732061e8030c19ac00c3054f0030c327c00c306670030c012400c3053f0030c2ecc00c3067b0030c1ec400c307810030c006400c3007104324017e0cd2005f81668017e0bca005f83a58017e0cc2005f832e8017e0d12005f83298017e172a005f80218017e1916005f83368017e0bce005f82f18017e07f2005f80008017e0552005f814f8017e0626005f866c8017e0616005f81ef8017e093a005f83358017e0cce005f82178017e08fa005f83a58017e0cc2005f832e8017e0d12005f83298017e0c9e005f86198017e0c96005f86978017e001e005f82d98017e0b6e005f82448017e09a2005f80058017e01be005f82928017e0342005f802e8017e00be006180538018601820061853782cca00bf0525002fc037c00bf000b002fc19ac00bf054f002fc199c00bf053f002fc249400bf095f002fc03dc00bf00bb002fc2ecc00bf0a6f033d401760a4a005d806f801760016005d8335801760cce005d82be80176077a005d8048801761982005d84348017610ae005d8610801760a22005d805380176163206788019c00040067004b0019c0014006704cd0019c12bc00670033002ec16cc00bb08e1002ec013400bb005d002fc2e4c1a51005d833380176085e005d823e801760e96005d8330801760cba005d8344801760ca6005d8327801761866005d8325801761a5e005d8007801760786005d85cb8017613c2005d824e801760a9e005d80688017618f2005d84348017610ae005d8010826aa009b04cd0026c003c009b05e50026c178c009b05e10026c060c009b018d0026c061c009b018b0026c132c009b04cf0026c1324009b06410026c0e0c009b0c670026c1354009b0c690026c282c09a500338257800ce0cce00338217800ce08fa003383a5800ce0cc20033832e800ce0d1200338329800ce0c9e00338619800ce0c9600338697800ce12d20033832d800ce0cbe0033836f800ce134200338007800ce091200338500800ce01aa0033859d800ce093a00338019801360306004d80c3801360996004d8264801360706004d847580136141604d48019c1224006700d50019c002c006706670019c14fc0067042f0019c11f40067074b0019c19840067065d0019c1a24006706530019c193c00670c330019c192c00670d2f0019c25a40067065b0019c197c0067000f0019c1764006705d70019c1754006700290019c26ac006700330026c2ca4009b0a710026c1464009b04cb0026c03ec009b004d002ec029c00bb024d002ec075400bb0383002ec28b400bb0863002ec005400bb04d5002ec1a0c00bb01cb002ec1eb412d50029806a800a60f0e0029806183452003f0667000fc012c003f074b000fc1984003f065d000fc1a24003f0653000fc193c003f000f000fc31dc003f05ef000fc166c003f02c1000fc2b3c003f001f0014c135400530a0b0014c00a400bb0d29002ec34dc00bb0d3b002ec238400bb04cb002ec12bc00bb0489002ec060c00bb02050620400a60b36002981e3800a60cce00298217800a608fa002983a5800a60cc20029832e800a60d1200298329800a60c9e00298619800a60c9600298697800a6001e002982f2800a6172600298244800a6001600298014801760522005d866c801760996005d824e801760306005d806f801760a4a005d804882cda005303df0014c25a40053065b0014c197c005306df0014c26840053000f0014c12bc005306eb0014c0354005307870014c23ac005300c30014c132400530187068a4007e0e96001f83308007e0cba001f85678007e078e001f80078007e0d5e001f83b78007e099e001f81ff8007e05ce001f80c68007e095e001f837a8007e16e6001f869b8007e17260488800dc001400370001000dc133400370969000dc196c0037065f000dc1b7c003709a1000dc1d2c00370661000dc197400370689000dc194c0037000f000dc179c003705e5000dc0fdc00370011000dc199c00370b95000dc006c003f03d3000fc0aa4003f0313000fc0f7c003f001f0014c00a400bb0c77002ec17bc00bb03c7002ec0b0400bb0acf002ec017400bf0665002fc1abc00bf076f002fc133c00bf03ff002fc0b9c00bf018d002fc12bc00bf06f5002fc2dcc00bf0d37002fc2e4c0911) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x74b0052c1984014b065d0052c1964014b06550052c1764014b05d70052c1754014b009f0052c029401630d2f0058c192c01630c330058c193c0163068b0058c194c0163000b0058c195c016306890058c196c0163054d0058c050c0163065f0058c051c0163014d0058c1b7c01630d510058c2a9c016309a10058c07a40ced00a58333802960a7e00a58335802960cd200a5800780296085e00a5821a80296086600a58214802960a9a00a580a18029603d200a5800580296028e00a580a682a9a013f0521004fc148c013f047d004fc11e4013f054d05a1401c60e9600718330801c60cba0071832c801c60caa00718346801c608f600718215801c6186600718325834ba00d3066d0034c19a400d3) (ReplayFast.packedGroup 2 0x698334801a60cda006982e1801a61726006982d0801a60bce006982f2801a60bc200698038801a619b20069816b801a60b4a00698141801a60e0200698303801a60b5e00698175801a60b6e00698052801a60552006983c2801a6193e00688052c199c014b053f0052c19ac014b06690052c003c014b))))
def a17 : List (Nat × Nat) := [(13,0x7983801800be05d82dc0be040), (15,0xe203cc1bc0c005f02f016e0ab04f8274134096030810007c019), (16,0x155038808a042014006002d010007c032011), (20,0xa003e01b80bc054029010004401c008), (25,0x7101e60e006f830017c0bc05b82b813a05e02000a8032011), (38,0xe203cc1c00df06002f017009f04e8144080011), (46,0x2aa071011408503c81840a002d0148080032011), (47,0x3880f306002bc13a0840280100032011), (48,0x5540e203cc15e09e04e8214080030016007c032011), (49,0x7982ec15e0a604f0238080031), (52,0xaaa1c407982bc13a08501800b0032011), (56,0x2aa83cc15802c), (79,0x79830015003e01d808c032011), (82,0x15543880f807983c01800a801f00c0032011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6981e7801a60afe006982be801a60e9600698330801a60cba0069832c801a600d200a383938028e02a600a38051802e6001600b98638802e6138600b9804d802e60cf200b98697802e6014a00b98325802e60eba00b984ff830ca0147066d0051c0f54014707330051c1c9c014702430051c053c0147014b0051c051c01470c9f0051c199c014700490051c19ac0147000f0051c1754014704930051c1234014704950051c2ec40147099f0051c24540147025b0051c25b4014703f70051c1c6c01470ab70051c1abc1961006980a5801a6028e00698335801a60cd200698336801a60b86006985c9801a6193e0069804f801a60cce00698024801a607aa006981de801a6001e006983a5801a60cc20069832e801a60cb20069832a801a6080600698461801a600d200a382498028e12e200a383458028e085200a385d88028e0ca600a386198028e0cae00a383258028e0cb600a386978028e0cbe00a386448028e139200a3863d8028e107e00a383a782a6a00d3000f0034c052c00d3002d0034c053c00d3014d0034c051c00d3066b0034c19a400d3066d0034c170c00d30b930034c327c00d3009f0034c199c00d3053f0034c0f3c00d303bd0034c15fc00d3057d0034c1d2c00d306610034c197400d306590034c100c00d3000b0034c31c400d30aa70034c270c00d3009b0034c028c00d306790034c34bc00d300a50034c192c00d307c50034c36b400d30c330034c1d8c00d309ff0034c282c00d30069005cc13d401730a6d035d400b6193e002d801681e0200bb0669002ec199c00bb066d002ec170c00bb05e7002ec178400bb05a1002ec16bc00bb0301002ec0bf400bb05b7002ec181c00bb0b93002ec14fc00bb066b002ec003c00bb005d005cc1e140173054d005cc02e4017f0731005fc1bc4017f0465005fc11d4017f064f005fc002c017f00e7005fc194c017f0143005fc195c017f0147005fc0534017f065b005fc2564017f0aa7005fc197c017f01a1005fc07a4017f06df005fc369c017f0473005fc2684017f07c5005fc36b4017f0665005fc282c0cc500b98335802e60a9a00b983c2802e60cd200b98333802e60cda00b982e1802e60bce00b982f0802e60b4200b982d7802e6060200b98303802e6172600b9829f802e60afa00b98007802e60e9600b98330802e60cba00b9832c802e60caa00b982eb802e60bba00b98154802e6017200bf84e5802fe127a00bf8161802fe137e00bf81e3802fe052600bf81e2802fe0b0600bf8141802fe0b1a00bf8425802fe070a00bf82f5802fe18de00bf81c3802fe028600bf840c802fe028a00bf8489819020173066d005cc179c017305e5005cc199c01730669005cc170c017305e1005cc1684017305af005cc0bf4017302a9005cc0c4c017303df005cc19ac01730b93005cc181c01730785005cc027c0173054d005cc0c04017305b7005cc14fc0173000f005cc1d2c01730661005cc197401730659005cc19540173002b005cc02e4017f048f005fc124c017f0c0f005fc0684017f0265005fc051c017f014f005fc0764017f0233005fc1e74017f0b6f005fc0f04017f000d005fc1904017f00bf0060c0a14018302830060c122c01830c6f0060c1e6c090500bf82d0802fe0c2e00bf8415802fe07ea00bf8199802da0173066b005cc153401730785005cc199c0173053f005cc0ef40173000f005cc17940173000b005cc039c01730143005cc051401730147005cc053401730151005cc0554017309c3005cc2564017300b3005cc068401730677005cc13d4017309a1005cc1b7c0173065f005cc196c01730657005cc194c0173064f005cc30cc0173064b005cc34bc01730b53005cc258c01730cd9005cc18cc01730973005cc139401730183059b402ce001e00b38334802ce0cce00b38005802ce154e00b3829f802ce138600b38335802ce079e00b381de802ce0afe00b382be802ce1b4e00b38274802ce0cbe00b380c9802ce033600b380f0802ce03ca00b3832d802ce0ec200b38367802ce0cae00b384ad802ce0ca600b38327802ce186600b386a7802ce0c9600b385b0802ce1a5e00b3804d819e20057066d0015c0aa40057066b0015c1534005705c30015c199c0057053f0015c003c005705e50015c1784005704090015c378400570c5f0015c282c005701450015c051c0057014d0015c0764005700b10015c1c9400570c690015c0fd4005700b30015c0fdc00570c770015c0f1c005700b70015c002c005700e70015c2564005708670015c343c0057002b005cc071c09ad00b78007802de091e00b78249802de091600b780d0802de030e08928059c10240167066d0059c003c01670a0b0059c317c016701470059c0534016700b10059c1c94016703f50059c0764016700b3005bc123c016f0493005bc0684112900b383c2802ce001e00b38005802ce01ce00b38059802de09d200b7826d802de030e08c08059c003c01670c5f0059c0534016706690059c199c016701470059c2a9c0167024f0059c08cc0167066b0059c1534016707850059c14fc016702210059c2e8401670b4f0059c378c016701e10059c17d4016705710367402c6092a00b18275802c609e600b180d08256200bb0669002ec19b400bb05c3002ec2e4c00bb05a1002ec15fc00bb000f002ec1d2c00bb0661002ec197400bb05e7002ec179400bb05e1002ec1a2400bb047d002ec10bc00bb0489002ec134400bb046d002ec194c00bb02a9002ec193c00bb0313002ec30cc00bb03df002ec192c00bb0d2f002ec02c400bb00b3002ec133400bb001b002ec007c00bb0033002ec336400bb049d002ec0174016f0183005bc061c016f04cb005bc1324016f0633005bc31a4016f04d5005bc282c09a500b38336802ce055200b382e1802ce001e00b38161802ce137e00b38425802ce070200b381bc802ce09aa00b385058134a016309690058c196c0163065f0058c1b7c016309a10058c19ac016306690058c199c016300050058c04ac016309bf0058c0e040cc9) (ReplayFast.packedGroup 3 0x85f005fc270c017f0537005fc34bc017f064b005fc30cc017f068b005fc2c64017f00b3005fc3434017f07af0544402e60cd600b982a6802e6001e00b98333802e60a7e00b9864f802e6028600b980a5802e6028e00b980a2802e6009200b981ea802e6191200b984e4802e618f600b983d8802e6128200b98671802e6107e00b982b2802e610d200b9828d802e6038e07608051c0f240147074b0051c19840147065d0051c1964014706550051c0364014700e10051c039c01470c6f0051c2954014704850051c1ccc014703990534401a6001e006980a5801a6005a006980a6801a6028e00698335801a60cd200698336801a60b86006985c9801a6193e0069804f801a607aa00698333801a60a7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69832e801a60cb20069832a801a60a9a00698051801a6028600698034802e6028e00b980a5802e6029a00b980aa802e6017200bf805f80306001600c1834580306085200c18619803060c960d2e805fc003c017f002d005fc327c017f0667005fc0124017f053f005fc1d2c017f0661005fc1974017f0659005fc1954017f0403005fc20fc017f) (ReplayFast.packedGroup 1 0x698335801a60cd200698336801a60b86006985c9801a6193e0069804f801a607aa00698333801a60a7e006981de801a6001e006983a5801a60cc2))))
def a18 : List (Nat × Nat) := [(21,0x1c407c03cc1c00c0054027c13a09603f8104032011), (22,0x71023c02000f806402200b), (46,0xe203cc14809d0428078032011), (52,0xe203e01e60c005f029813a085020807c032011), (88,0xe204a02300fc07c03cc1c00a803e0104032011), (89,0x1c409d04a02300f8079838010a06002c80f80780300148088032011), (91,0x5801f00f3070033015008002e00a0032011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a30034c215c00d30ce90034c1be409c9004982eb801260bba0049840b801260fde004982f58012612ae004981bf8012200b700c7002dc01ac00b7000f002dc1d2c00b70661002dc197400b70659002dc2e7c00b70865002dc34fc00b70189025840126118600498679801260cd2004982d8801260bb2004982ea801260ff6004983a6801260092005b838a8016e0fde005b86678016e057206248024c19ac009305510024c199c0093053f0024c0f3c0093000f0024c175c009305d50024c0fcc009308070024c273c009308e50024c34bc0093040b0024c192c009307630024c282c009304ed0024c29fc09bd003f8011800fe03a2003f8035800fe0cd6003f82a8800fe0afe003f831e800fe07a2003f81e4800fe077a003f82be800fe001e003f82ef800fe0bb2003f82ee800fe0baa003f81f8800fe1556003f842b800fe078e003f851a800fe001a003f8679800fe0c82003f8419800fe007e0049834f801260092005b81b28016e066e005b83a28016e0ff6005b83f88016e07ee005b815c8016e07e6005b85f58016e0816005b844b8016e09da005b850581bca009305d70024c1774009305eb0024c1f440093034103f8400fe0492003f8063800fe017a003f8335800fe0e96003f8201800fe0bb6003f81af800fe06da003f8270800fe12de003f84a2800fe1a7a003f8271800fe0dbe003f850c800fe04aa003f85aa800fe0d82099c801dc003c007705df001dc176400770947001dc249c0077085b001dc008c007703f5001dc127c00770815001dc207c0077034503504005e0cd6001782a88005e0cda001782f38005e0bca001782e08005e0da6001782bf8005e0dd6001781898005e07a2001783338005e0afa001780078005e0bc6001782018005e0bb60017833c8005e16ae0017800b800ee017a003b8063800ee0456003b8548800ee12c6003b825a800ee0932003b832b800ee144e003b8653800ee0cb6003b829c800ee0a5a003b80f9800ee03de003b832f800ee0972003b836f800ee0e92003b846d800ee1972003b84d0800ee133a003b8205800ee0f520676800cc162c0033058f000cc0f2c0033066b000cc199c003303bd000cc15fc0033057d000cc003c0033074b000cc19840033065d000cc196400330655000cc194400330425000cc112c00330451000cc116c0033044f000cc30c400330129000cc02b400330681000cc34bc003309ab000cc2e7c003300c5000cc030c003308a9000cc2e2400330679000cc115400330019001dc219400770911001dc0fc4007703ed0410400e600ba003981e4800e60cda00398334800e6079e003982bf800e60afa003982f3800e60bca003982f1800e60bc2003982eb800e60bba003981ea800e60c7a003983bb800e60072003b8369800ee0b62003b8303800ee0b82003b8189800ee0616003b8655800ee0b16003b8171800ee1946003b8466800ee0f7606ea801cc327c00730667001cc01240073005d001cc14fc0073066b001cc19a4007303bd001cc003c0073074b001cc19840073065d001cc196400730655001cc194400730069001cc16cc00730077001cc153400730037001cc10940073044b001cc31b400730c31001cc37dc007306b7001cc1a04007303cb001cc34bc00730039001dc322400770143001dc051c10bd003982d9800e607c60039806c800e60fb20039816481142006f066b001bc1534006f005b001bc00e4006f0037001dc2c1c00770075001dc052c007707ab001dc00fc19690037801c800de0cd6003782a6800de193e00378333800de0a7e0037801d800de006e00ab80a1802ae029207aa801cc145c00730c9f001cc199c00730049001cc14fc0073066b001cc2cf400730b23001cc217c007300390055c01b40f5500a3864f8028e0f6200a384f482cf200ef0c9f003bc19ac00ef074b003bc198400ef065d003bc1a2400ef047d003bc10bc00ef0453003bc194c00ef0551003bc193c00ef0c33003bc192c00ef0d2f003bc1ec400ef09e9059e401a6193e00698335801a6077a006983a5801a60cc20069832e801a6013e00698034801de0d1200778217801de091200778229801de0ca600778005801de0c9e0077859e801de1866007783d8801de0c960d2e8034c0f5400d3057f0034c18f400d30069003bc1d2c00ef0661003bc197400ef0659003bc195400ef0651003bc19ac00ef0c9f003bc027c00ef0c31003bc199c00ef053f003bc0f3c00ef000f003bc153400ef0143003bc052400ef0147003bc052c00ef014d003bc00b400ef0073003bc109400ef0681003bc113400ef0d2f003bc31c400ef009b0395401ce193e00738333801ce009200738335801ce00b600738591801ce0f560073801b824fa00d3074b0034c198400d3065d0034c196400d306550034c179400d300690039c036400e700e70039c31bc00e70cd90242401a60bca00698244801a601120069806f801a619b2049c802ec19b400bb066b002ec19a400bb0667002ec1d2c00bb0661002ec197400bb05e7002ec178400bb05c3002ec168400bb0b93002ec16bc00bb0607002ec16dc00bb02fd002ec0bfc00bb005d0034c0f5400d30c9f0034c027c00d300690039c25a400e706890039c10bc00e704890039c134400e707370039c002400e7065b0039c194c00e7065f0039c193c00e70c330039c192c00e70d2f0039c01cc00ef0089003bc1cf400ef0399003b401ce077a007383d8801ce0ca600738327801ce00160073864f801ce0cce00738024801ce0b4200738336801ce0b8600738007801ce01460073802b801ce00e600ab8433802ae190600ab81e2824f2014703bd0051c1ec40147000b0051c327c014706670051c0124014703d50051c19a40147066d0051c170c01470b930051c14fc0147066b0051c0f3c0147057f0051c15f40147000f0051c1764014705d70051c1754014709530051c2ec40147085f0051c064c014705370051c1a0c0147096b0051c31ec014700ab0051c31c401470b190051c2804014706790051c025c00c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1782ec8005e002e003f8038800fe0046003f801f80126009200698410801a6103e00698350801a600d2007582fd801d607120075802d801d60fde007581e3801d6122606408034c0f3c00d3000f0034c178c00d305d90034c175c00d305d50034c1a8c00d30cb90034c201c00d307ef0034c190400d3075b0034c26c400d301a302744016e058a005b81bf81f7a0093003f0024c008c0093006d0024c01ac0093057f0024c18f4009303c90024c199c0093053f0024c19ac009303bd0024c15f40093000f0024c177c009305d90024c175c009305dd0024c1a7c0093005b0024c0f1c00930a350024c33cc009308330024c012400d306410034c187400d309b10034c003400d3035b0034c0fcc00d3) (ReplayFast.packedGroup 2 0x5e001e001783338005e0afe001783368005e0bce001782f28005e0b82001783698005e0dd6001781898005e07a2001783358005e0aa20017801d8005e00da001784548005e00d60017831e8005e0cd2001781828005e07b6001782d88005e126e0017829f8005e0bbe))))
def a19 : List (Nat × Nat) := [(11,0xe203cc1e00ec07403101820ae056029c13808c044021407c03000e8064028011), (12,0x7101e60f007602b815809c04a821406002600e0068032011), (27,0xe2030008202000f8074032011), (28,0x7101e60a4042807c032011), (29,0x11c07983b01880ac046022807801d00d0064028011), (45,0x38419e0c105f027c12c08e), (46,0x7101e60a404e8214032011), (57,0x38811e08e030008203000f8074032011), (59,0x1c4079830013804000f8064022004), (81,0x2aa071007801f00e8064022004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d006ac0d7401ab006b006ac00ec01ab0457006ac301401ab01bb02304015e0cd2005782d88015e0cda005782f08015e0c0e005782c28015e00ba0057800b8015e1046005781fd8015e0da6005782e08015e126e005781978015e1586005781ed8015e0b16005782c78015e0bb2005782ea8015e01aa005783518015e00ae00e381d28038e0742081e802bc176400af005d002bc19b400af05e1002bc19a400af0607002bc005c00af0ac3002bc175400af03db002bc16c400af0585002bc208c00af03fb002bc035400af06a3002bc1b4c00af05c1002bc24dc00af032f002bc102c00af03c9002bc0f3c00af0cab002bc199c00af0305002bc162c00af058f002bc0f2c00af066b002bc0ef400af057f002bc15f400af05df002bc176c00af00d7002bc1eec00af0951002bc0ff400af03df002bc0c3400af00570071c33cc01c703b30071c230c01c70a350071c211401c70bad0071c31dc01c703f10071c0fdc01c700d90071c12cc01c704e70071c04a401c701ff0071c0374156100d98335803660cd200d9833380366001e00d985088036601b200e3807180396034200e5803d80396112e00e5807d80396046a07fc8071c003c01c7045d0071c13cc01c705510071c06c4182500d98336803660cd600d9800780366022a00d9806c8038e039e00e3811a8038e019200e3822e8038e09e600e3868c813ba01b3000f006cc2fe401b30897006cc317401b3056b006cc068401b30993006cc19dc1341005781fd8015e0cd2005782d88015e0da6005783368015e0b820057849b8015e065e005782058015e0792005781e78015e1956005785618015e0cce0057829f8015e1062005782028015e071a005783208015e001a005780718015e01b20057802b80396018a00e580b380396039e00e5807080396033e00e58602803960ada00e580c5803960cd200e582d8803960da600e58336803960b8200e5849b80396065e00e5820580396001e00e5845080396113e00e585c0803960ace00e5868580396132600e58505803960cc609a08071c199c01c7053f0071c01b401c700c70071c1d6c01c1005783338015e0a7e005783358015e001e0057806c8015e00ae00e380628038e01c200e386028038e07ee00e380718039618ee00e582288039608b600e581e38039601ba0b7c8071c003c01c705d90071c175401c705d70071c25dc01c709c50071c154401c70d010071c2c2401c70cfd0071c198c01c70ad50071c06e401c709a104c9403860cd600e1833380386096600e182738038609da00e180948038603fa0cf0806cc003401b30667006cc14fc01b3066b006cc003c01b309c1006cc1d6c01b309e3006cc1d8401b30459006cc271c09d500d782ef8035e0bb200d782ed8035e19a200d783e48035e102a00d781a281a8201ab0669006ac16c401ab06d3006ac19b401ab05c1006ac24dc01ab032f006ac102c01ab0ac3006ac162c01ab03cb006ac199c01ab053f006ac19ac01ab03bd006ac15fc01ab000f006ac179c01ab05e5006ac100c01ab0add006ac23bc01ab0ad7006ac030401ab06eb006ac02e401ab0313006ac0f4401ab00bf006ac22a401ab00c3006ac22ac01ab00cb006ac034401ab01a1006ac032401ab09cf006ac218401ab0237006ac08c401ab00f3006ac034c01ab044b006ac114401ab045b006ac113c01ab0461006ac02b401ab0a91006ac2c5401ab06b9003a4034e001e00d382a88034e128e00d385ab8034e004600708068c003c01a304030068c10d401a3047f0068c117401a30d0902534032e017200cb80078032e0bb200cb82eb8032e0baa00cb805e8032e018e00cb81158032e019200cb821a8032e09ea00cb82778032e0da200cb82538032e08ba00cb80118032e0cd600cb82a88032e0cce00cb80078032e080600cb80948032e015a00cb85488032e155a00cb83f98032e111a00cb82b78032e0a4200cb858a82afa019306690064c199c019301a105af4030e0cce00c3829f8030e0cd600c380078030e08b200c382518030e09d200c382598030e09da00c380358030e004600c381108030e015a00c381158030e168e0884805fc19b4017f05e7005fc1794017f057f005fc1bac017f0313005fc0f44017f066b005fc01b4017f00bf003540306072607ba805fc01b4017f058b005fc163c017f03cb005fc19b4017f066b005fc15fc017f05e7005fc1794017f06eb005fc0c4c017f03d1005fc02e4017f00ab005fc0ff4017f0019005fc1544007500b9805c802fe01a200bf8072812d201730499005cc0374094900ab8105802ae017600ab8036802ae001e00ab803a802ae094a00ab825a802ae08b600ab8011802ae015a0b44803ac06340be5001783338005e0cd2001781828005e0b0a001782c78005e0796001783368005e0b82001783698005e07920017829f8005e0cd6001781e78005e0afe001782f38005e0bca001782f18005e0bbe001782eb8005e0baa001782ed8005e07c60017817c8005e05e6001781698005e0dd6001781898005e07a20017831e8005e002e007583e4801d60f8e0075837b801d619720075846c801d6069600758403801d6081600758195801d6007e00758024801d60c8200758034801d600da0075802b801d600d600758639801d6180a007581e3801d607ee07de8035c003c00d704590035c128c00d705510035c008c128d00698007801a60eb6006984d8801a6034604e88024c0d7c0fdd003f82c2800fe0b16003f82c7800fe0afe003f82be800fe0bb2003f82eb800fe0bba003f82f5800fe175a003f83f8820ea002f066d000bc179c002f05e5000bc1704002f06d3000bc15fc002f06eb000bc0c4c002f03d1000bc0f6c002f0585000bc162c002f058f000bc0f2c002f0667000bc14fc002f066b000bc19a4002f057d000bc003c002f05d7000bc1774002f0019000bc1544002f003b000bc01b4002f0017001fc04ac007f00f3001fc04a4007f0861001fc22cc007f04bb001fc0fcc007f0641001fc33cc007f07f1001fc230c0bd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf0072c0c4c01cb08a90072c0f4401cb00190072c034c01cb00bd0072c083401cb022b0072c038c01cb04a30072c12cc01cb04eb0072c135c01cb00ad064b4038e07f600e382058038e0cce00e3829f8038e001e00e382ec8038e0bae00e382ea8038e0eb600e380648038e0c8200e381c68038e106200e3826d8038e094e00e383688038e09de00e38494833ca01ab040b006ac19b401ab05c1006ac1b4c01ab0667006ac14fc01ab066b006ac0f3c01ab057f006ac15f401ab05e7006ac179401ab05d7006ac177401ab0ae9006ac0eec01ab03b5006ac32bc01ab038b006ac0e8401ab039d006ac1bac01ab0711006ac190401ab061d006ac0c4c01ab0069006ac0f4401ab02b7006ac0ae401ab) (ReplayFast.packedGroup 2 0x1cb00570072c19a401cb05b10072c19b401cb05e10072c181c01cb05850072c017401cb00170072c208c01cb03fb0072c1b4c01cb05c10072c24dc01cb032f0072c102c01cb0ac30072c0f6c01cb058b0072c0f2c01cb066b0072c199c01cb057f0072c003c01cb05e70072c179401cb07210072c1f3401cb06eb0072c02e401cb))))
def a20 : List (Nat × Nat) := [(11,0xe203cc1820b105702a414e09c04a8214032011), (31,0x3cc1e00e807003701b00ce0668254120085), (36,0x3a01b00cf0668324188088), (43,0x7101e60cd06082b81520a70520214032011), (52,0x11807c03cc1c004901c0064028011), (53,0x2380f307002b013806001d8068032011), (58,0xb802000e206c0340184060011), (85,0x2320f307802b815809c04001b00d006101d80c0034011), (92,0x1e60f005702b0062011), (95,0x1c408c83cc1e00e005f02f015c0ac04e025410a0800340098032011), (96,0x1fa0cd06082b415208c), (97,0x7101fc0f8079838015c0ac04e02000d00600180068032011), (100,0x1c40bc04601000790340184040019), (101,0x71023a11807f03e01e60f005702b0138080034018404c01a00c804400c004), (104,0x2380f807982b0138078030815807601900a004400c004), (105,0x11c07982b007601d00d0064022006), (106,0xe204041e60f107483801a00ca062030415c0a9050827c13808c0428064028011), (107,0xfc07983c01b80cd06202b011808a), (108,0x3880fc07c03cc1e009c04001b00d006102f0140032014), (112,0x71025c0fe07983c01c00ae03000a804c011), (113,0x7102f017008c04041f80f307803a41c00cc06082b81580a90308064028011), (114,0xe203f01e60f006082b81520a70520214032011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66b0063c199c018f05250063c29ac0f3d00c380078030e094a00c382738030e193604d8805fc175c017f05d5005fc201c017f0831005fc0e74017f039f03f7402f60cd200bd82d8802f60da600bd8336802f60b8200bd849b802f6065e00bd8205802f6158600bd8333802f6079e00bd82ef802f60bae00bd82ee802f60baa00bd82ed802f60f4200bd856e802f6077200bd8307802f6100e00bd83ea802f6015a00bd8320802f60fde00bd81a681fc2015b00ab0056c14fc015b00690056c029c015b0229002b402ae0e9600ab8330802ae0cba00ab832c802ae0caa00ab85fd802ae092200ab806f8129200af053f002bc003c00af00a1002bc324400af00570055c079c092100a1824980286094e00a18531813ba00af053f002bc003c00af01a3002bc324400af07fd002bc0884092d0019800780066089a0019864881172002f066d000bc1784002f0669000bc181c002f0585000bc16c4002f0017000cc0b24003302ed03ec4005e0cda001782f08005e0cd2001783038005e0b0a001782c58005e0b1e001781e58005e0b82001782d88005e0da60017802e8005e0cce001781e78005e0afe001782be8005e0bce001782f28005e0bc6001782eb8005e002e00198185800660fb200198413800661952001981e6800660eee001981f18006605f2001981fd800660dd6001981898006607a20019815f80066056a001985f58006608160019800c8015e00ae00a1803580286080e00a1856b802860e1600a1806180286014200ab8228802ae08b600ab8230802ae08ba00ab80c6802ae044200ab80fe802ae034200ab8300802ae046e07fc8050c102c0143066d0050c179c014305e50050c1704014306d30050c15fc014306eb0050c0c4c014303d10050c199c0143053f0050c19ac014306690050c0ef40143000f0050c1764014305d70050c100c014305d50050c1544014300ab0050c0ff40143003b0050c01b4014300bd0050c04740143022b0050c0924014308a90050c22ac014308610050c0324014300cb0050c0664014306e10050c13d4014304a70050c1b44014304ef0050c03c4014300f90050c0284015b0b1d0056c1eb4015b00ad005fc1b2c133500ab8333802ae0a7e00ab8335802ae001e00ab8055802fe115200bf8430802fe01a600bf80d0802fe041a00bf803a813ba00d705d90035c175400d706a3006b4015e17d6005782058015e0cda005782f38015e0bca005782e08015e0da6005783758015e0626005781e88015e126e005783358015e0cce005780078015e0bb2005782ea8015e0bae005784bb8015e138a005782ef8015e0bb6005785da8015e14e60057837b8015e01ae005783888015e0f92005781fa8015e005e0057801d8015e04560057802b801ae0972006b8254801ae15aa006b8279801ae015a006b8011801ae168e0a64802bc003c00af0a0b002bc13d400af04ab002bc13c400af057705b8400be001e002f822f800be14160460800cc2fac0033066d000cc179c003305e5000cc1704003306d3000cc15fc003306eb000cc0c4c003303d1000cc24dc0033000f000cc1774003305db000cc1bb4003300190017c2ed4005f07490017c29cc005f06ff0017c1c44005f07d70017c00bc00af045f002bc282c08c1002f82c5800be0b1e002f81e5800be0cce002f829f800be0cd6002f81de800be0afe002f8007800be0e96002f801d800be00da002f805e800be018e002f8081800be1152002f842f800be10c2002f81f9800be0fce002f81f8800be06ca002f802b800be1846002f8017801ae146a0944802bc01c400af0b5b0250400be0cd6002f8333800be0252002f829f800be001e002f8201800be0046002f8611800be015a002f83f9800be155a002f8446800be146a002f80178015e142a005782b78015e0a42005782718015e08620abe800cc19b4003305e7000cc1794003305c1000cc1b4c0033057f000cc1bac00330313000cc0f440033066b000cc1764003305d5000cc1fec00330ad9000cc006400af0459002bc128c00af04b3002bc13ac00af04d7002bc01ac00af00ad002bc02f4192d00198336800660baa001982ec800660ff60019856c800660e2200198376800660816001982f3800660bca001982e0800660da6001982bf800660dd6001981898006607a2001982c5800660b1e001981e5800660cd600198334800660cce00198007800660032005780788015e00ae00bf801d802fe08a200bf822d802fe089e00bf822f802fe141600bf8614802fe19e60460802bc01b400af020d002bc08ac01c500198336800660baa001982ec800660ff60019856c800660e2200198376800660816001982f3800660bca001982e0800660da6001982bf800660dd6001981898006607a2001981fd800660b16001982c78006607960019800c8015e017e0057801d8015e041a005781158038a002f066d000bc1784002f0669000bc181c002f0585000bc162c002f058f000bc0f2c002f05c1000bc16c4002f0937000bc1b4c002f005d000bc0f24002f03cf000bc15fc002f05df000bc1764002f0017002bc331400af0ac3002bc0cbc00af0cab002bc208c00af0057006ac1a7c01ab00e5006ac0e9401a900e582ea8039600ba00e58336803960bc200e58334803960c0e00e5800b80396158600e582ec8039600ae00e583fd803960b6200e582c280396104600e581fd803960da600e582e080396126e00e5819780396081600e581ed803960b1600e581e5803960cd600e582f28039601ca00e7856e8039e15b200e783de8039e0e9a00e785c68039e07fa00e781ef8039e01ce00eb8074803ae01d600ed8228803b6096e00ed8258803b60aa200ed80d0829fa01d7066b0075c199c01d7000f0075c04a401d700dd0075c082c01d702130075c08dc01d70cf10075c032401d701fd027a403a601d204d8806ec037400e900e9822d803a609de00e982a8803a603420a7e8073c12cc01cf04e70073c135c01cf00e10073c13b401cf00dd0073c07f401cf01890073c084c10e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d3005dc19b4017705c1005dc24dc0177032f005dc2b0c0177057f005dc15f4017705d7005dc1774017705d5005dc176c017700bb005fc18cc017f06af005fc0ecc017f05eb005fc201c017f07d503f8402ee0e2200bb8334802ee0b6200bb8369802ee0cda00bb82e0802ee126e00bb8197802ee081600bb8561802ee0cce00bb829f802ee079e00bb8007802ee005e00bb805f802ee15d200bb8035802ee00da00bb842f802ee001600bb824b802ee141604948036c176c00db05df0036c1f2400db00ab0036c19b400db066b0036c003c00db006d005dc02ec01ab023b006ac00ec01ab00c3006ac032c01ab0023006ac2adc01ab09f1006ac1494092900cb80388032e093e00cb859f812a2018f) (ReplayFast.packedGroup 2 0x17f0493005fc123c017f0483005fc1254017f0c4b0245401b60e22006d8333801b60a7e006d8055801b600d6006d803680062017705e5005dc3314017703c9005dc19a4017705b1005dc0f3c01770cab005dc0ad401770cd9005dc02f4017702bd005dc0f340177))))
def a21 : List (Nat × Nat) := [(11,0xe203cc1820a90520214032011), (12,0x1f00f3054027010004901c00c0038019), (23,0x3880fe07e03cc13801c), (43,0x17809403f81f00f307802b015008002480dc060019), (53,0x1f80f3078038019a0c4056027011808a), (54,0x38811907e03e01e60f007003101580a804e02301140800248064028011), (80,0x4a01f00f307802b015007802480e0060019), (85,0x1e60f005602a0062011), (86,0xfe07c03cc1e00e005602a010004901b8064028011), (93,0x1c407983bc1920c406082c015e0a804e025c1180880428064028011), (94,0x3880fd07983bc1880c105802bc1580a80440064028011), (95,0x2f80fc07c03cc1c00cc05602a0100028), (97,0x2380f307803801980ac03800f003a019), (99,0x1c409604a00e407103200c005a0290090028010004), (101,0x1f80f306602b00e20300160074032011), (110,0xb802000e206c034018405e011), (116,0x7c03cc1e00cc04e02000e006101d8064028011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8ef004ec0ee4013b0393004ec20cc013b0739004ec1a7c013b00bd004ec0274014f04930053c1134014f048f0053c122c014f05510053c068414fd009d8334802760b62009d8369802760cda009d82e080276126e009d8197802760816009d8333802760a7e009d833580276001e009d8005802760136009d842f802760256009d805380276018a009d810580272017b00e90273402760e96009d84be8027613da009d83a2802761856009d83be82512001b057f0006c19b4001b05e70006c1794001b05c10006c1b4c001b0cc50006c0f24001b06690006c16c4001b03cf0006c32ac001b05e30006c0c2c001b02b50006c0c4c001b03cb0006c163c001b058b0006c1614001b00bb0006c1bac001b03df0006c0f34001b09370006c0cbc001b06670006c14fc001b066b0006c003c001b05d90006c1754001b05d70006c25dc001b09c50006c0034013b03b3004ec2814013b0739004ec00fc013b000b004ec217c013b00c5004ec026c013b0a0b004ec04ac013b04b9004ec2b14013b01fd03be4026e1586009b8683813b2012b0739004ac199c012b053f004ac002c012b09d3004ac19ac012b000f004ac100c012b0987004ac2c9c012b0b0d004ac1ffc012b088b004ac02540137009b004ec0274017b0539005ec14a4017b042d005ec12e4017b04b5005ec248c0d35003f8007800fe092e003f850581252001b05d90006c2b0c001b05d50006c1a8c001b066d0006c15f4001b058b0006c34e4001b06690006c16c4001b06d30006c1704001b09370006c0cbc001b05850006c163c001b03c90006c0f3c001b05d70006c201c001b000d001fc00fc017b0721005ec0e8c017b03a103f7400fe0b0a003f82c7800fe0afa003f82ee800fe0bb6003f86b2800fe0faa003f8024800fa001b0ac30006c1754001b05d70006c0f3c001b08070006c1764001b06a30006c19b4001b057d0006c162c001b0d390006c19a4001b05b10006c1b4c001b05c10006c24dc001b032f0006c0f2c001b03c90006c1904001b06fd0006c0034017b0d65005ec20c4017b003f005ec230c19e5000d8006802f60cd200bd82d8802f60da600bd8336802f60b8200bd849b802f6065e00bd8205802f6158600bd8335802f6001e00bd8390802f6076a00bd8017802f60aa200bd806a802f6034600bd805e802fe091e00bf853f8122a017b01a3005ec07b41a0900bb81e4802ee0cd200bb82d8802ee079e00bb8655802ee198a00bb82f3802ee0da600bb82f1802ee061600bb815d802ee056a00bb81e6802ee0cda00bb82e0802ee126e00bb8197802ee081600bb8561802ee0cce00bb829f802ee0afe00bb8007802ee0bca00bb82ec802ee0baa00bb866c802ee0c2200bb805e802ee0d4600bb8388802ee017600bf8320802fe0c5200bf8006802fe116600bf8391802fe047600bf8036802fe076a00bf81cc802fe073e00bf8017802fe175a00bf805f8038e01aa00e380f68038e03460d04806ac13a401ab04db006ac067c14fd) (ReplayFast.packedGroup 4 0x8d10011c0ecc004705eb0011c1f54004708070011c1fc4004706410011c01b400d1000b85618002e0cd6000b83338002e001e000b82018002e005e000b801f8002e00160023804d8008e13e6002385058008e09020023821b8008e09d6002382548008e01be00238011802a60a4a00a98492802a613e200a98054802fe11520d08805ec19a4017b05b1005ec1b4c017b066d005ec1704017b0937005ec0cbc017b040b005ec2b0c017b0667005ec0f3c017b05d7005ec1774017b05d5005ec176c017b07a1005ec2b74017b03b9005ec1f54017b0807005ec02b4017b0641005ec1fbc017b07f1005ec0cdc0bd500bb816b82e32014f06670053c0884014f01e90053c0684014f0c7f03fe402760baa009d82eb80276079e009d8403802760bb6009d82ee802760faa009d8335802760cce009d8007802760926009d822680276091e009d824880276092e009d85e9802760442009d82a8802760342009d853f802760256009d83208027614fa009d8245802760092048c8006c19a4001b05b10006c1b4c001b066d0006c1704001b09370006c0cbc001b040b0006c0f24001b03cf0006c32ac001b0ac30006c3314001b05850006c162c001b058f0006c0f2c001b066b0006c15fc001b057d0006c179c001b05e50006c178c001b05df0006c1764001b05dd0006c0c2c001b03cd0006c0ad4001b02bd0006c0aec001b03130006c0f7c001b00bb0006c1bac001b0d390006c0ff4001b000d004ec2b74013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x57d0005c175c001705dd0005c1754001705db0005c2b0c0017032f0005c32ac0017040b0005c0034001703db0005c2334001700bb0005c02f40017000b0011c18cc0047) (ReplayFast.packedGroup 0 0x17053f0005c0f3c001703bd0005c15fc0017))))
def a22 : List (Nat × Nat) := [(5,0x7101e60c406082f81780bb05c02c01500a404e025412008c044021408003700f0064028011), (31,0x3880fe07e03cc150028), (74,0x38812807e03cc1e00ae05402000d002900e8064022004), (77,0xe203f81e60c105801f805201e), (78,0x7101fc0f807983c01c00c405402701100800140064028011), (83,0x71010007f03c81c40c20300148080032008), (93,0x1760b005782b414808c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1814 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1814 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1814 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1814 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1814 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1814 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1814 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1814 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1814 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1814 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1814 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1814 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1814 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1814 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1814 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1814 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1814 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1814 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1814 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1814 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1814 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1814 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1814 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1814 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1814 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1814 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1814 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1814 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1814 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1814 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1814 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1814 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1814 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1814 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1814 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1814 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1814 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1814 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1814 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1814 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1814 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1814 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1814 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1814 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1814 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1814 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1814 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1814 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1814 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1814 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1814 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1814 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1814 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1814 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1814 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1814 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1814 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1814 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1814 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1814 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1814 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1814 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1814 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1814 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1814 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1814 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1814 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1814 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1814 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1814 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1814 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1814 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1814 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1814 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1814 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1814 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1814 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1814 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1814 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1814 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1814 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1814 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1814 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1814 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1814 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1814 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1814 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1814 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1814 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1814 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1814 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1814 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1814 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1814 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1814 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1814 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1814 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1814 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1814 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1814 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1814 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1814 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1814 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1814 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1814 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1814 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1814 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1814 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1814 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1814 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1814 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1814 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1814 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1814 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1814 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1814 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1814 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1814 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1814 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1814 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1814 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1814 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1814 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1814 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1814 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1814 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1814 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1814 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1814 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1814 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1814 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1814 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1814 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1814 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1814 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1814 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1814 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1814 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1814 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1814 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1814 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1814 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 62, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1814 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9150) : outRef i%2≠0 → outRef i/2<1814 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9150 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9150 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9150 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9150 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9150 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9150 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9150 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9150 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9150 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9150 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9150 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9150 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9150 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9150 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9150 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9150 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9150 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9150 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9150 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9150 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9150 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9150 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9150 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9150 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9150 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9150 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9150 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9150 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 22, newAt (1792+i.val)<9150 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1814) : newAt i<9150 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he21_25 : i<1600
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
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
