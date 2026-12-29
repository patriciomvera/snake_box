import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x257cf2525a4f4a1d14e0946a05d83bbcffd17210b58c9c4060ff8e008c5e2bf3cf82a63d10f3f3cf02a23cec17e381017c37f417b37ec17a37e859c246055c2ab057a2350bc7160c8ea2a2a2ed8b60bc68b5c98025fc22c05c0773083831e0fe03e20cd43270c842200864218054814f else 0x179559417a16020f5c3d910544145a2967359b43425480341547034056d423c545423b544553e0445524043951f042d516545233f8cd632a8c6e3008bce2de8b0cc2930a910c313cc2c32d91653288ca54534ca84540caa454d2b24974be64344bd649c0bdb43093522f790c84972334) else (if page < 3 then 0x5fba3968dfe3558d2e3438ce632f8c7e3058b216cd5b3d0e34381698438569a43f50f85a5d0fa5a6500f403901b58597d340698033c24f083c495a65f40f0f3c395a45fa23542fd4bf25a10c0a2fd16872b1cad05830acf58297382500935567893d24d159d17b85e756605ea581566e else (if page < 4 then 0x78fde3878dda2b76a5daa7689d9f7679a146869a186dcdb646d81b5f6bd5b036bddaf26bc1a316899a2168814a852a94b38e963a38d6234e8cf23328c8a308504a3a48e8a3818df23578d163318c862f94db573d4df574060223a18e5e3568cc23208b8e2c98e8127c4a0d7165c55285 else 0x690216568fe1638589a3e85e153354c5ed553dd4eb53e54f453ed4f553f14ee53d94f853e9eb7811deaf8129eb08275eb57afe04c7ac5eb68115eb981253294cdd32a48c124748c5c497111c5c7119fc1715a04d8101b7f8105c266fd9e6b7025c166fc9c026bf5b0075d9afb78e5e3e))) else (if page < 8 then (if page < 6 then 0x4418f1335f8cd8303499925107961ca85f3105c347091214c853a249854e24b89ea27683e622182920ac886205887b5fdd7b29ecc7b39ecf7b261e4884e1df88ade8079fde85872a21e7889e2978861a08679c7171d1c7671cdb59598164f5ae96b75ae5b116c4216a85a616786ada41 else (if page < 7 then 0x228c89e226088e21d886d2118837208c81320047d81ee86bb1ae46b61ac46ab1a5867319a065b18f8527149051c145050813f44f413a84c912e44aa1264474116844110a949b856550762f18ad623d88c61bd86a613d82360557fc5ea97645d3d7415cc16d3585d5a850653c74b1d198 else 0x4c3930a4c0d2fa4b9d2e0484d20f482d20748091f6428d09f4269096423d084417104040bcfd83f50fcf3f14fbb3ec0fa73e70f813dd8f653ac0eac3aa4ea23a6ce8f3a1ce7e3988e543914ba32e04b682cfcb312c78b0d2be4a7329b4a642974a5028f4a2e28489f727989d122b48a8)) else (if page < 9 then 0x5c4154a548d5221acd7114ee4ac040113434ad492d3bed25737052c437011ad46a51a736dc71619d863118802a90a5826f060017605d015105280f4038c0d88f8989261ed874616d83860d583160b17905e2177d5ddd63c58bd62157ed5f757cd5e95775588561558255e95725579310 else (if page < 10 then 0x8851db88846184760a17285c617072de212880191079cde798081e7680760e37865fd478320d07861fd38265e127f3e098759dd868461d7f8359d7e8335f337ca5f1e7c75d720005a8f66f1950619cf4e3d455c33d415c23d3d8046008e0f3848e105fa552754995c05cf173a5530793 else 0x84d165f62ae3e38f723db8f6a3d88f5e3d68f563d48f4e3d28f463d08f3d2634d302b86615eda116dcba725dcb6876996b30d8c241cd50b286590b042c47373221c9544d512952d9f494915d997635b5e7075f41780dbe27cee1425649f457d11f437d0a22c86d1e4d88aa22876e9db6)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x58463e07605a257701b4c6339bfc6325ac57dd8c4e4981bec634d8d23fdd10944b13a04e9d3e444063de5984bf824e45ff44592973129c32697da5533e80141bf86fc49350a83f78eb84cecbb42ecd79e5b7970d599ca7e22d17df5f997cb5cd57345bcd5fe00b1844600558b6145852 else (if page < 13 then 0x831574278ce12088e9dc707a9e556d29b4b7dde1ef0c45eef7ba1a0d67b19d46735aa667319d07b99eea83119e684861228491b3b6cd5b4262fd9f67d2e18f7eb58bd6eb61bc8025ad7634200f67c18aa82b9ec44a04da055cd294630c4bd7799cb872d53d64e312a9725a16d630216f else 0x1b6db3944b9dfa7b4c6c34a7d13078acabf2fb82a16c8c2e0045d06b5d553e34ea83b53610d9a0c0c1e5078831a4f753de0dd83740dec38c5af513b44dd1380f041a80aec1bc06e5b200b586e00b7819865b1e8d80d1e9080d9d987bb1abe84de13980f196d67e19f76b59ae783320c3)) else (if page < 15 then 0x7d557f82e193a47d1d77e1b05bf0778007240d50757240938364873e7649e1b375c8e04dd86df3b20d834a74c802f88fef77d924467b5eeb281dc0a4dc99db778daab70001c67b89bea47b030e6b49a5265e209382560928381a54694222669460dc65e990887fdc353158efe7225df9 else (if page < 16 then 0x76f5f46534917f5c84cc6331cf1032ed88270bdee724f873932c8cbf687ccc932cd76a32f54d300d01f643f9beb38e4e7d081448d6e791977c9513c5f796dc40cd7cd29fc8b55800fe03ae96f54cf524f42a958d0020e305db02317cc452f6311c307d2189d79b96da7cfd6e12abdf2b else 0x82f5b4049046507769c8a0a106bf61801684f5058c6e95f384fd9ea97cb169f5e6d6a47b49f3d53697c70cfd81c6e8d3cc5a04eb70159e6062716796af5dd179bc12820d47a5143169e2d556a02cad3ec62a56a15335dfc797de68799ce7106bc06732e81bd7ce555a6b41ea67cd9f3c))) else (if page < 20 then (if page < 18 then 0xf349283c08c5e0799edf3be8da1367d2843b19336164511c3b416825e4d79707c1794674cf833fe5f3a4350ff1307d6a230e58ed2429be7308cf036759128365c3bd2ad4aaa4e95c9272196e871e81ed3834e0c72d0f4d3da53ce1740577557d5604ea45d51691e6223453cf2348192 else (if page < 19 then 0x70e1c336e754a61cb8ec776241ee22e4a7011d87da26c47bf77a10a142950673ad19f159d01296fdd880764410841e10a75f618817d01c365c080593b3911730cc5f7442c3bf1d6110a06fcc170e943b3443c3ce31802a0726cffc3d20dca1b70dc914ddbb14f48d934d40aa70e10ec5 else 0x72681a0249c36852941f136143510a0c3060edc3be722d2620c30eff23f470315a05ca1b31bb83fc9dcf241979a248db412a8111506f85a21d24ee24f40b8c296d775158d3a84d7053944d937a4a706e424707050e143053c11008254129b5e1960e2e70fd62d75eb8490919648f123d)) else (if page < 21 then 0x199f2a307836243fd11d3874e177c854f359897c672b430f6c94d9630c03100c0911e447cc72444c1e031f111152b8fe53bb140d59ecc6b319d7c23730f263854c163b001054fccc052f69c0c7cc93fd4fdd3f26fc54f2309c3574468c3f30d54a27245c9871a54e872210c753785ad else (if page < 22 then 0x48514be5ecc50b723d671862cc152f25b2440d1ede5c2126d5f7167606881134900c3b501d32c706d4083224baa50314032faa1924e514054a891847d294a73b456705c1dc202a342ca10583bc3d5149f6edc7a783643b943d5df54fe94a443497da70dd553045220b7cc1c393104c3e else 0x23ed01cc094439515b52c4ecf36554b070c54e188354e252bc56116b1107)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x43f46147c1e1824b94ef291454222d6516c69294475fb110e06fd53d606daa34b7645145c45d23c306150efe4514c0e45191440003bc404b1eb81a03bf4cdf1d3d1ad185cede3060dc52ce1c8c549c05b515483f200c31e4b70db853ecad94391b7744811964d811533a41f86060153e else 0x338e4519145ebd38ea4514ce645191451ef91464519145425914645191464515b1245191452e4914645133b85fc45ba4519145f3091464519146451914645145264513c02451914645191464519144ce79144cb5914645191454453c7cb394b6a4514d84f03914537f4e024513c04117) else (if page < 3 then 0x91443d39146451914645150e6451914645191464519146451914645191464511806451914645191464514dce4519146451914645191464519146451914645191443d89146451914516d317645191456df9144cdb177245191464519146451599cf830180ce69146451786e45154ba451 else (if page < 4 then 0x914645150994380f6a45191464513356451914645191464519146451619e451914645132fe451914645156b4059015e45191464519146451914645191464519146451914645191464517afe4519144cf191464519146451914645191464519146451330e45191464513376451162a451 else 0x914645191464519144cce795e451914645191464519146451914645191464519146451914645191464519146451914645150de45191464519145c5d9146451914645191464519146451914645191464519146451914645191464519144cb69146451914645160cc3193310cb29145c77))) else (if page < 8 then (if page < 6 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else (if page < 7 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else 0x9146451914645191464519146451914645191464519146451914645143ae4519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451326e451914645191464519146451914645191464519146451914645191464519146451)) else (if page < 9 then 0x9146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451438a451914645191464519144c029145c8d43a24519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else (if page < 10 then 0x914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914527e9146451914645191464519146451 else 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519145866)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else (if page < 13 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else 0x5086451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519145f339146451914645191464519146451914645191464519146451914645191464519146451)) else (if page < 15 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else (if page < 16 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451))) else (if page < 20 then (if page < 18 then 0x9146451914645191464519146451914645191464519146451914645191457ee91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else (if page < 19 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451)) else (if page < 21 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else (if page < 22 then 0x91464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451 else 0x914510a9146451185a451914645191464519146451914645191464519146451)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4e817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d7b01f80ec0573605b00f8070037019009802ddc07e037013f701f80dc067c4082031008f102080c4053c4082031016c101880b4023c4082031017cbc25bbc07e02f007fe02f013803f780bc0560279684a65a111da03101680af580bc05600bd603b01780af580ec05a02bd602f01680aef01680ac017d80bc05a02bce02f013801f380dc05e027ce029013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013e102080840238408202100cc101080640238408202100ec101080740230404201d00ce1020808403f0404201f008c1010807c0330404201f00ec7c23b1f08cc101f808403f1d08cdb00f8074037d807c03a01bb202100c8027700c805c00fb807c0320178402200d004d1008803c01b3c05e01f007de01f008803e680b403a00d9a02d00880366807402200d92029008802648064022009a4032011004c9014802400f48064012007,0xbbb0b570af30a8f0a6109fd09cf09a109730945091708e908bb08a50877084a081c080607f007c2079407660738070a06dd06b006820654062605f805cb059d05700543051504e704b9048b045d042f040103d303a503770361034b031d030702d902ac027e0251022401f701c9019b016e0140011200e400b60088005b002d0000) else (0xa204f02480478814409e049a204f02680478814409e04da701b80bc050027812808c00ea703380dc050027812808c00ecf037813c01f9e05f027803f3c0de05f027e781bc0a204fcf02f814409f7409a045006ed02e813408b4409a045006dd028813408b34096045006eb02d813409764092045004e902c812408b44092045004d9028812408b9c09e049023e2819408a005c5032815408b8a04d0228017140aa04d022e2812408a005c5032812408b8a055024811682137a084be8212da084a68211fa0847682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c01c0082800c00400104078038018008304102041010e08204082031c102080c40438204101c808704082039018e0810407a021c102080f40638204101f80870408203f018e0810407e039fe03f01d80dff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80de7612f,0xc380c0a0bdc0bae0b800b1c0ab80a890a5a0a2b09fc09cd099f09710943091508e708b9088b085d082f080107d307a407750746071706e806b9068a0674065e06480632061c060605f005da0576051204ae044a03e603b703880359032a02fb02cc029d026e023f021001e201b401860158012a00fc00ce00a00072004400160000)) else (if page < 3 then (0xfe07903b819ee2161b8853ee2141b884eee2137b884bee212db884a6e211fb88447881bc0d2051e206f0368147f81bc09e02fde06702780bff81bc0ce04fde06b02780bff81bc0d604ffe07103780bf881bc0ce02fe206f033813f881bc0d602fe206f035813fe81b409a02de206d02680b7e81c40da02dfa0710368137e81c40da065fa06d03580b7e81c40da06bf206902480a7881a4092029f207103480a7c81c40d2049f20710348197c81a40ce029e206903380a7881a40ce049f2071034819ec2141fe05f027807ef815c09e01ffe05f02b813ff81840be01fc205f027807ff81840be04ffa05d0268077e81840ba01dfa06102e8137e81740b601dfa05d02d8137e81840ba05bf206102c806708164092019f206102c8127c81640ae019b20570248067c81640ae049e2061028804788144092011e206102881278814409a011e20610288137881840a204f,0xa780a4a0a340a1e0a0809f209dc09c609b0099a0984096e0940091208e408b60888085a082c07fe07d007a207740746071806ea06bc068e06600632060405d605a8057a054c051e04f004c2049404660450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 4 then (0xdb05d827c137b609f04e826eec13e09d04dec826412a089bf05b827c12fae0b704f825f5c16e09904beb827c132097b704f826412f4209104682274412208f044d0824411e089cf057827c11f9e0af048823f3c13e091047d7827c12208fb1056824411b9a0ad04e82373415a091046e6827412208dad04e824411b920a904c822724152091044e48264122089a904c8244113020710308106040fa061020c081f40e2041bf85e6fe171bf8506fe13bbf84befe12dbf84a6fe11ffe07703780fefa179be85c6fa14fbe8536fa141be84defa12dbe84a6fa11dfa07b02d80efe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f2141bc84b6f2129bc8466f2111bb85bff81dc0ae037fe07703380dff81dc0ce057f2077033815ff81e40ee037,0x944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad047e044f0420040a03f403de03c803b2039c038603700342032c0316030002ea02d402be02a80292027c024e022001f201c401960180016a0154013e0128011200fc00e600b8008a005c002e0000) else (0x3641920c5044f483641920c5d10648314113d20d10648317641a20c9062e4831c18a089d7067832418faa0cd0628117541920c5022c001820be05e02e01600a0808304162041c105882840830106082e4083820b90588106020c105e81070417a0b1020c041820bf020e082fc142041c105f82c4083820bf05c81070417e0bd020ff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb057df82ec15e09fff05f82ec16f7e0bb05b827ffc1820bf04fff830417e0afc105f82bc13f820bf05b827f0417e0b7057e082fc17609fc105f82ec15f7c0bc05d82c815409a01d7d02f81780bb05902a8075f40bc05d82c815409a01d5f02e016e0b2053025806dec0be05c02dc1640a601b7b02e016e0b2053025806d820b10548246c415a0a9048e082c415e091b105782a4123820b105782a6c415e0ad048ff83bc17e0afc105f82c415fde0b1057823fbc17e0b1057f08304142091e10508264123c20c105082778414209d048f0828413e091a104f82641234209f04e82477413a095046ee827413608ddd04e826c12b3a09b04a82377414209d04ddf82ec13e09b,0xcd60ca70c780c490c1a0beb0bbc0b8d0b5e0b2f0ad80aa80a790a490a1a09ea09bb098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d05e70591053b04e5048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x2bc05f52029a3011d080867c03f3601b9900ccb805e5402b220118f007c68036240130107c83841830107f83841830107f83c41c30107f83e41830107f83e41c30107f83e41e3fe0fb07b83bffc1f60db05dfc83dc1d20d9ff07b835c16ffe0f907b82dffc1f20f706bff83bc19e0afff07883bc19ff20e906482a7fc1be0cf04fff837c1ae09fff06f836c13ffe0e106f827f841be0cf04fff83841be0cfff070837c1afc20df06b833ffc1c20df06df0837419a09ddd06d833413bc20dd06d8277841ba0db066c041f20e106cfc8364192099f90708364133c20d90648267e41c20d9064f083641ae0c9e10688324123c20d10668247841a20cf048e8833c19a091ee06f034019e0ca063023bb81bc0d0067832818c04ede068033c1940c6047013bbc1be0cf027f7833c19604fef068833c09fba0cd06282374419a0c5046f6834419a0c5dd068833418bba0cd06583176c19e0cd065f4832418a089,0xaea0ad50ac00aab0a960a810a6c0a570a420a2d0a180a0309ee09d909a909790949091908e908b9088a085b082c07fd07ce079f07700741071206e306b406850656062705f805c9059a056b053c050d04de04af047f0450042103f203c3039403650336030702d80282022c01d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x7c028c13007800c5182600e6018f005182600e0018e005182600c0018cc0518260098018c80518260090018ba0518260074018b6051826006c018ae051826005c018ac0518260058018a80518260050018a304f026003c018a304e0260038018fe05181f8027f80a303e004fe0146078009f8028c0e0013e00518180027900a3024004eb814602e009d6028c058013a805180a00274609c00e004ff814609003f0043f014609003e00428c12007300878028c12007000870028c12006000867028c12004e00866028c12004c00864028c1200480085d028c12003a00857028c12002e00856028c12002c00854028c12002800851827812001e00851827012001c008518260120018008518240026010cf062830409e045020f14189c5022404103fe07ffb03dfc81e7dc0efea075f1038f781bfb40dbd2069e1030ef817f740bbb605bd902ce881473409b92049bf01fde80f6e407362031,0xabf0a830a540a1809dc09a00964092808ec08b00874083807fc07c0079107620733070406d506a606770648061905ea05ae05720543050704cb048f0453041703db039f0363032702eb02af0273024401fb01e501cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xfc05d028c0f803af805d028c0f003af005d028c0e003ae005d028c0c003acc05d028c09803ac805d028c09003afe05b028c0fc036fc05b028c0f8036f805b028c0f0036b605181cc06de00b605181c006dc00b6051818006dfc0ae05181f805df80ae05181f005df00ae05181e005d5c0a303980bbc015c0a303800bb8015c0a303000bb2015c0a302400bae815c0a301d00bad815c0a301b00bbf81580a303f00b3f01580a303e00b3e01580a303c00b3c01580a303800b3801580a303000b3381580a302700b3301580a302600b3201580a302400b2e81580a301d00b2d81580a301b00b2b81580a301700b3f01500a303e00a3e01500a303c00a2a01460730147802a01460700147002a01460600146702a014604e0146602a014604c0146402a01460480145d02a014603a0145b02a01460360145702a014602e0147f028c13c07e00f70028c13c06000f66028c13c04c00f5d028c13c03a00f5b028c13c03600f57028c13c02e00f56028c13c02c00f54028c13c02800f7f028c13807e00e7e028c13807c00e5182700e601cf005182700e001ce005182700c001ccc051827009801cc8051827009001cba051827007401cae051827005c01cac051827005801ca8051827005001cfe05182600fc018fc05182600f8018,0xecc0e900e540e180ddc0da00d640d280cec0cb00c810c450c090bcd0b910b550b260aea0aae0a720a3609fa09be09820946090a08ce08920856081a07de07a20766072a06ee06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02c302870258021c01e001a40168012c00f000b40078003c0000))) else (if page < 9 then (0xee05902bd902b811ee815408b640aa045e6013b6057fa04101ec101e8076080f405b0407a03bf204101cc101c8066080e405304072037f404bd4073c8097a80cf9019f6037019da029012f4032015cc027b009d40272c05600bac03600bac01a00b8e027003c700b801e700b801e7004801fc0120078a015002c500680162802400bbb0db3fc0fc05181f80f9fc0f805181f80f1f80f805181f00f1f80a303e01cff81e00a303f01c3f01e00a303e01c3e01e00a303c01c3c01460730387f038014607e0307e038014607c03070028c0e6060f0070028c0e0060fc067028c0f804ef0067028c0e004ee0067028c0c004efe066028c0fc04cfc066028c0f804cf8066028c0f004cf0066028c0e004ce0066028c0c004cfe064028c0fc048fc064028c0f8048f8064028c0f0048f0064028c0e0048e0064028c0c0048cc064028c098048fe05d028c0fc03a,0xa540a330a1209f109d009bc09a80987096609450924090308e208c108a0088d087908660852083f081f07ff07e007cd07bb07a90788076807480727070606e606c606a8068706660645062d05f105b50579054a050e04d204960467042b03ef03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (if page < 10 then (0xf706f835f641ae097f706c835f641ae0c7d50628257d41aa0c5dd06a8317641aa0c5f206d03581a8092db06beb8357901a80cc06403141097a0ad04ee082f413b820bd056de82ec13b7a0bb056e082f4177f20b904cfc82e4153720a904cfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82f6f412bea0b9b904ade82e6cc147560a3a7051d2828e74132095a3049d1822e8c10f46085fa07903aeb02580afd81ac057ec0d604bde06b015ef035812f681ac057ec0da06bde06d035e7023809fb819c04fa40ce027ee069033ed03281174819408bec0b604bf605f02dfb02e816fb815c08f640ae017,0x80407e207c0079e077c075a0738071606f406b806a3068e06450623060105df05bd059b057905570535051304f104cf04ad048b04690447042503dc03c703b2039d03880373035e03490334031f030a02e802d302be02a90294027302520231021001ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000) else (0x38a0ce06071418004eed60fe03f70236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da82c0da62bfdf810007f03e81b80bc03b01bdf810007f03e81b80bc03e01dc400e204d017808002200e0067303581900c70437f03f01e00e106f03701a00c00507141980c804e0240038010f907903841b40d90497f83c81be0d404f824bfc1e40df06a033c125fc0f007783a81cc0cece04f024011e08a04350018008002080f8060020a0030010004101e00e005e0208f013c07c02000f806802d7004001c40d806102780c005fc50668326e008003881a009e04901800bee008003881a00c204f01800be3c05e01f008003e01a00b58010006102f01700a0020f206f835019e09f0495c010007103601a00a0030b802000e206e036013c09a030f8060828c0f0041e80717051ef835c1700b705180db5814609e04c025f7817c0a004f826812de00ef051827c12208f8003841bc0dc06a03141460a0048fe03e01ea0d4051f083681b20a304cd4828013209604a02475418a0bc05c028f841bc0dc06c0340183c50268127cc147d60a3e7051f2828fec1be0dbdf06d832f741b609bfb06e836f7c1ba0dbf706b825f5c18e097,0xdfe0ddb0db80d930d7b0d630d4b0d330d1b0d030ceb0cd30cbb0ca30c8b0c730c5b0c430bdf0b7b0b170adb0a6b0a1409cb0982093908f008a7085007ec07950731070e06aa064605ef0598054f04f804940458043303ea03ae0365031c02ab026f023301ea01ae01650142012d0118010300ee00cc00aa00880066004400220000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x38a065026f02358f203301900c504af203501980c505482441130007c03841b80d40680320140098ee05f02bc1540a604766027012008d0450212000e106f0324132091d006602801380910470228110084dc05e028013a09a0466782f81600af055029a800c0038810407c03c01c0083f81f40f204f02680ec06f9a0bc04e8268132091cc056027011e08d0426803201600a8050026012208c0425c0100071037013c09a030016d0018008002080f80760380185c010007103701a009a030be02000fa07403601700797c04001f40f407103280f2fc08003f81cc0dc03eeac71707503980e206f017eec357ff83b81b60d0067833418c04edd86c302f813c03f7803e81e40e204900cff03c81c80e206e03401900bc05402800f8076030011004a000fa07a03a01c40dc06c03400f0061f40f407903b01c40d805801e00e2800c004001fc08203c01b8083341820ad0518247a81b40cc065822b6817409e04d822ad207203501980c802287808802400a0030012e207401e00e006402400a5040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eae916a413c01eba05a704f007b811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e8071507503980d4066e58717073019b8b1bb41c8064e046d906d016b761b0c1b405adb06af06a0153581a1c19804cb0009204502181080120050018009d58e820f003875639683a80d5a20cba0c802476a3a083c80e5d5c1e4072,0x11ca11a7118f115310fd108c10430ffa0fb00f400ef70eae0e4a0df50dac0d630cf30c8f0c2b0bd40b7d0b260adc0a830a6b0a0809c9097f08c2084507d60772073606fa06be0674062a05d3057c054a051804e604b404820450041e03ec03a0036e033c030a02d8028c025a022801f601c40192016000ed00bb0089005700250000) else (if page < 13 then (0x10007c83d81d00d805c5f010007d03d01b00b9f40de06e036c19409aff07d03d81dc0de05f4001fe0fa07b03b81bdf00d906b03501900989401a00600290130023f01ba0da06a03301397c0b005782a814c08eee05802bc1540a60477702f81600af055029a000f107703b01d00d09601b006002d0150032000e106f03701b00a08003841b80d80680283a01b00d00648318111b00b8050026412c088d0058028012208e04468028012208e0460223401600a00488238119600a00488238118088d0058028012208c0447083781b80d80680282000e106f03601a00a08003e41e80e806c02e3601700a004c82501110007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023b7814009f04d025811dbc0be050027c13408ec805402401120860425c02c01520a60520223a01700b00548298149f00f007483981c80c8f807803a41cc0e40545402601200890430213c01a20ce0660320121f80f007683a81c80ccfc07683a81c80cc0567602f015a0aa05202333015809c0468228109f80f007683a81c80acd80608274132088ed610007d03d81dc0de03f4001f20e806a8314171fe0e106e036018209fbc02000f2074038819c06f0007d03a01ac0760300168092d007803801a40cc06402471416e037afc09204502181096c09001b0042000c105f02c013a099ff07903841be0d40497903841be0d4067824a000fe07a03881b80d806802f014007dc505d80eef008003e81e40ec06801c7903841be0d404f824a000ff07083541a00cf062e402a01300890430212000e106f03541a00c5,0x1269121f11d5118c114310f910b01066101d0fd40f8b0f420ef80eae0e640e1a0dd10d880d3f0cf60cad0c640c1b0bd20b880b3e0af50aab0a610a1709ce0985093c08f308aa0861081807cf0786073d06f406ab0662061905d00594053b04f104a8045103ee039703740335030602bc0273022a01ad018a013300ea0093004a0000) else (0x118034812408a0380100064029bc0da051828013e09c04b023ae00cf04001c40d805f02780c2000e106f034019a0a30500266000ff07083601a80d005182823004901c008003201600a5e010007903a017c0ae038b802000e206c034013c0619a0cb06282f014009d04d5f010007d03a016c07601db001f40c204f026810403f2e03700f806002f013002f401920c1054828012208e8e01f40c202000e80500190e027007802000f005001adc07e03781a80cc04e0175f810007f03d01d80dc05ebf02000fe07a034819c07d7c04001f40f407403600f25c06e01f00c005e0260074a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008a601b00b805002681280197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0075c010007103701b00d0050b802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c008003201400446007002000c8058028008cf06482c0140099048823a3803c01000740340140064700b803c01000740340148e017007802000e80500191002800c004001100600233815c090047822810dfc0c005f82d815c09efe06002fc1740b60577f030017e0ba05b027bc01de0ea073033815dec0de06c035c18c0968003841bc0dc0680283701780a004e82501190107f03f01e00e00604041fc0fc07c03c0181fc0f007783a81cc0aece057027811e08a0437402e01520a60520223a01600a90530290111d80b005682a814808cec06e034019a0ca0464001f20f607a03a0171f20f607a03a01b00b8,0x150514a1143e13da1376131212bb1264120d11b71160110910b2105c10050fae0f570f000ea90e520dfb0da40d4d0cf60c9f0c480bf10b9a0b430aec0a950a3e09e70990093908e2088b083407dd0786072f06d80682062b05d4057d052604dd0494044b040203b90370032602dd02930249020001b7016e012500dc009300490000))) else (if page < 15 then (0x1f80f007503901780b005682a81497e01700a304401e40e2069f0054028c13c079034807af808003e81e80f205c01e740376828ff01f00e005181d40c1bb0027b00c90608274132091f4060828c13a099b00092045021810804f00f804801e004ae051810407e0390176b006702b809c02e8003c81c20de06a03401920a004e824af008003c81d00e204900cca00e206701b80c00520248f01fc0b603b010007c02dc506082dc1640af053025a000e106f03401920c104ccb809e03e01800bc054026fa079030812408a01d00cdf010007d03c81b00d603b8e013407802000e80680292c03e81c407602f01680a65004901c00c00520260125e010007903b01d0092038b001fc0e206102c013c0417e03f81f40e204f01d807ee007f03e81c40a002f016c001c20d0062828c13e099fe07c02f81700b705180db601820a004c8258111f20e106f03701a00a0ba457f05b027006c01cec05782b414809d048df00fe07d03c8170077700ad0548298122088d8064830415209d04ce8030415209904882337019a0c104e82681231802c010403a0190044001c20db0678334141c20c905c026412c091bb01f80ee06602b00da5803b01780b405200cec05e02b414608cdf04f027013608ab604f026012e086fe07b83981ac0b6fe07c03dc1cc0b6f807b83981ac0b6fe07e03ec1d40bada05d027013608aba04f027013608afe07e03ec1d40dada04f027013608afc07d83a81b40bad605b026012e086d404e026012a084fc07c03d41c80d4f106782bc1460918003c81d80e806102f01600a00380106002000e206e028012408203e01e00a6000f2070835019e0cd06082641250007f83841a80d0066828c140099,0x136d12fd12a4124e11f711d211891171112810ec106c10230fe40f660f0f0eb80e610e0a0db30d5c0d070cb00c590c020bab0b540afd0aa60a4f09f809a20959091008c4087b083107e8079f0756070d06c30679063005e6059c0560052404e804ac0470043403f803bc03800344030802cc02900254021801dc015f00e200710000) else (if page < 16 then (0x3d01780b80518270131c4051fe03e01e00a30408107c01580a80518104063c08d5e07903081680b3c00bb051826c130041010f0028c13c0980208087a0028c0e206a03480a7801460980480104043d041f00a303c7402dc1520a3048ff83841b80d80680283811abc0f205a02c80663c05e01f00ec04001f00e805a8c1380900308104043c00a304f0240082021f0074828c132091044f0028c13c09c02080868c13c0900308104043c00a303f81c40de0640305182781380900208087f81f80f00518204083f80a303e002800c0049401c40ca03801800a4011d00e2a0a303881bc05fc20cf05f027c12c091f9057028c11004801700a2e883e414608802400a2c0028c0320120088028013820b1057028c05c0280087c03201700a90518260121e00c005702a0146031f807802e01600a9051eae0b803381900ae04001c40d0030d5c1c5032eec02d01580a98d816c0ae01b00bb8a03900c960413801cb0209800c6ae0660132fc02b00597e0150028d840d402a65c05d00eb1a02d806d8d015c02ed0c0c8024490240114086042004802000a0030012fd02b015002c01471607203800c8060bf00a80518240032009fe07802f81600af051d8005182400215501140860427402e01520a3048f03051f4107e028c0f9fe0db05f02ec14609de046af02d01580a9c20da06c8324147c08d5e0d702d015380146098020808403bf80f005d82c015a0a3,0x104a10010feb0fa20f590f0d0eb70e6e0e220dd90da70d6b0d220cd60c720c290be00b970b4e0b050aaf0a660a1d09d4097d093108e80892084607ed0797074106f806af063c061705e505a60581055c0537051204ed04c804a3047e04590434040f03920353031402c8027f024d021b01df01c70195014c010d00d1009200490000) else (0x8003e41ec0e106a82e3841bc0be04f827413408ef605d82e016e0a604f80da6c0b601f00e006e026009ed83341760a004e8267e41e40da06c826412510028013c06002d0100044017c08d5e013e046af039c400a004f01800a4040011003df810007f039813c07d2808803b817c0af05501a00a004901800a4040011fe07e03e4146090fe07e03041760b7051dd02b814607f02080fff81f80c105d828c13ff80f006082c015a0a3fe05181c40de04fe00660320146060e8071505181fc0de04f8003841b00d4067828c141fc0fc06082f81760a3ee06082bc14608e020eaf07f028c0e206f0325f010007d03a013408a03c006f4038a828c0fe071037fe0300146090eac71735785f81fc0a304001fc0fa05402780fb811abc0fe05f02a013f301900a805180a376047814605e02a00f804001f00e804801c004ff078838419e0a304f8277f01980c805181f3811abc0c205f02a013f6c19a0a004f827412808cf906d035014609f04e8267f81f80be05d828c13b60014602b009003400dfc0be05c028c13e07e01b0062f81700a304f827006c01c00c5182400ca010ae05181c40de04fa304f013009001eeac71705181c40de04fff05f028c13c07801b007bf814609e026012008203fe820fe05181fba0028c0e206f027fe03c01c00a30408107841bc0dc0678324140099ff05d828c13e09dfe07e03c01c20de06783341800a004ec001c20de06783241460a004ed4028c098048014580088028c0a004f0180080024011004580051813c02401100780128c1380980480104043abc2300a302d00e004001900a0023fc1f20be05b828ff014607c0260123b015e0ad054828c119fe0cf057828c13fec0be05c02dc147fc0fc05f02f01760a3,0x13d8138e133812e2128b124211f911951170114b10e7109d0ff80fbc0f730f2a0ee10e980e5c0e200dd40d7d0d340ceb0c9f0c3b0bef0bc00b260ada0a9e0a0409ae0972092608d0087a083107e50782071f06f006b40678062c05d60580054e050f04c60470043403b7035303170297023e01f501820146010a00c1008500490000)))) else (if page < 20 then (if page < 18 then (0x4b80e206b01f00ec06002f0077d03c81c40dc05002480c00337004001c40dc0500248104053f40e8071030817809a03c0104a00f204901800a40480088003841bc0d806683141417804001f40f206701b80a65807d03580ec06002d0124b00e206b01d80c005a024bc02000fe07903a01a006fb80d803b01b80bc05a029db05f02f01760b205500ea8007d038810407c0380100046e008003881b80d804902280c2e012807802000fa071024811408203801800b4053bb00fe05f02a013e000f9079038419a0c1058028013c09d04902440c10007c83c81c20cf0668280124060f003e81c40d005002080c005a0290044001f20f2070837819a0c104902440c1c20cd058028012208e0447e02e815804101e80b2e008003e81c40d004f01800b7fc1f20c105b828f1a03fc1f20a302080fc05fe00c004001c40dc050026810407c03801800b700100071037013c09a04101c00c005a020eac71707503980e206f027fe033c18008003e81c40c204f0268104060020dc06602f01580a004e8250120084c004001840bc04f024810407c03c01000678419a0bc04e82501238008003881a009e04902080f806002f0105c01e008003881b80c204902080a76017009d04c82441117004001c40dc067030812406128038819c08203701480925c07103700f806e02f014803a000fa07a0360134078030016809003bf40f407403600f007003201800b404802100edf00fa07a03a01b00c203cf207083741ac09d0494001f20f2070834019a0b80500264125c08d0e0ce03f817c0a9f20f206d035016e0a004c82501257e8ba212805602a006e03001300231a02b8150037013e362e882b8150037013f903841ba0d6066824b1a02b815803b015e3406082c405c02cbf02000fe06702b813c07d7004001c40dc06702480c00230007d03881b809a0300100074023ac0cba1c50260123570714098048be02000fa07303600f2e008003e81c40dc04d01800465806c02680f006002d01200478419e0bb057827c13b8007f03881b80a0049022810406002000e8066fc08003f81f40dc05b02780fa3807d02d80ec04001d00cec02800f005a0290088038018008,0x18b7185317f1178d172b16d4167d162615cf1578152114cc1476141213ae130912ca122511b4113710b91063101a0fb60f7a0f210e8a0e000da70d100ca00c160bcd0b430ad20a890a2509ce096a08ed0857080007b7073906ed067d060a05cb057f053604f704b8046103fd038d034e031c02d2026e020a01c1012a00c6006f0000) else (if page < 19 then (0x3a01920c10548290123f80f006082b4146091f905802a41460980485e00fa07903b01600831802c010403a01900b4a00d003701780b4053920c506082741320969400dc05e02d01480223805c0208074034019ba00fc04e01f003974813c09000f0042aa827813001e00c5d204f027003c01cba409c04c0070031c20db05d82741335541f80ae03e00baaa83f815c07e01755506602b809802eaaa0fe05401f8051f20e104e826411146090038814409f60014601b006801ac01520a304c8247541820bc05181e3d817c0b7051825ab814602e002d7028c0aa02ed5057028c05df00a303c0197e01aa0a303c7083501a20cf051f083501a20a3048fc028c0f00559702b80e406e03200f806e03001780b402400e0025c41a00ac050024411c06c03400f007003001680a7f018008003f81f40f406e02f017008203e0187f03c018007f03881ac0bc05002080f8060020bc02000f207403401800b405402400e0030012c004001fc0ec06e02f010407c03c01c00c30010006e02080f807803801800bc05400eb604001fc0ec06e02f00f8070037019005b0010007103701b00a004101f00f0070030bf82000fa07a03600f007002000c8058011e40e206c030814008203e01e00a404180080037010407c030017809804000e8003881b80d004d01f00c005e0260077f03e81d80e206e028013407c03b0184001fc0e206702f014007c030017803a000fa07a03a01840b805802800f00413a09601e807c03b01800b404800b8003e41e40e106f034019a0a00495f025808003e81c40de06b01800b6000fe07103581780a003e01800afe81c40dc03e01d80bc05a0290134001e40e8051024811404001900a7d03881a007603801780b40520268002080f807002d00e8068028011d4067830417c09f04b02481237e04001fc0fa06b02f013c07d0007d03c819c06e0300148092fc08003f81f40ec06e01f00eec007d03881840b005001000763c05702780f804001f00c803be81c40d003b01b80bc05a029,0x16ee16a5165c161315c9157f153514ec14a21458141913da139b135c131d12e112a21263122411e511a9116d112e10f210b6107a104b101c0fed0fbe0f8f0f530f170ee80e430d9e0d070c700bd80b4e0ac40a3a09b0092508a9082c07af073306b6063905c8055704e6047604070397032802b8025501f1018e012a00c600620000) else (0x2000ff07c83c81c20d406803341400928003881600a004101f00c0040019008803801180080030817809e04902080f005e019a082000e206e0248114060020008803b8118d42fc0ba03f81f40dc06102a0107c010007d03881b80d003801680a401180080034010407c03c01800a404c024a8034014006002901200800320110075701b80a003e01800bc05a020008802e000e206e036014007803001680900195c06801d80e006e03001780b405200eae05401fc0f207101f00dc05e02900779035019e0be057828013e09a0494001fc0fa07403701b00bc03b01be801e00dc06002f01680a805200cc003c81c40dc05002080f8078029a804001e40920300148090040019ba03e81b807603701780b40520148003e81e40e206c02480c00320118003e81e80e8071037014005a0119e04902080dc03e01a00c8052000f9079038419a09f0490246f812c04001f40d603b01800b7e419a0bc051828013e09d04cc001e40e204901800a4040019f9070837819a0c506082640c100079033815c09e02f0148067c81a80cf05f028013e09a0475f023808003e816c07602000efd03a01c40dc06102680f00618004101f00c003a01900b00225007102480e0052024008cd816c04101d80dc04c016b802000e206702800bc0537e03f81f40e205b02780faaa83c81e009e04901c003d748aaa0f004e02480e001caaa0f207803801240700304a006e02f01680a4032011be01fc0fa07403881ac0797e03f81f40dc05e02080ee3807d026808003a014008dc00fa07103701a00a0030be02000fe07d03a01b00777803c81d00e206102480e23807d02680b404001d00a4a00ce04901800a4048019a081f40ca03801900b40291e02f010406e01f00c803a5806c02080bc05a0240065c00f2071036013c082029b801f40e2068028010405b1e03f813c05e02000f806af007d03c81c40b004901c55507e038012407c0305f00fa07a038818409b5541f809e04901f003d5541fc0ac04901f805955419009e049012003df20d7067832416e09ff906b82ec16e09f01b7803001580a805180c6f816e0a304f826406dfe0b7051827c132036,0x187a17fc176516e8166a15ea156d14f0147313f6137912fc127f120f119f113010c010500fe00f700f000e9e0e3a0dd60d730d100cad0c4a0be70b830b210abe0a670a1009b90962090908b00857080007a9075206fb06a4064d05f6059f054804f1049a044303ec0395033e02e7029b0251020501b9016d012400db009200490000))) else (if page < 21 then (0x160012408a043021005e012008803c009f80f006082bc15a0a38003881b80a004d02080f807003001680822007102680bc05a020008803b43871419c0cc03881bc05fd58dda17005182000e206c030813c08a030fc07803041740a301d00b0051f80f006082b814602e01600a3f01e00c105682a4147f40c105f02ec16e0aa020f703981bc0d6068033c1940c802779039019c0ae05181c40de0648003fc1f20f2077035019e0bb057824a5807d02680f006002d0148033641920c5058028012208e9401bc0ce03801800a40490007d03881b80c204d02080f80600209601b007803001680a40190007d038817009a04101f00c005a0200065c0100071032814008a030b802000e206e03281140616004001840bc0550228082000fa07a03881940a004501e00c2000d004101f00f00600290130080011c08d5e17104001f40e206102a01340414104001fc0fa071037013408a03b0187f030415e0a304881fc0e206f0320106000fe07d038812408a04101d80bc05bda8d5e17004001f40e206e02800c00538d016c0ae02080ff7601840be054027eec0b002000fa06102f01500a00490228083811abc2c00d404001f40c2054028013c09204501068706701fc0e206f0324a00ca04501c00c00520269d02e80fe07d01f00f007603201563405b02b8150027f004001c40dc061024810407c03c01480825807d03880f006002d01500a65004501c00c0052026002ff03f01820be057028c0fc04101feec03f817c0a801fdd81c50a082e810007f03e815007c03c01b807e000c105f02e015e09d048ff03f01f20f006082f815e0a3fe05b02b813c04101fe3605b02b80fe04101ffe02e815c07f03e010407fb60cd0608274132091db06082f81780bb05902a8083f40e2068028013408203e01e00e00600208801c4092030010006402200e8003e81d00e206e02e014009a0410187e03e41e00e106082a008203001050016c0a804c01f40e204101f00c00417c04001f40e807102e01340830007903841bc0d806b030413a0928003c81c20d806a033c1920a00494001c20de06c0324182091fc07c83841980c906082640830007903841a80cf0648304132092bf05f02000e106c028010007f03e81d00e203c01d80bffc1f80f907803841980c806082f81620af0540248120041f003e81c409204101800b4052011,0x1ab91a3919f01966190218a9181c17b91756170d16b7164715e41566150214ac145513d8138112f712a0124911f211821105108510070f8a0f0d0e8d0e4e0e0f0d820cdb0c8f0c380bc70b880afe0a9a0a4309d3099408fa08a3084007f707ab0755070c06a9062005bc053f04cf045103ed037c030b02b4025101e0012e00700000) else (if page < 22 then (0xfe07c02f81700a303f00da020fc07803841820be057028c13e07e020eaf05181a80cc064a304801a80cc0640086ec07083741b209f04e824b5707140c2051027eb032e87141980c8fa079038813408a04101f00e0052020ba4098048010404201f8003841bc0c906283041600a0048823b1a030417e0360174001c20de06e032418a0a0d5c1c502ac001fc0f207603a01b80d005e01f00df58197438a065d6065d0e281c40a204f88014006001d0088038011ac0cba1c5002ff835c17c0b805b82c8132036b0830010007d03d01700820300106a82d815c04101ffd02f81760aa04d00eb841bc0dc06c033c13e091df05b02b808203fe046b032e87142c008003e81840bc0500105d007f83c81be0d4049007b1b17e416c0ae02080ff781740b6057010407f8d816c0ae02080fc03f0007f83f01f60e106f03601a80cf0660326f808003e81e80f204d02280f32f02e816c0ae02080fef008003e81e40d005801c63405702b0082031c906282e01600a90530292f808003e81e40d805c020cb00a204d02280f006002d014eb032e87140c2051027eb032e87140ab0007083701b00c90500246000c105e02e016002100f80762005002080c005201900880338a0c0028803f2f17441740b605702b00d003801800bc05200ecb80ba05702b0057900a304f824411e04c020fc83c81c20cd060827c124091be05c02b81580a8051827c13807d03881b807c03b00e0062000ff07e03e41d40de06b82f8175d58e2e0a303881b80d804101f00f006e03001780b405200ef006702b814606f03200bf0416e0a304f82671a02b814609f04c810407f8d82e00c1057023010007103701a00a0041cbc5f907a030414809402080fc05f3e0910478197901a80cc06283041600a905302901239c0a30270130091ab838a005d6065d0e283573c17c0b0057828fe41920c10548290123f80f907803040820300107e03e41e00c10490104060020,0x161015ba152f14f014a7144e140f13d013541308128a124b11f411cf1152112010d4107d104b0fe80f770f3b0ef20e9c0e600dd30d7a0d2e0ce50c990c0e0baa0b5e0b070ac80a720a1b09b7096b093908e2087e081a07ea0750071106bb0658059a05290468041203d6037d02f0027d024e01d101950170013e010200b900630000) else (0x1740b500fc07c83c81e00d006403001700ae054828c12208a0430210100070027813009204101f00f006002fb000a302780bc02400f002580097028c0dc04f01f00c005e02a0090013a0028c0de04f017fe03c015c0a905182000e0041018fe03e01e00ae05181c0083ab838a14104001f40f203c01c00c005a029a082000fa07902481140700300148093f01e00c1057028c0e0041e806082a4146091f807403841a80cd060828c13a09804881075707141ab0007e03e41e00e106082a014609d04c8244083f80f0057028c120070020c0010407803701780b4052019008c001c40d806802680f006002d0148047f01e00b605602a0146098048010406c030,0x7f9069c064305b60577050704b1042403a603500314028a026501cd01770107008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1425 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9197 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x1000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001205000000010101010042080002045100010000000092025001800000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9198 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9198 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9198 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9198 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9198 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9198 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9198 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9198 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9198 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9198 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9198 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9198 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9198 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9198 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9198 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9198 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9198 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9198 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9198 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9198 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9198 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9198 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 17, refAt (1408+i.val)<9198 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1425) : refAt i<9198 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9198, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1425) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9198, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1425
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a9021cc12bc08730617021cc157c08730793021cc1454087305b1021cc258408730949021cc15940873060f021cc2374087302dd021cc0f9c087303df021cc0c1c08730095021cc288c08730863021cc023c087305a7021cc078c08730987021cc1904087301ff027740f7e0f1e03df82fe80f7e0ffa03df83d180f7e0ada03df857180f7e0a1e03df82b880f7e0aea03df82e880f7e0b2a03df81f380f7e0a2a03df81f080f7e0b0203df823980f7e129603df82be80f7e109203df80e180f7e0a8e03df82f480f7e060203df83e080f7e08d203df84a980dba004303250010c1ff40043057d0010c20b40043084b0010c1e3c004305fd0010c15dc004305730010c15bc004304af0010c12b4004304ab0010c12a4004302110010c085c004302130010c0f7c004305d10010c21c4004307770010c1e34004304730010c10e4004305b10010c0e7c0043094d0010c252c0043036f0010c0e24004305650010c11a4004304550010c158c004305610010c1db40043043d0010c02bc004300bb0010c02f4004309030010c1e240043011d0010c00840d51043d83c7810f60bfa043d82bb810f60ae6043d82b7810f6060e043d804a810f6158e043d84058208a08730439021ec0c1c087b0093021ec0244087b008b021ec209c075104398034810e60ffa043982bf810e60afa04398196810e60f1e043982fe810e6095a04398255810e6095204398257810e60c2e043982a3810e601720439805e810e60186043980bc810e60d6204398009810e6124e0439835b810e6089604398221810e60d820439856e810e6087a0439821c81bfe0ada06ff82b481bfe0aca06ff82b181bfe0b3606ff82ce81bfe08d206ff8010820320d6301790358c02e40d63078f0358c17f40d6305770358c15cc0d63056f0358c15ac0d6305670358c12b40d6304ab0358c12a40d6304af0358c185c0d63055f0358c1ff40d63032d0358c1e4c0d6305a70358c25a40d6309670358c15940d6304690358c11540d6305690358c15b40d630ae10358c1ae40d6306bb0358c052c0d6306ff04494112e0ffa044b81968112e14ae044b837d8112e01d6044b80a28112e0d76044b824882bea0887078f0221c21c4088705fd0221c1ff4088706c10221c0734088705610221c1ec4088707b30221c158c088709030221c0084088705650221c1e24088705690221c2acc0ad903df83fe80f7e0afa03df841680f7e0afe03df825680f7e095603df825480f7e095e03df830b80f7e0abe03df82ba80f7e151603df857380f7e161603df82b880f7e0f5203df82b680f7e0ad203df83d180f7e0aca03df803480f7e0ac603df82d380f7e0ac203df82cd80f7e0b3a03df804880f7e002603df823480f7e08e203df822a80f7e0bd203df849380f7e126203df805c80f7e017a03df80bc80f7e021e03df81ef8110e0d82044382288073207bf032d01efc1bec07bf00eb01efc052c07bf06bb01efc1bfc112101cd825780736095a01cd825580736095201cd8360807360d8601cd8225807360886058a80e5c17341085010f81b18043e0f1a010f83bb8043e0b9a08428014c1ff40053057f0014c212c0053057d0014c009c0053032f0014c12ac005304ad0014c12a4005307930014c12bc0053032b0014c207c005307d50014c0724005301cd0014c0a74005302bd0014c0d8c005303e50014c1e34005306010014c1ddc005308dd0014c1744005302f90014c0844005302170014c084c00530a8b0014c2b9c0053098f0014c0e04005303970014c1ea4005300910014c004c005305cd0014c11a4005304710014c17a4005300bd04214009e095a002782558009e0952002782578009e0c2e002782af8009e0ffa002781978009e0a2a0027825a8009e0966002781ef8009e06be002782138009e0856002782c08009e08e6002782c48009e0eee002782e88009e0aea002785458009e15ce002782b88009e0ada002782b48009e0aca002782b18009e0ac2002785838009e1616002783d48009e1622002782be8009e0afe0027858b8009e163e002785908009e1632002781958009e103e002780e58009e11ba0027817c8009e04220027810b8009e0426002782d38009e06f6002781c98009e0b9a002782348009e08aa002784218009e00520027805e8009e004e010f80598043e0602010f855e8043e0f82010f83c08043e09b2010f83d38043e1576010f831e8043e1106010f83d08043e05ce010f83dc8043e021e06b0846ec1ff411bb032f046ec145411bb050f046ec12bc11bb04a9046ec2374164708570591c0a9409d10b1b83fe82c6e0eee0b1b82e882c6e15160b1b82ba82c6e0ae20b1b82b682c6e0ad20b1b82b282c6e0ac60b1b82b082c6e163e0b1b858d82c8e0a1e0b2383dd82c8e0f6a0b23828982c8e0a220b23825782c8e095a0b23825582c8e09520b23858e82c8e0db20b23802082c8e00860b2382c582c8e00b20598858cc0f7c16330b17058cc2c841633035f058cc1ff416330515058cc109c16330581058cc162416330777058cc174416330a8b058cc15d416330571058cc15b416330569058cc159416330563058cc158416330b11058cc15f416330b1f058cc2c6c1633050f058cc1eec163307b5058cc10ac16330473058cc144c16330511058cc12bc163304ad058cc12ac163304a9058cc2c64164707c10591c0ee4164704670591c02c4164709310591c030c164706d90591c0104164700430591c162c1647005902cc42c860a2a0b21821382c860b020b2182c482c860eee0b2182e882c860aea0b2182b882c860ada0b21804982c86119e042c858cc2c6416430b070590c1ff416430b110590c15fc164304a90590c143c164305150590c109c164305810590c1624164307770590c174416430b0b0590c0cbc16430b170590c1364164307910590c0b24164304e90590c0a6c1643030b0590c15d4164307a10590c15f4164305710590c15b4164305690590c1594164305630590c10ac164304730590c0f7c164304ad0590c12ac1641) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc30358c2c6c0d6307ab0358c13640d6307910358c0c640d6302c90358c22fc0f41050180f1814060a2a05018257814060c1e0501814e814060ffa05018197814060a2605018256814060f9a05018320814060a1205018277814060a0206b1814c81ac6050a05be8354c0c5c0d5307fd0354c0cbc0d5302dd0354c181411b9044383fe8110e0afe044384258110e053a044381978110e0a2a044382578110e0802044381d48110e07e60443841b8110e057e044380f18110e130e044383208110e0e820443844f8110e03fe04438279819c208730027021cc00a408730021021cc0c5c087307fd021cc15fc0873084b021cc1e3c087305fd021cc15dc08730573021cc15bc087304ad021cc12ac0873) (ReplayFast.packedGroup 2 0x6c183fe81b060afe06c1814e81b060d5206c1828a81b06095e06c181b281b06104606c183bb81b060ba206c1858581b060c1e06c183a081b060d6206c1818381b06012206c1828080ea20d6307770358c17440d6305750358c15c40d63056d0358c15a40d6300690358c1ff40d63057d0358c151c0d63))))
def a0 : List (Nat × Nat) := [(16,0x3f01f20e106002b81460a104001c4082020), (19,0x1f80f0057028c0e0041), (20,0x7e03e41e00c0057028c102041), (135,0x6c308f03f014607c02a013c07c02000f807401c004), (229,0x6ec361847814605402780f804001f00e804801c004), (230,0x2c0047814605e01f00ac04e02000f804801c004), (495,0xfe078030015c0a304882000fa07102080f805c020), (540,0x1f80f907803841800ae051810405c020), (542,0x1d041f20ae051810407e01f), (545,0x7f03f01f20e106002f81460a003f00e806c01e), (549,0x35785c019e0a304001f40e206e02f813c060027), (640,0x1dc0e106e835019e0be051828013e091), (852,0x3fc1f20e1068033c1460a0), (856,0x3a003e41800a304882000e204101f00bc040012), (864,0xf907703841800a3050024410007e038810405e020), (1134,0x8003e41c20d4067828c140060), (1421,0x740097028c09e03e01800bc052012), (1424,0x3e41e00a3038010407e02f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ed81d380fb614ae03ed837880fb60d7603ed82ed80fb60ada03ed80a280fb6020203ed81f681e8a089707fd0225c15f40897032d0225c0c640897048b0225c1fac089707c10225c151c089701310225c05e4089703a70225c15b4089705690225c1eac089701410225c04dc0255018784258061e07ca018783c681ac20257082d0095c1ff4025703a70095c15b4025707a30095c0f7c0257014b0095c051402570afb04484031601b600c5801080316005200c58013803160ffa00c582be80316105a00c5842580316065a00c580958031600d200c580c3803160d6200c582a3803160f1a00c5805f80316018600c580628112e0262044b80bc8112e14ae044b81d38112e0ada044b82b48112e0f4a044b82b28112e08ca044b82b18112e0ac2044b81ef8112e0296044b80a28112e07da044b829d8112e0632044b821c8112e0f56044b851b8112e116a044b85188112e10f20b1e821cc13640f2103ed803480fb60ffa03ed82be80fb60f1e03ed828a80fb60a2603ed828880fb60a1e03ed83cd80fb60b4a03ed821080fb60ba203ed82c080fb6112203ed82c380fb6117e03ed809a8165a07bf07fd01efc0cb407bf053101efc239407bf054101efc103c07bf053f02024077e096e01df82598077e063601df80a68077e0f5a01df83c08077e09be01df80ef818b2074f078f01d3c17f4074f07fd01d3c15c4074f0ab301d3c2b84074f057501d3c1744074f05a501d3c20f4159d018780348061e0ffa018782be8061e105a018782bf8061e0f1e018782fe8061e0aee018782b98061e0ade018781968061e095a018782558061e0952018782578061e0c2e0187828a8061e0122018780458061e119e018785688061e15920187856b8061e1596018781f48061e0742018781f88061e07da018782b68061e0aca018780808061e118e0187840d8061e0b02018782b88061e15c6018785598061e0ac6018784498061e0b3a018782ba8061e147e018780908061e0ba2018780be8061e15b20187853a8061e11720187824c82bea025707fd0095c15fc0257057d0095c009c0257078f0095c17f4025704ab0095c12b4025704a90095c1e4c025705150095c12bc025707a30095c2584025709490095c252c025703dd0095c0f5c0257056d0095c11cc0257054d0095c0404025704650095c15c4025705750095c20f402570acf0095c04c4025700ad0095c17a4025703010095c01b402570ac90095c1e04078100db80108036e005200db80138036e0ffa00db82be8036e105a00db83c78036e0bfa00db82558036e095a00db82548036e0f2600db83498036e01b6012b80958061e024a018781d38061e0f46018784b08061e07ba018780c380f7e0ada03df823980f7e020203df843180f7e0ed603df856780f7e100203df809880f7e09be03df805680f7e00da03c081d3c212c074f07fd01d3c15f4074f032d01d3c1454074f006901d3c024c074f054701d3c1ac4074f017901d3c070c074f078d01d3c295c074f05d501d3c156c074f06cb01d3c1604074f032301d3c1bfc074f056d01d3c1e9c074f056901d3c2004074f04bb01d3c130c074f04df01d3c1a0c074f07ad01d3c0c6411a5012b83fe804ae0afe012b8425804ae0afa012b8255804ae095a012b8254804ae0f26012b8212804ae12be012b821a804ae1046012b8034804ae08e6012b83bb804ae0d62012b8463804ae0ba2012b8048804ae0116012b8573804ae1122012b81d4804ae07e6012b84c1804ae1486012b84fd80e0a01b70021006dc00a401b70027006dc1ff401b7057d006dc20b401b7084b006dc0c1c01b70187006dc01a401b706b1006dc151c01b7078d006dc208c01b700bd006dc04c401b70179006dc070c01b7012b006dc1a8401b70069006dc1ff401b7032d006dc0e9c01b70a5f006dc14ec01b7074d006dc036c1055018784258061e004e018782558061e095a018782548061e0f26018781ef82582025707fd0095c15f4025701250095c0c1c0257084b0095c0cb4025705150095c144c025705110095c143c025700690095c1ac4025705470095c1e34025701310095c05e4025701c30095c295c025705d50095c1604025706ff0095c15b40257055b0095c1b2c0257090b0095c1b0c025707a70095c161c0257030f0095c09240257074d0095c1e940257079b0095c061c0b2d012583fe804960f1e01258092804ae0b4a012b82e8804ae15ce08e08010c00a4004300270010c1ff40043057d0010c20b40043057f0010c212c004304ad0010c12ac004304a90010c12bc004306170010c157c0043032f0010c0cb4004305150010c144c004305110010c143c004303170010c0a74004300210095c10e4025700690095c1aa40257068f0095c1b04025700930095c151c025700bd0095c05e4025701c30095c295c025705d50095c1604025706b10095c1e34025709bb0095c1bfc0257056d0095c15a4025705650095c1d2c025706a10095c169c025702bf0095c1d04025704f30095c2374025702ad0095c1b0c0257012b0225c1bec089700f10225c03ac089701450225c249c089706bb0225c161c0897044b0248c124410870ae70421c165c1087059503dc41b0e0ada06c382b481b0e097206c3825b81b0e0ab606c3836581b0e0d9206c383d381b0e064606c3819381b0e040206c3811a81b0e097606c3826181b0e09be06c3834081b0e0f5a06c3818c8234a0d4307fd0350c15f40d4304b90350c12d40d4302f70350c004c0d43012f0350c1a840d8706cb0361c1b0c108706190421c133c108703230421c0bc4045d074b82b681d2e0ad2074b82b281d2e095a074b825581d2e0952074b825781d2e0c2e074b82af81d2e096e074b83d881d2e0b4e074b84cb81d2e025e074b83a58210e05ea084383648210e0f4e0843819382b520f63029d03d8c1ff40f63032f03d8c0afc0f63074103d8c13cc0a0106ff83c781bfe0bfa06ff83fe81bfe0a1e06ff82b881bfe156606ff82ba81bfe109206ff82ca817420d6307770358c1dcc0d61) (ReplayFast.packedGroup 3 0x949006dc008401b702f9006dc145401b704af006dc00ec01b70033006dc0f7401b70389006dc1aa401b7060f040c40316109600c58013803160a2600c5828780316096e00c5825980316060200c580368031600d200c583e08031612a600c581e08031606de00c583bf80316006600c5827380e22004300290010c212c004307fd0010c15f4004300270010c0cbc004304b50010c12cc004300210062c036c018b00c500c3c133c030f080b00c3c0c1c030f025500c3c061c07db047301f6c112c07db03ed0248c0c04092300690248c1f04092309530248c2aec092303dd0248c0e7c0923036f0248c0f6c09230127046140fb60ffa03ed82be80fb6105a03ed819680fb60a8e03ed809880fb602f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1cf00c3c061c07b7038901edc00dc07b7002b01edc0f7407b7039f01edc1aa407b7060f01edc155407b701e301edc0a340cb5018783fe8061e07b60187828b8061e0952018782878061e1292018781978061e09d20187817c8061e03b2018784ac8061e0cb6018781ee8061e154a0187801880e7a01b7084b006dc1ff401b7057f006dc0a6c01b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f9006dc1ff401b7057f006dc212c01b7032f006dc145401b7050f006dc12bc01b704a9006dc136401b70791006dc0b2401b704e9006dc0a6c01b700db00c3c0dbc030f) (ReplayFast.packedGroup 0 0x1b70949006dc008401b7))))))
def a1 : List (Nat × Nat) := [(16,0x7e03e41e00c0057028c082020), (98,0x7e03c01800ae0518104062021), (109,0xfc07c83c01800ae054828c08202e), (146,0xe005181fc0be04f), (149,0x2e016007002b814608003e81c40cc0640278120060020), (239,0x5f807e03c01760a304881f40e206d), (467,0x65d0b0038014608003e81c409e020), (495,0x2e00e005182000e206e036013c06002f), (540,0xf907402a4146091), (895,0x1d58cba17e07f028c10007f03e819009e03e), (984,0xf9077038419e0be051828013e091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b0221c158c088705650221c16b4088704d90221c1e44088703190221c1aec088701790221c0714088700b10221c1194088705b30221c202c0887084904114012e0f1e004b82b68012e0ae2004b82ba8012e10e2004b82e88012e0ffa004b82be8012e0bfa004b85708012e1566004b85718012e15ba004b85448012e08e6004b817c8012e1096004b82bb8012e0ae6004b82b78012e095a004b82558012e0952004b82578012e0c2e004b82b08012e163e004b82a08012e0b4a004b801d8012e006e004b841e8012e0b36004b82ce8012e0b42004b84058012e0886004b80588012e125a004b80618012e028a004b82808012e0db2004b857d8012e009605b28221c1184088704650221416860ada05a182b8816860aea05a182e8816860eee05a183c7816860bfa05a183fe81686156605a18571816860aee05a182b981686106e05a18411816860b5605a184fb81686124205a180df8168611fe0afa82a0c15c40a83057502a0c17440a83077702a0c1ff40a83057d02a0c1e3c0a8305fd02a0c2b840a830ab302a0c2b8c0a830a8902a0c15fc0a83084b02a0c14540a8304af02a0c0a740a83060f02a0c1aa40a83074102a0c208c0a83031302a0c211c0a83092102a0c24e40a83019b057d4110e0f1e044382ba8110e10e2044383fe8110e0afa0443858f8110e0ba2044383bb8110e0b1e044382398110e05f2044381928110e1096044382fe8110e0aee044382b98110e0ade044381ed8110e0962044382d28110e0062044384e28110e107a044382c68110e03b20443822181506028a054182808150615f6054182d9815061242054184058208a0887078f0221c1744088705a50221c21c408870b1f0221c1ddc088703df0221c05cc088701b30221c2c74088708af0221c1764088704a30221c121408870afb0221c164c088709210221c20ec088708270411407ee004201fb806d807ee030e01fb8239807ee018a01fb817c807ee005201fb8013807ee0ffa01fb82be807ee105a01fb8425807ee095a01fb8255807ee095201fb8257807ee0c2e01fb82b4807ee0aca01fb82b1807ee03f6044382ce8110e0886054182808150607be054180bc815060162054181818150608ca054182348150608ce054183d2815060b36054183d581506100605418258815060f22054180e78150605aa064c8280c0c6c0a03014d0280c1eb40a0301d70280c139c0e4d049184c181e92089704370225c1094089703f90225c07140897012502ad4110e095a044382558110e0952044382578110e0c2e044382b48110e0aca044382b18110e004e044384258110e0052044380108110e018a0443806d8110e030e044380fd8110e0b3a044382398110e05f2044383fe8110e0afa044384168110e0afe044382af8110e065e044381968110e0f1e044382fe8110e0a26044382888110e053a044383548110e0d1e0443841b8110e0f62044382d38110e005a044380098110e0b360443826d8110e07b6044384ac8110e04de044381388110e0a36044385448110e039e044384228110e09ce044382338110e154e093080fdc15a403f7056500fdc158c03f7047300fdc0be403f707fd00fdc15f403f7082d00fdc15fc03f704ad00fdc12ac03f704a900fdc12bc03f7061700fdc157c03f7003300fdc00dc03f7002b00fdc166c03f705a700fdc07ec0887080b0221c1e94088704650221c02c4088701790221c10dc0887029d0354410de0ffa04378196810de14ae043783c7810de0a2a04378289810de0a2204378287810de0b4a04378210810de07be043783cd810de0ba2043782c0810de0296043780a2810de1122043782c3810de0a7a0437809a8165a03f707fd00fdc15fc03f701e300fdc15f403f7078f00fdc145403f7051300fdc144403f704af00fdc1a3c03f707b100fdc169403f7042500fdc10dc03f705d100fdc049403f70ae700fdc2c2c03f707a900fdc14d403f7064500fdc07bc03f701f100fdc1e9403f705a100fdc119403f7018904994061e05f2018783fe8061e0afe018784258061e095a018782558061e0952018782578061e0c2e018781838061e0126018780488061e0116018780428061e030e01fb82b4807ee119e01fb8522807ee0aca01fb81d4807ee088601fb8200807ee0ac601fb84c1807ee106e01fb83c181672030f030700c3c0be4030f032500c3c1e3c030f05fd00c3c15dc030f057300c3c15bc030f056b00c3c159c030f04ad00c3c12ac030f04a900c3c12bc030f061700c3c1ff4030f051500c3c15b4030f05ab00c3c15c4030f0a8900c3c15d4030f05d100c3c1ddc030f082300c3c1534030f080b00c3c209c030f0acb00c3c078c030f09c900c3c206c030f056500c3c1914030f01ff00c3c1cfc030f056300c3c13bc030f003300c3c07c40b3500db80108036e018a00db817c8036e005200db80138036e0ffa00db82be8036e105a00db82bf8036e109600db82558036e095a00db82548036e0f2600db828a8036e095e00db83d18036e129200db82b68036e01b6018781d58061e030e01fb81c4807ee07da01fb8183807ee004a01fb81cf807ee03c601fb829a807ee139201fb80fd8112e10c6044b85648112e1016095e81f6c119c07db07fd01f6c15f407db078f01f6c17f407db0ae101f6c11cc07db092d01f6c1c1407db014b044940f6e0ffa03db82bf80f6e109603db819780f6e0a2a03db828780f6e095e03db825480f6e053a03db835480f6e0c1e03db840c80f6e12b203db80e8813a2030f00db00c3c0eac030f046700c3c1e3c030f05fd00c3c1ff4030f07a300c3c15b4030f0ae300c3c143c030f057100c3c15d4030f05d100c3c1654030f051500c3c0f84030f058100c3c252c030f094900c3c11cc030f002100c3c0314030f02f900c3c00a4030f057f00c3c212c030f057d00c3c144c030f051100c3c12bc030f003700c3c00ac030f03dd00c3c0e7c030f029d00c3c1aa4030f060f00c3c1554030f068f00c3c0f9c030f050100c3c0c1c030f00b100c3c070c1091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7910221c0b24088703190221c2bcc088706bb0221c0a6c088701790221c0714088700b10221c1194088705b30221c07ec088702550221c1aa4088705a90221c00c40b4901fb828a807ee0f1e01fb82b8807ee0aea01fb8437807ee0b0201fb82fe807ee0ffa01fb8571807ee0a1e01fb82e8807ee0b2a01fb83bb807ee156601fb84248208a009700210025c036c009701870025c11cc009700c50025c00a4009700270025c1ff40097057d0025c20b40097084b0025c1e3c009705fd0025c15dc009705730025c15bc0097056b0025c14540097050f0025c07ec0097056d0025c15c400970ae30025c2acc00970ae10025c0fb4009705750025c17440097086f0025c1ddc009705950025c16040097) (ReplayFast.packedGroup 2 0x5a18289816860a1e05a1815981686050605a1834a816860d0a05a18273818a2088705710221c15d4088705d10221c0fb4088704730221c0be4088707fd0221c15fc0887057d0221c1e3c088705fd0221c15dc088705730221c15bc0887056b0221c159c088705630221c1594088705ad0221c13640887))))
def a2 : List (Nat × Nat) := [(37,0xfc07c83c01800be057028c0fa041), (109,0xfc07c83c01800ae05181f408202e), (195,0xfc07c830015c0a302080fc05e021), (253,0x32e85f81fc0a304001f409e03e), (493,0x1f80f907803841a80c0051828013a099), (502,0x19741800a304001f40e206e02080f8060029), (539,0x5c01c00a304001f40e206e030013c06002f), (545,0x32e96a41f20c005f828c12208003e81c40dc05002080f8060021), (549,0xfe07002e814608003e81c40dc06002780f806002f), (584,0xc680be051827c132036), (640,0x17e014609d04881f40e206d), (672,0x32e83f01f20e1060028c14008003e81c40dc04101f00c005e00e), (720,0x3f01e00db068033c19a0a3050027412808c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa70014c0efc0053022b04a940086004e002183fe800860afa00218416800860afe0021842580086095600218256800860952002183c9800860a2600218288800860a1e00218257800860052002180108012e05f2004b80628012e0096005781b18015e07ca005783c68015e030e005783bb8015e0a5a005782e88015e0aea005783dd8015e1516005785738015e0ae2005783da8015e0ada005782b48015e0aca005782b18015e0ac20057858f8015e01b60057809a8015e086a005781008015e0f360057801b8015e0062005785218015e12da005784c78015e03de0057840d8015e0b32005783d38015e03ee005782368015e11fe0057802b809261262024980408092608b6007c8100c0a740d5101f78251807de093201f7835b807de02e606b880f7c036c03df036300f7c1ff403df078d00f7c1ddc03df05d100f7c2a2c03df057500f7c15c403df056d00f7c15a403df056500f7c158c03df056100f7c2c7c03df01ef00fbc05cc03ef017b00fbc1adc03ef06d900fbc125403ef004d00fbc03dc03ef044d03e9407be0d7601ef84de807be063201ef821c80efa026b050f009ac1ff4026b0777009ac1744026b07bb009ac1ed4026b0ae7009ac144c026b0511009ac2384026b0921009ac1664026b0917009ac1adc026b01bf009ac05cc026b06c9009ac12640d7100db807e8036e01f208088025c0084009700c50025c0be4009700290025c009c009707fd0025c15f40097082d0025c15fc0097084b0025c12b4009704ab0025c12a4009704af0025c185c0097055f0025c1e3c009705fd0025c1454009705130025c1444009704b90025c12dc009700db0025c061c0097004b009ac04d403df030d00f7c2b8403df00fd00f7c03e403df010100f7c03ac03df056d00f7c224403df056900f7c174403df086f00f7c159403df077700f7c169403df056300f7c160c03df06a900f7c15ec03df068f00f7c073c03df060f00f7c237403df074100f7c0ab403df031300f7c24e403df01ef00fbc0c9c03ef019f00fbc167403ef07a700fbc00cc03ef002b00fbc166c03ef05a700fbc136c03ef01e300fbc092403ef020100fbc190c03ef023500fbc07c403ef04c100fbc130c03ef072100fbc193403ef07df0340407be05f201ef828a807be0ffa01ef82bf807be095e01ef8307807be0e8201ef8354807be109601ef8197807be095a01ef8255807be095201ef830b807be0a2601ef8287807be07b601ef82cd807be103201ef8016807be09d201ef81d2807be115a01ef8158807be04e601ef80f1807be0b7e029880e7c1ff4039f032f00e7c0cb4039f026f00e7c09c4080501358025804d600420135806d804d6030e01358239804d6018a0135817c804d6005201358013804d60ffa013582be804d6105a01358425804d6065e01358256804d6095601358254804d6095e0135830b804d60a1e0135809a8073e0ada01cf82b48073e0aca01cf82b18073e0ac201cf80e7807be0b3a01ef8280807be03ee01ef835c807be125a01ef82e8807be0ee601ef80b9807be036601ef8181807be08c201ef8234807be08ce01ef8545807be15ce01ef8585807be0bb201ef836d807be0b3601ef83d5807be163a01ef83d4807be090a01ef83c8807be059201ef84a9807be0b2201ef8274807be045601ef843b82a9a039f002700e7c1ff4039f057d00e7c20b4039f002900e7c0084039f00c500e7c036c039f018700e7c012c039f013500e7c15b4039f056900e7c1594039f056300e7c0be4039f084b00e7c12b4039f04ab00e7c12a4039f04af00e7c185c039f055f00e7c12e4039f04b500e7c00cc039f002b00e7c166c039f05a700e7c136c039f02a900e7c1194039f046700e7c1e94039f07ab00e7c07bc039f079100e7c073c057f022f015fc0b540cbd02a9801380aa60ffa02a982be80aa6105a02a9801480aa6004202a9806280aa601b602a980c380aa6009602a9809a80aa60ada02a982b480aa60aca02a982b180aa6095a02a9825580aa6095202a9825780aa60c2e02a9801980aa60b3602a9826d80aa60abe02a9801580aa60b4e02a9801b80aa6055202bf823980afe05f202bf82bf80afe109602bf805880afe125a02bf80bc80afe03be02bf821b80afe0d7602bf814e80afe0d5202bf818c80afe0d3e02bf83f580afe03de02bf83d580afe0e5a02bf838281e820553056d0154c15a4055305650154c158c055304730154c0be4055307fd0154c15fc0553084b0154c12b4055304ab0154c12a4055304af0154c185c0553055f0154c0cb40553078f0154c15d4055305d10154c1ddc055301f70154c1674055300330154c00dc0553002b0154c166c055305a50154c169c0553029d0154c0aa4057f06a9015fc078c057f02bf0221c2b4c088708230221c110c0a3b00b1028ec24b40a3b0179028ec070c0a3b048d028ec05140a3b01df028ec1aec0a3b0afb028ec1e9c0a3b019f036e4110e0626044383c78110e0bfa044382308110e08ca0443850b8110e0f4a044382c68110e03de0443815781bf203ef056900fbc159403ef056300fbc11cc03ef02f900fbc12b403ef04ab00fbc12a403ef04af00fbc185c03ef055f00fbc1e3c03ef050100fbc24b403ef046500fbc11a403ef046700fbc1e9403ef059b00fbc1eac03ef04b100fbc073c03ef051d00fbc256403ef01f70221c16940887003102d3404d608e60135817c804d60ffa013582bf804d61096013582be804d60f1e013582fe804d6095a01358255804d6095201358257804d60c2e013582b8804d615120135856e804d615c6013582ba804d60ba201358438804d60886013582b0804d6163e013582a0804d60b4a0135801d804d6006e01358018804d60b36013582ce804d60b4201358058804d6125a013580bc804d60296013580a2804d60a7601358449804d6026a0afa82d0c12c40b43047302d0c1e3c0b4305fd02d0c14540b4304af02d0c11840b43046502d0c27140b43058d02d0c0a6c0b4301d902d0c16840bab083902eac229c0741) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x59b002bc12c400af0963002bc131c00af08c1002bc13bc00af051f002bc135c00af04e9002bc18dc00af01d1002bc09cc0cc1004b83fe8012e0afa004b84168012e096e004b82598012e0f4e004b85538012e08da004b80eb8012e09ce004b84968012e0636062c8014c0f94005303630014c1ff40053078d0014c1ddc005305d10014c2a2c0053057d0014c15d4005305710014c15b4005305690014c1594005305630014c158400530b1f0014c11ac005300690014c036c0053082d0014c212c005304ad0014c12ac005304a90014c12bc005306170014c1e4c0053003b0014c00dc005300310014c166c0053096d0014c263c0053081b0014c2a5c005307a70014c11b4005309310014c27840053) (ReplayFast.packedGroup 2 0x9707fd0025c15fc0097029d0025c15b4009705690025c1594009705630025c12b4009704ab0025c12a4009704af0025c185c0097055f0025c0cbc009705150025c14440097050f0025c12e4009704b30025c012c00af04e1002bc206c00af05a7002bc00b400af))))
def a3 : List (Nat × Nat) := [(16,0x3f01f20f006002b8146041), (20,0x7f83f01800ae05182000f80790388184082021), (37,0x65c07f83e01e80f007083501800ae0518274122080038814008203e01c00c0056021), (109,0x1f80a303e01c40a204f), (154,0x3a0028c10007f03881b80a004f01f00c005e00e), (231,0x6a828c098048), (251,0x10007b03881b80d605001f00c005e00e), (256,0x3fc1f20e1067828c140091)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78f0062c17f4018b05770062c15cc018b056f0062c16c4018b03070062c11cc018b07fb0062c009c018b07fd0062c15f4018b082d0062c212c018b04b90062c12dc018b00250062c2b1c018b008d0062c021c018b03d90062c077c018b00c5007bc0b4c01ef0803007bc12ec01ef04cb007bc08dc01ef07c1007bc0eac01ef0327007bc04fc0b8d00c581ec80316095600c5825680316095e00c58254803160f1e00c582fe803160aee00c582b9803160ade00c582d8803160aca00c582b1803160ac200c584a68031606b200c583b6803160f4600c582b6803160ae200c582ba803160ffa00c585708031615c600c584a580316129200c58416803160af200c5828a80316097200c5825b80316096a00c58277803160b4600c5816b8031611d200c580968031615aa00c5825d8031609be00c5817a80316046600c581e08031605e200c58036803160d8a00c580b68015a0047004b0011c1e8c0047056d0011c15c4004705750011c1454004704af0011c1ff40047057f0011c25240047054d0011c0084004703e30011c252c004703070011c00a4004704730011c212c004700270011c1e3c004705fd0011c15e4004701e30011c2724004706450011c0bd4004702f10011c031400470ac90011c1864004709830011c07d40047036f0011c13bc004705a30011c07f4004701110011c0e24004709770011c00cc004704550011c008c01ef018f007bc1d5401ef05cb04494031605ea00c584a580316129200c583d1803160ada00c582b8803160aea00c582c780316004200c581f1803160f1e00c582fe803160aee00c582b9803160ade00c582d880316005200c583fd80316109600c58013803160a2a00c5825780316103600c580ef8031603fe00c581c48031609de00c582c98031603e200c5808e8031606de00c5855c80316034a096e8025c0c1c009707fd0025c15fc0097084b0025c15f4009700270025c1e3c009705fd0025c1454009704af0025c0244009700850025c012c018b0ae10062c03f4018b00f90062c0404018b056d0062c1e9c018b082b0062c2244018b01cf0062c2914018b01e30062c1744018b05a50062c1f34018b02110062c07d4018b09c90062c07fc09dd004b80428012e0122004b80138012e00d2004b81838012e0052004b82398012e0042004b83fd8012e0ffa004b82be8012e105a004b82bf8012e1096004b83c78012e0bfa004b82bb8012e0ae6004b82b78012e0ad6004b82b38012e0a2a004b82578012e009600c582b880316151200c5856e8031615c600c582ba803160a9a00c582e88031610e200c583bb803160fda00c582358031600ae00c580bc8031602f600c580cc80316036600c580568031605f200c58062803de05d600f7858f803de0ac200f782b1803de0b5200f782b2803de139200f78322803de0ad200f78565803de0b5600f780fa803de03fe04ee8062c129c018b046b0062c15c4018b05750062c1e3c018b05fd0062c1ff4018b0ab30062c2b8c018b04730062c031401ef0ab9007bc1b6c01ef0485007bc1e2401ef06f3007bc035401ef0afb007bc128401ef00f700c1c120c0307047d04bc40356026600d580c181822018b04a70062c15c4018b05750062c1744018b078f0062c17f4018b07fd0062c2acc018b0ae30062c052c018b01450062c224c018b058d0062c2bec018b09a70062c0354018b074f0062c2654018b029b0062c1694018b01830062c0c3c018b07890062c1fa4018b03130062c1de4018b04890062c121c01ed0057835d8015e0d72005780998015e028a0afa8025c0214009700910025c009c009700690025c00a4009704730025c0084009707fb0025c1ff40097057d0025c20b40097084b0025c12b4009704ab0025c12a4009704af0025c185c0097055f0025c15b4009707a70025c15a4009701df0025c1594009706b90025c158c009705a70025c05e400970a970025c206c0097059b0025c1674009704690025c00cc015900298010800a60ff600298013800a60ffa002982be800a6105a00298425800a6095600298256800a60952002983c9800a6095e002981b1800a607ca002983c6800a608620029806d800a600d2002983bb800a608d6002982e8800a60aea00298545800a60ae2002982b6800a60ad2002982b2800a60ac6002982b0800a6163e00298025800a6086a002980148015e00ae00c5804880316010a00c5852280316131e00c581ff80316103600c581cb8031608e200c582a28031602f200c5835d80316063200c5809f803160fd603be802bc143c00af07fd002bc1ddc00af05d1002bc1eec00af07b5002bc01a400af0513002bc144400af0547002bc030c00af0179002bc1adc00af06bb002bc1ae400af0133002bc126c0b31004b80348012e012601348014c1e34005307770014c1744005305750014c15c40053056d0014c15a4005305650014c158c005303e50014c12b4005304ab0014c12a4005304af0014c185c005307930014c00a4009703070025c02440097008b0025c02140097098f0025c1244009703ff0025c166c0097081b0025c00cc072d002981f2800a606c6002983fe800a60f1a002983bb800a60ba200298545800a60afa002982ba800a60ae2002982b6800a60ad2002982b2800a60ac6002982b0800a6163e00298010800a6086200298235800a6004e00298034800a601b6002983fd800a6105a00298425800a60052004b835b8012e1262004b80b98012e060a004b82388012e08de004b835c8012e12da004b81e98012e0636004b80eb81c9a005304af0014c12ac005304ad0014c12a4005307930014c009c005300210014c1fec005304310014c00a4009709930025c1ff40097078d0025c1ddc009705d10025c2c2c009705210025c143c009707bb0025c1ed4009705750025c15c40097046b0025c0f94009700690025c15f4009700db0025c20b40097084b0025c144c009705110025c012c00af0397002bc11c400af092d002bc02c400af049b002bc05e400af0599002bc04cc0d75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc58416803160f1e00c582fe803160a2600c5828780316096e00c58259803160f4600c581f1803160ada00c582b88031615c600c58570803160aea00c584f080316075600c5802580316060200c58036803160f7e00c581e0803160976077e8025c11ac009704730025c015c0097017900584008e0052002382398008e0042002384258008e0ffa002382be8008e004e002381968008e0f1e002382fe8008e0096002383d18008e1296002381f18008e0ada002382538008e0ae2002382ba8008e018a002381cf8008e004600f7817c803de042200f78107803de041a00f781ee803de06de00f781c4803de0eb200f7841e803de11f208928062c00a4018b00210062c012c018b03e30062c129c018b) (ReplayFast.packedGroup 2 0xf983fe803e6065a00f98034803e608e600f98235803e6016200f980bc803e614ae00f980d6803e6032a00f98061803e6094e00f98025803e6155600f98498803e60db200f9807b803e615f600f980a2803e6094606da807bc04cc01ef0493030440316005200c5823980316004200c583fd80316004e00c583fe803160afa))))
def a4 : List (Nat × Nat) := [(17,0x7f83f01e00c0057028c08203f), (20,0x3f01e00c0057028c0f8041), (37,0x6af060028c10007d03c81c40dc064028010407c030), (43,0x1abc2e00a304001f40f207103701900a0030), (98,0x7e03c01800ae051810407c02e), (106,0xbc02000fa079038819c0ae038), (123,0xbc02000fa079038819c070027), (124,0x1abc1800a304001f40f2071037010407c02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf982fe803e60aee00f982b9803e60ade00f982d8803e6004200f980bc803e6033200f980d9803e6016a00f984ca803e60b9600f98086803e606de00f983c4803e60ede00f981c4803e6006a00f9808e803e60dda00f9819f803e6157200f980ef80f62013307a3004cc15b401330571004cc15d40133078f004cc17f4013307fd004cc2b8c01330027004cc12ac013304ad004cc12a401330793004cc2584013301c9004cc11cc0133094b004cc008401330515004cc143c013304af004cc0c1c01330099007cc026c01f3009d007cc2a0401f3052f007cc129c01f30023007cc03e40227031d0089c29a40227017d0089c0f740227011300c1c293c0307019900c1c269c1125011380138044e0042011382558044e095a011382548044e0f26011384b08044e08e6011380e48044e060e0113804c8044e01360113804e8044e095e011385408044e0a5e011380118044e01f20113818e8044e0a2a011383c78044e0bfa011383fe8044e0f46011382b68044e15c6011382878044e14d2011380be8044e07ba011382bb8044e0ae6011382b78044e0b62011382b28044e0ac6011382b08044e0ae2011382ba8044e0226018384498060e0206018380a58060e023e018382998060e15720183818c8060e02660183809f8060e035e0183857d8060e0756018385388060e093a018385878060e0d9a0183800681e52022700270089c0084022704ab0089c12b4022704a90089c1e4c022709610089c11cc022701c90089c0c1c022700990089c026c0227009d0089c12bc02270a810089c14bc022700230089c03e40227031d0089c14540227078f0089c17f4022707fd0089c1e8c0227056d0089c2b8c0227050f0089c29a40227017d0089c0f74022704a70089c2524022705210089c04f4022709a70089c041c0227011300c1c065c0307099900c1c241403070a7100c1c0e24030709cf00c1c1dbc06dd017d828a805f6095e017d84a4805f60a9a017d8255805f6095a017d8254805f60f26017d84b0805f6094e017d83d1805f60ada017d83c7805f60bfa017d83fe805f605c6017d8325805f60c92017d8191805f6064e017d80b6805f612ba017d8449805f6018a017d8381805f6036a017d81b7805f60db6017d84e7805f6029a0a7080b6c0c9c02db051500b6c12bc02db054d00b6c1ff402db032f00b6c143c02db04a900b6c0c2c02db014b00b6c13a402db0ac500b6c0c3c0b8900f98010803e6060e00f98011803e6095600f98256803e6095200f983c9803e612c200f98257803e6013600f9804e803e6150200f98297803e6094e00f9804c803e60f4600f982b6803e60ae200f982ba803e60f1e00f982fe803e60ffa00f98571803e6004e00f980e4803e608e600f984a4803e6065e00f98287803e6096600f98014803e60ed200f9807c805b600ae016d807e805b607ba016d8171805b602da017d8185805f6111a017d82ed805f609d2017d819f805f60632017d809f805f612fe03aa80b6c1e8c02db056d00b6c252402db04ab00b6c12b402db04a900b6c1e4c02db096100b6c1ff402db032d00b6c1e3c02db05fd00b6c145402db04af00b6c257402db089300b6c1c0c02db08e500b6c0dbc02db014d00b6c273c14e100fd83c7803f60bfa00fd83fe803f6138a00fd80838224a01f304a7007cc11cc01f307a3007cc15b401f3078f007cc17f401f307fd007cc066401f300f9007ec0f7401fb09a7007ec2714112500f980d9803e6033200f9828a803e6095e00f984a4803e60a9a00f98253803e6039200f983fe803e6065e00f98287803e6095200f98171803e6018a00f98185803e6142200f98274803e6062600f98091803e615d200f9810a80e22018b07a30062c15b4018b09490062c1e3c018b05fd0062c12ac018b04ad0062c12a4018b07930062c1ff4018b05150062c12bc018b095d0062c224c018b07030062c172c06dd00298253800a60ae2002982ba800a60f1e002982fe800a60ffa00298571800a6039200298239800a6065e00298196800a60a2a00298289800a60a2200298257800a6066200298570800a60d360029802b800a602fa002980cc800a60366002981d3800a60c2200298171800a60c9200298325800a6064e00298191800a61586002983a78224a00470a2f0011c215410c500218013800860f1e002182fe800860aee002182b9800860ade002183fe800860afa00218416800860042002383fd8008e0052002380118031601f200c58062803f607ce00fd8183803f6144600fd8431803f6011e00fd83a2803f609760800807cc212c01f300f9007ec0c1c01fb0093007ec022c01fb0085007ec2bfc01fb0401007ec12ec100100f98034803e60ffa00f982be803e60a2600f98288803e60a1e00f9807c803f6127e00fd84a3803f6086600fd83f6803f601fa016d83da805b60eee016d82e8805b611c2016d8096805b6038a016d84dd805b61216016d83dc805b6113205988011c00a4004704730011c0084004707fb0011c009c004707fd0011c15f40047082d0011c15fc0047084b0011c0cbc004705150011c14440047050f0011c12bc0047002300b6c031402db006900b6c03e402db094500b6c0d8402db07ed00b6c153402db077700b6c174402db057500b6c15c402db056d00b6c03f402db012d00b6c05e402db017300b6c06cc02db054700b6c02c402db0b1b00b6c0be402db030300b6c118402db046500b6c11a402db03bd00b6c1e4402db05d900b6c1e9402db037f00b6c18e402db028100b6c0c4c02db098100b6c09f402db081d00b6c22ec0fb900fd83f6803f60eee00fd82e8803f608e600fd83fe803f60afa00fd825b803f6096600fd818d803f6029a00fd80a5803f607a200fd8448803f60f5e00fd80ed803f601fa016d8382805b60d0e016d811580ef201f30069007cc11cc01f307fd007cc15f401f3046b007cc02c401f30179007cc03e402db012d00b6c052c02db089100b6c04f40a79012d8196804b60a62012d847282242022301450088c128c0db5) (ReplayFast.packedGroup 3 0x11382b88044e0aea011382e88044e0b2a0113828a8044e07c2011382c08044e1292011381978044e095e0113818e8044e14d2011384148044e10a2011382a68044e1286011381718044e0d2e0113842b8044e113e011381428044e09f202968062c1ff4018b078f0062c17f4018b07a30062c15b4018b08930062c129c018b05710062c15d4018b0ae30062c0cb4018b05150062c143c018b09a70062c2654018b03dd0062c035c018b00570062c29a4018b08510062c0b8c018900f984a4803e6064a00f98290803e6095600f98256803e6095200f983c9803e612c200f98253803e608d600f9804c803e60f4600f982b6803e60ae200f982ba803e6004e00f980e4803e608e600f984a5803e60f1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10780be8041e0f1e010782fe8041e0aee010782b98041e0ade010782d88041e05f2010780898041e07ba0107801e8041e006e010780838060e067e018381c48060e0a02053280bec1ff402fb032d00bec239402fb06bb00bec053402fb010900bec0f0402fb05c1019f4044e0f1e011382fe8044e0ffa011383d18044e0ada011385718044e0a1e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc5825580316095a00c58254803160f2600c584ae8031608d600c5804c8031612c200c580e48031608e600c580108031601f200c580628044e032a0113805a8041e0392) (ReplayFast.packedGroup 0 0xc58013803160ffa00c583c7803160bfa00c583d1803160ada00c5844980316027a))))))
def a5 : List (Nat × Nat) := [(16,0x1f80f006002b8146041), (17,0x7f03f01820be057028c08203f), (20,0x65d07f83c01a80c105f02b814607d03c81c40dc04f02080e0060020), (76,0x3f01e00ae051810407e02e), (98,0xfc07802b8146079026010406002e), (126,0xcba0a303e81d00e206e0308144078030), (131,0x170066830415c0a303e81c40d004902080c005c021), (136,0xbe02000fa07403881ac07802b), (150,0x6ae0e285c010007103701b009e030), (182,0x4001fe0fc07d83841a80cf05181f40f20760388134078038)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f0033c12ac00cf04ad0033c12a400cf07930033c145400cf05130033c144400cf050f0033c12bc00cf02ab0033c019c018b02ed0062c00d4018b003d0062c219c018b07e10062c264c018b04210062c0e44018b040f0062c2344018b05810062c25cc018b07370062c206c018b05ff0062c0fa4018b02f10062c0edc018b03f90062c1e6c018b003f0062c26fc018b05d30062c05d41119006781558019e0042006780508019e0156006780138019e0f1e006782fe8019e0aee006782b98019e0ade006783fe8019e065e00678033803160f2a00c581a28031610ce00c583f080316069200c581a7803160ac200c580a58031611a200c5808f803160fc600c582b1803160c2a00c583b78031612e600c5839b80316103600c5845080316064200c5817880316068200c582ec80316035609be8033c0aac00cf00210033c135400cf00a10033c027400cf00a50033c02ac00cf02f90033c009c00cf00990033c01a400cf07fd0033c0cbc00cf032d0033c12ac00cf04ad0033c12a400cf07930033c1e3c00cf02fb0033c145400cf05130033c144400cf050f0033c12cc00cf04af0033c25f400cf0a850033c074400cf07710033c197c00cf07dd0033c0bc400cf02f70033c2a6400cf00c50033c00dc00cf09930033c169400cf03e90033c108400cf035d0033c0edc00cf040f0033c0f3400cf05d10033c00fc00cf05810033c17fc00cf00cf0033c052c00cf000f0033c1e6c00cf0a5d0033c174c00cf01710033c017c00cf0067007cc2a7401f3012d007cc25c401f306e9007cc10fc01f305b90371403160f1e00c582fe803160aee00c582b9803160ade00c582b5803160ace00c5825680316095600c5825480316095e00c5830b803160ffa00c5828a803160a2600c58288803160a1e00c581cb803160b3a00c581c2803160e7e00c581c780316072a00c581c8803160ac600c5801f803160bfe00c580a5803160b0200c58081803160aca00c582b4803160ada00c582b8803160aea00c582e8803160b2a00c582e9803160d7200c584e28031602ea00c5822e801da01330021004cc1ff40133032f004cc143c013304a9004cc2524013300f9004cc0264018b052f0062c2a0c018b00c50083c13a4020f01070089c0e240227011300bec0f7402fb003d00bec00ec02fb033f00bec0dbc02fb02ab03b84044e0952011382878044e1292011383fe8044e065e011382748044e0a2a011382578044e05ca011385048044e054a011381b78044e0072011380168044e067e011381cf8044e0c0e0a0a8083c12a4020f050f0083c2524020f07fd0083c0cbc020f04e90083c00cc020f00370083c0dbc020f0a0901ee40316004200c5807c80316013200c5829780316150600c5828a80316095e00c580628041e07120107801a8041e00560107801b8041e067e010781cf8041e154603dc8062c009c018b00210062c12ac018b04ad0062c12a4018b07930062c2584018b00f90062c0264018b052f0062c2a0c018b07fd0062c1e3c018b05fd0062c1e8c018b056d0062c0c2c018b08930062c0314020f01410083c041c022701710089c05bc022700a50089c15dc022705730089c15bc022705b10089c1594022705630089c1584022704730089c0d64022704e50089c044c02fb033f00bec25f402fb050100bec0f0402fb045700bec297402fb0a3300bec1b4402fb0003041a40316095600c5825680316095200c583c980316018a017d84ae805f602fa0187801a8061e0712018782728044a02fb03ab00bec145402fb04af00bec0cfc02fb07c500bec254c02fb036f00bec00ec02fb002d00bec0f7402fb039f00bec0b9413a90113817c8044e005e0113801c8044e073e011384e880dba018b03ab0062c0be4018b04d50062c2524018b07fd0062c0cbc018b050f0062c12d4018b04b30062c12a4018b030b0062c145c018b04e90062c1f2c018b0a850062c2aec018b027b0062c0754018b027f0062c219c018b026b0062c1bdc0fdd0099807c80266013200c583d1803160ada00c582b8803160aea00c583c7803160bfa00c583fe8031615c600c5801380316095600c5825680316095200c583c98031612c200c580e48031608e600c584a480316004200c58197803160a1e00c5825a80316096600c581928031608d600c5829080316018a011381858044e09d201138089805f602fa018781d58061e09a20187855d8061e0f8a018780828061e0306018781c48061e0ede018781b78061e00720187805a8061e14360187853d8061e0182018780d68061e02660187848c82bea0307000d00c1c07240307003500c1c048c14b5017d8089805f6004e017d8255805f6095a017d8254805f60f26017d84b0805f601f2017d8062805f60296017d80e4805f608e6017d80be8060e0712018380918060e001e0183855c8060e03520a5c80bec009c02fb04ab00bec12b402fb04a900bec1e4c02fb096100bec072402fb00f900bec11cc02fb00c500bec044c02fb014b00bec04fc02fb0b0300bec0cfc02fb07fd00bec0cb402fb046b00bec026402fb0af100bec0be402fb050f00bec252402fb032f00bec0c2c02fb04e900bec0c9402fb052100bec129c02fb07a300bec15b402fb057100bec15d402fb078f00bec17f402fb0ae300bec008402fb051500bec12bc02fb076f00bec0dbc02fb003b00bec00b402fb03dd00bec0e7c02fb02a100bec181c02fb076700bec097c02fb02e300bec2bf402fb085100bec215402fb05c700bec067c07b1011382898044e0a1e0113807c8044e018a011381858044e0c62011384a48044e064a011382908044e08d60113804c8044e0f1e011382fe8044e0aee011382b98044e0ade011382d88044e0aca011382b18044e0ac2011382558044e095a011382548044e0f26011384b08044e0042011380138044e0ffa011381968044e14e2011381e08044e15e2011382718044e12fa011383938044e0f2a011382f98044e0072011383b780dba01f30021007cc009c01f3006d007cc01bc14e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x107807c8041e0a2a010782898041e095e010782558041e05be010784688041e048e010782a78041e153e010782778041e0e1e010780fe8149a01f3081b04304033e0f0600cf81b38033e007603908062c1e0c018b078f0062c17f4018b05770062c15cc018b056f0062c15ac018b05670062c1ff4018b032f0062c143c018b04a90062c13a4018b085b0062c146c018b003b0062c139412c9006780108019e09aa0067817c8019e0ffa006781978019e0a1e006782548019e00ce00c582748031610b600c582fd803160a3600c582788031609ea00c5801e80316006e00c583268031604c600c58272803160c9e00c583ef8154a00cf00210033c02ac00cf00270033c026400cf00690033c1ff400cf) (ReplayFast.packedGroup 2 0xc3c1e3c030f05fd00c3c1ff4030f057100c3c2b8c030f089300c3c15d4030f05d100c3c2144030f077700c3c1694030f078d00c3c00ec030f014b00c3c0dac030f036d00c3c23ac06e1017d82b4805f60f4a017d83d6805f613d607aa8089c1e3c022705fd0089c15dc022705730089c16ac022703f70089c28dc1249))))
def a6 : List (Nat × Nat) := [(51,0x1f80f907803801980ae0518264082021), (76,0x1f80f0057028c08202e), (98,0xe006603201820b80518260082021), (103,0x1c00a304e0260082021), (124,0x1f80c105d828c13e09d), (131,0x1fe0fc07c83501820a3050027c13a098), (137,0x3301740b605702a014608003881b80d003e01d00c005e00e), (190,0x18d016c0ae05602a00d003b01c00c005e00e), (193,0x7d038813408203e01800b403a011), (195,0x19741fc0fc07002d81580a805182600e204802080ec05e021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b30089c0754022702630089c097c022702670089c09ac022702e30089c2154022704c70089c217c02270abb0089c0bbc0227011300ebc061c03af0b0100ebc2bf403af003f00ebc056c03af003900ebc0e0403af036b00ebc0db403af09dd01b94044e0a22011380338044e0042011380ea8044e05c60113838f8044e0ffa011381978044e04ce0113825a8044e0966011382548044e0a1e011382748044e04d60113855d8044e10be011382908044e04c6011383ff8044e0972011382638044e04be0113842a8044e0612011382978044e013a011380528044e01560113817c8044e004e0113804c8044e00d20113828a8044e095e011382558044e1282011380eb8044e0a32011381058044e115a0113832c8044e0caa011381758044e04ea0113834c8044e0e46011380f18044e15220113857e8044e153601138089807be027e01ef81df807be102a01ef81da807be075e01ef82f380eb20227078f0089c17f4022707fd0089c0bec0227011300f7c05f403df056d00f7c15c403df0ab300f7c15d403df059f00f7c22a403df086f00f7c21c403df0ae102e44075e05f201d780348075e0f1e01d782fe8075e0aee01d782b98075e0ade01d782b58075e0ffa01d781978075e095a01d782558075e095201d782578075e0c2e01d781518075e04fe01d785318075e0e1e01d7832a8075e05d601d781028075e0a4e01d780d28075e0b5a01d7809f82aa203ab006700eac148403ab04a900eac143c03ab07fd00eac0cbc03ab04e900eac0be403ab002100eac12e403ab04b300eac12b403ab0ae900eac075403af078700ebc09fc03af027700ebc0ac403af070d00ebc203c03af05ef00ebc25f403af05e300ebc195403af026500ebc0984098d01d583fe80756065e01d58254807560a1e01d582748075605f201d585748075600ce01d5829080756004201d5829780756014201d5805280756015601d5801380756013201d58034807560a2a01d5825a80756096601d5825780756095a01d5825580756141a01d5850580756101e01d5835180756030e01d5807c8075603aa01d7843e8075e04b601d7812c8075e10be01d7855d8075e160201d7801f8075e007201d781c08075e06d601d781bb8075e06da01d780a68075e027e0b0280eac008403ab080f00eac061c03ab00f900eac139403ab006700eac14bc03ab051300eac143c03ab063100eac028403ab00a500eac02ac03ab002700eac026403ab006900eac12e403ab04b700eac12cc03ab020900eac081c03ab062d00eac131c03ab04d100eac2c0403ab003f00eac00e403ab038100eac0dac03ab037700eac0db403ab014d00eac04fc1605003f819d800fe069e003f819e800fe0682003f809f800fe007e091080d5c144c0357024700d5c206c0357071103244061e0f1e018782fe8061e0aee018782b98061e0ade018782b58061e0ace018785778061e0956018782568061e0952018783c98061e06720187801c825a200cf00210033c027400cf00ab0033c0be400cf00990033c009c00cf07fd0033c0cbc00cf05150033c143c00cf04af0033c12a400cf04d50033c019c030f02e500c3c061c0357019700d5c13a403570a0900d5c0a94035701ab00eac194403ab0a0b00eac09e403ab086700eac203c03ab067f00eac0b3c141d01ab8152806ae061201ab817c806ae004201ab8172806ae062e01ab80cb806ae11ba01ab826a806ae014201ab8013806ae013201ab8034806ae0f1e01ab82fe806ae0aee01ab82b9806ae0ade01ab82b5806ae0ffa01ab8197806ae095a01ab8255806ae095201ab8257806ae0c2e01ab828a806ae0c2201ab8303806ae10ce01ab8346806ae12fa01ab84a0806ae156201ab8282806ae09de01ab827f806ae0cfe01ab818c806ae050201ab832e806ae0cb601ab812d806ae05d201ab842a806ae034a01ab82b2806ae0f9201ab82d7806ae0ad201ab82d9806ae13c601ab8027816aa034b055f00d2c158c034b05a700d2c00b40b35019781728065e09aa0197817c8065e095a019782558065e0952019782578065e0c2e019782af8065e0ffa019781978065e0f1e019782fe8065e0a22019782758065e0a36019782798065e09e2019785448065e10fe019782728065e0cca019782b68065e0e42019782b48065e0582019782b28065e0b4e019782b18065e0056059c80c3c0b94030f04d500c3c1ff4030f032f00c3c0cb4030f078f00c3c17f4030f08d100c3c2194030f086700c3c25f4030f00c500c3c09bc030f04f300c3c13c4030f0a8900c3c2c2c030f062300c3c20fc030f066300c3c1994030f056d00c3c1744030f031900c3c0c34030f031500c3c15a4030f077700c3c1eb4030f082300c3c0534030f015b00c3c1834030f019f03d34031611a200c5843380316018a018781728061e0ffa018781978061e0a1e018782548061e09d2018781528061e1416018785588061e0a0a06708062c1ff4018b06190062c0b94018b04d50062c0c94018b032f0062c1454018b050f0062c12bc018b04a90062c1394018b09510062c13a4018b02a50062c282c018b0ab10062c14ac1159006780108019e09aa0067804e8019e01560067817c8019e0132006780138019e0ffa006781978019e065a006782558019e095a006782548019e0f26006782598019e095e00678033803160fde00c583f98031612fa00c580628061e0612018781378061e150a018780678061e01f2018780838061e031e018780c38065e0c32019781208065e1006019781918065e032e01a584c980696081e01a581e680696076e01a58212806960ea601a582ff806960fb201a580de8241a032f006900cbc00ec032f038100cbc0ddc032f083300cbc040c032f015b04914063e07f2018f801d80dca030f04ad00c3c12ac030f04a900c3c12bc030f061700c3c1e4c030f07fd00c3c061c031f056d00c7c15a4031f0a3700c7c1594031f07ad00c7c1eac031f056300c7c166c031f003b00c7c264c031f040f00c7c1094031f091500c7c17fc0fb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1ef8274807be054e01ef8269807be0a5e01ef8289807be0c6201ef8052807be05f201ef804c807be004e01ef828a807be0a2201ef825b807be096a01ef8259807be095e01ef8256807be095601ef8574807be0be201ef8503807be0eba01ef8338807be0be601ef83eb807be0d3601ef8351807be04f601ef813c807be09da01ef8284807be0a0e01ef854c807be0c9a01ef8345807be0e3a01ef8320807be098201ef8177807be0cee01ef811e807be0c5a01ef80eb807be007e01ef801a807be073201ef81cb807be070e01ef81c2807be071601ef80ad8277203af078f00ebc17f403af057700ebc15cc03af056f00ebc15ac03af056700ebc12b403af04ab00ebc12a403af04af00ebc185c03af061500ebc00d40e7d011380338044e0a42011382548044e0a1e011383fe8044e065e011382748044e05f2011380108044e0a2a011382578044e022601d782648075e03aa01d785748075e03ae01ef812b807be048201ef83ff807be030e01ef84a081d9a03af07fd00ebc186403af02f900ebc145403af04b900ebc12d403af04af00ebc200c03af023300ebc1d1403af02d300ebc14a403af04ef00ebc22b403af050900ebc141c03af080f00ebc190403af0525032440756099201d583fe807560c3201d5812f8075605c607448089c019c022705210089c12a40227050f0089c1ff40227032f0089c13a4022700210089c14bc022700a50089c009c022700990089c01a4022704b90089c12d40227) (ReplayFast.packedGroup 1 0x7be004201ef8033807be0a4201ef8089807be0ede01ef8254807be0a1e01ef83fe807be065e))))
def a7 : List (Nat × Nat) := [(31,0x7e02e81580a805182400f207101c00dc05e010), (51,0x7e03e41e00cc057028c082021), (98,0xfc07c83841a80cc06082dc1460a0), (137,0x3f01e00e106f03501980ae0518260082021), (195,0x14609e04c0240082021), (199,0x3801740a304c0104074021), (203,0x7c83841aa0c105b028c082021), (210,0xba057f04f0260082021), (213,0x2000ff07e03b81bc0da060828c13e09d), (234,0x4041f00e106082dc146041), (235,0x2d814609c048010406c021), (247,0x4001f80f007083781a80cc057028c082021)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10383fe8040e065e010381968040e003a010381388040e0142010380558040e05f2010380138040e0132010380348040e0f1e010382fe8040e0aee010382b98040e0ade010382b58040e095a010382558040e0952010382578040e0c2e010382af8040e0f260103828a8040e0a1e010382728040e0ede010382588040e0642010383858040e13a2010380818044e0062011383ed8044e131e011382d38044e12fa011380ec8044e143e011382b28044e0b5e0113834a8044e10ea011384538044e0b66011380a68044e0626011381438044e0c9a011382ec8044e0e6a011381738044e034e01138450822920207001d0081c0be4020700210081c13940207050f0081c1ff40207032f0081c0cb4020702710081c1dbc0207070b0081c2744020703210081c12c40207053f0081c0284020700ab0081c009c020700990081c01a4020704ab0081c12b4020704a90081c1e4c020705150081c144c020705110081c12bc020700670081c1f84020704210081c10140207097d0081c0764020705810081c0324020703cd0081c1a540207079b0081c0c4c020705d30081c264c0207014d0081c1764020701b304724019e0a1e006783fe8019e065e006781968019e04e2006783b78019e0e16006782588019e09ca0067828a8019e095e006784608019e139a006783088219a003b0021000ec1ff4003b032f000ec143c003b0067000ec0074020704d30081c040c022704e50089c1dbc0227051b03854040e0042010380338040e0a5e010380138040e02260103800e8040e029e010381038040e027e010380558040e0132010380348040e0956010382568040e0952010383c98040e0ffa0103828a8040e0a26010382888040e0a1e010382578040e0206011f84c98047e0842011f83ba8047e081e011f81c88047e0b02011f82ff8047e0296011f80918047e0f36011f85088047e0ba6011f80d981af2020700210081c019c0207052f0081c009c020701130081c00740207014f0081c081c0207013f0081c02ac020700370081c1f8c020703970081c0e3c0207097d0081c129c02070103008fc047c041303870104c2664041301b305084081e0f1e020782fe8081e0aee020782b98081e0ade020782b58081e0ffa020781978081e065a020782568081e0956020782548081e095e0207830b8081e108a020782d68081e076e020781378081e0ac60207801b8081e0a42020783b781672029f04d300a7c1ff4029f032f00a7c1efc029f026100a7c08b4029f051b00a7c1484029f076f00a7c1f8c029f039100a7c00d40691001d8089800760042001d8033800760a5e001d805080076014a001d805580076004e001d804c8007600d2001d83fe80076065e001d8287800760952001d83f7800760fe6001d80678007612fa001d807c80076031e001d80a78007609d2001d81848007603de001d800e8081e040a020782688081e045a07be8102c0edc040b003b01b5407be084601ef801d80e02003b078f000ec17f4003b04ad000ec12ac003b04a9000ec12bc003b0617000ec1ff4003b0515000ec144c003b0511000ec143c003b04a7000ec007403df056d00f7c15c403df0ae300f7c224c03df057500f7c174403df086f00f7c169403df059500f7c160403df05d304e240076027e001d82b480076113a001d82b2800760f5a001d8519800760ac6001d822b8007600be001d80c9800760b36001d836880076003a0abe80a7c1fcc029f00cf00a7c03e4029f018f00a7c1394029f07fd00a7c0cbc029f032d00a7c1e3c029f05fd00a7c09bc029f0a8900a7c146c029f083f00a7c216c029f056d00a7c1324029f04d100a7c00ec029f07a500a7c2114029f036d00a7c04fc1201011380108044e00ce011382978044e0142011380558044e05f2011380138044e0132011380348044e0ffa011381978044e065a011383c78044e0bfa011382568044e0956011382548044e095e0113830b8044e0a22011382878044e0226014f81378053e09e6014f82788053e1512014f85858053e107e014f831c8053e0ada014f82e88053e094e014f82b48053e0eee014f82b28053e0ac6014f82b08053e029e01ef80d2807be0b3601ef8310807be10c201ef801c807be006601ef8411807be0f4e01ef83ca807be0b3a01ef80ad807be033e01ef8587807be0a0201ef82e3807be027e084480a7c1ff4029f078f00a7c17f4029f0a8900a7c15b4029f056900a7c0cbc029f04f700a7c13c4029f04f300a7c0cb4029f026f00a7c14bc029f04d300a7c1934029f051b00a7c0b9c029f04e300a7c0984029f026300a7c1eb4029f07bf00a7c198c029f084500a7c0c34029f013f046d4044e00ce0113817c8044e0042011383fe8044e065e0113828a8044e0a1e011382578044e095a011382558044e0952011382748044e0a42011380898053e0c1e014f83038053e0d1a014f80a7807be0ede01ef83eb807be128201ef80e8817ba029f04ab00a7c12bc029f051500a7c044c029f060700a7c12b4029f060f00a7c1a34029f04a900a7c143c029f07fd00a7c0cbc029f04e900a7c0c24029f002100a7c019c029f052f00a7c0284029f00a500a7c02ac029f02f900a7c009c029f009900a7c01a4029f078f00a7c17f4029f057700a7c15cc029f056f00a7c15ac029f061700a7c0694029f018700a7c1594029f097d00a7c2504029f056900a7c16bc029f06e700a7c15b4029f05ad00a7c15c4029f089300a7c04fc029f0a7700a7c176c029f014f049d4044e00ce011382908044e0952011382878044e0ffa011381978044e09d2011380108044e0a5e0113817c8044e096a011382598044e095a01138089807be05e601ef8269807be0ede01ef80f78081604d6020580ea8081610be0205855d808160c56020581028081e1282020780e881952040b00210102c097c040b02e30102c2154040b026b0102c217c040b009d0102c0294040b00990102c009c040b07d70102c075c040b0afd0102c00fc040b015b0102c00d4040b03970102c2a840715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x378254800de095e0037830b800de0a2a00378289800de0a2200378287800de062e0037801b8047e0fc6011f83ee8047e0f66011f81cb8047e0b3a011f81ca8047e06a6011f81c68047e12fa011f85528047e1532011f82b18047e0b02011f80648047e0196011f80638047e070e011f839f8047e0aca011f80a68047e0ad2011f82b68047e0ae2011f82ba8047e0ba2011f82ca8047e0ba6011f84728047e02e6011f849e8047e163e011f82cf8047e0a6a011f814d8047e0226011f823a8047e0622011f82d18047e03e206fc8089c1ff40227032f0089c0cb4022702710089c163c0227053f0089c1e3c022705110089c12ac022707850089c164c022705570089c0a0c0529010380108040e09a6) (ReplayFast.packedGroup 2 0xde0206003783fe800de065e00378196800de003a00378138800de0a7e00378185800de00420037804e800de01560037817c800de004e0037804c800de00d2003783c7800de0bfa003782bb800de0ae6003782b7800de0ad6003782b3800de0af200378256800de0956))))
def a8 : List (Nat × Nat) := [(14,0x3f01e00cc057028c082021), (27,0x7e03c015c0a304c8184082021), (51,0x7e038419a0c10518274132060), (129,0x7e03c015c0a304e8264082021), (137,0xd5e0de068033c19a0a304701680a804e), (247,0x3f01c00a304c01f0082021), (258,0x3801500a304c0104050021)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae30086c224c021b05750086c1744021b086f0086c1ddc021b05950086c1604021b078d0086c174c021b014d0086c2394021b01c50086c0664021b01730086c043403f3026700fcc09ac03f302e500fcc047c03f307bf00fcc07640bc1017382b8805ce0f1e017382fe805ce05760173815c805ce03f6059e808fc098c023f0267008fc0b94023f052103ff404360a2a010d8257804361236010d8328804360a5e010d818782652020705150081c12bc020707fd0081c0cbc0207032d0081c09c4020704ef0081c14fc0207030b0081c14440207050f0081c12ac020704a90081c2a94020706070081c2a8c020706390081c2c3c02070b0d0081c180c020706fd0081c235c020704fd0081c09ac11e9003783fe800de065e00378196800de003a00378138800de0a7e00378185800de05f200378010800de095600378256800de0952003783c9800de0a2a00378257800de02060037801b80436021a011f82118047e072e011f801a8047e0056011f81a78047e131e011f84a08047e154a011f83038047e04e6011f83a38047e03f2011f84308047e04be011f838c81902021b00370086c040c021b07fd0086c0cbc021b032d0086c0074021b02710086c14fc021b00210086c0294021b00ab0086c0be4021b00270086c0264021b00690086c12b4021b04ab0086c12a4021b04af0086c185c021b078f0086c1454021b05130086c1444021b050f0086c047c021b07d70086c09d4021b06070086c05cc021b09cd0086c0c44021b052f0086c08f4021b00350086c1674021b03950086c0e34021b05630086c1604021b00c90086c031c021b01090086c1594021b05690086c15b4021b05710086c15d4021b05d10086c1e24021b05950086c043404ef05d3013bc265404ef0199002b408f60622023d83fe808f60a7e023d8034808f6065e023d8196808f60f1e023d82fe808f60a2a023d8289808f60a22023d8287808f6105e023d81a6808f60686023d83ca808f60b02023d8063808f6027a023d82b0808f60ac6023d82b2808f60ad2023d82b6808f60ae2023d82ba808f60ba2023d83c4808f60b2a023d8086808f60ba6023d84ca808f60332023d802b808f60a7a023d8186808f6047a059e813ac0e4404eb003501a4405ce0a2a01738257805ce0ffa01738197805ce065a01738138805ce09de017380f8805ce09a60173829f805ce095601738254805ce0c0e0173828f805ce139a0173847a805ce0e8601738135805ce0f7e063e808fc00dc023f0103008fc1ff4023f032f008fc0cb4023f001d008fc09c4023f053f008fc0084023f009d008fc02ac023f02f9008fc0264023f0027008fc144c023f04ad008fc25f4023f011f00b9c1f7402e7094100b9c085402e7024900b9c05cc04eb0713013ac09cc04eb0715013ac081c04eb0a49013ac0ea404eb002b01cc409ce0ffa02738197809ce065a02738138809ce05c6070080b9c1ff402e7001d00b9c14fc02e7010300b9c009c02e7002100b9c026402e702f900b9c02ac02e7009d00b9c00dc02e7097d00b9c047c02e7024900b9c085402e7032f00b9c0cb402e7027100b9c1f7402e7094100b9c144c02e7050f00b9c18a402e704ad00b9c12ac02e7023d00b9c05cc04e7068d0139c07e404e7050d0139c1c94040d0249825580926095a02498254809260f26024982578092613160249801580e32047b04ed011ec1ff4047b032f011ec0cb4047b0271011ec14fc047b0515011ec144c047b0511011ec12bc047b0331011ec183c047b0703011ec0a0c047b02e3011ec1a3c14d5022b8287808ae0f6a022b8288808ae0956022b83fe808ae0a7e022b8276808ae0aae022b828a808ae063a022b8534808ae105a022b80ad808ae0f9e022b82e78208a02e7050f00b9c1ff402e7032f00b9c0cb402e700c900b9c1ed402e7051100b9c12ac02e7053f00b9c13b402e7055700b9c09c402e7094100b9c145402e70a4900b9c05cc0457031d0115c29a40457082d0115c1f3c045705cf0411405ce009e01738157805ce029a017383fe805ce065e01738196805ce04e2017384a0805ce00d201738472805ce0412017380b9808ae05d2022b835b808ae0d0a022b8175808ae0a1601f8810ac0e74042b002b01c340826029a020980278082611ca020980b88199a040f014f0103c0e2c040f002b01d14053e0972014f825b8053e09ba0234808fc1ff4023f032f008fc0cb4023f0271008fc14fc023f030b008fc01a4023f078f008fc2a64023f0aa5008fc047c029f014f0103c2504040f029b0103c1694040f04210103c0d74040f04050103c0f34040f03e90103c1064040f05d10103c0324040f00cb0103c0534040f082d0103c04b4040f05750103c05cc040f05710103c24f4040f056d0103c2c7c040f05690103c1584040f056502b14053e0616014f83fe8053e0a7e014f85528053e065e014f81968053e04e2014f828a8053e095e014f80a78081e080a02078303807e2029f030b00a7c1ff4029f053f00a7c2a94029f0a9900a7c0cbc029f032d00a7c09c4029f006900a7c053c040f01f90103c0f34040f014d0103407e609a601f983fe807e6065e01f98196807e604e201f9825c807e6096601f984e6807e60df201f98157807e60a4201f98131807e604d601f98329807e6098e01f980fc8235a040f07fd0103c0cb4040f032f0103c032c040f00c90103c1444040f04ab0103c14fc040f04ed0103c155c040f078f0103c1454040f05130103c143c040f05a50103c1084040f035d0103c0fa4040f079b0103c1744040f05810103c174c040f05750103c2394040f05710103c05cc040f056d0103c24f4040f05690103c1594040f05630103c1584040f0b1f0103c1064040f0283014a4053e0ffa014f81968053e0a2a014f82578053e0c0e014f81618053e079a014f82128053e10c2014f852480fe2023f07fd008fc0cb4023f0515008fc12bc023f04ef008fc07c4023f06fd008fc181c023f02c5008fc1014023f03cd008fc1094023f0861008fc292407f1) (ReplayFast.packedGroup 3 0x7f8186801fe0536007f83df801fe0872007f8083801fe0632007f803f805de0f7a0177835d805de14b20850803fc071400ff0177003fc07e400ff056d003fc2a9c00ff07a5003fc116400fd01f983c7807e60bfa01f982b8807e603f6059e8086c1454021b04af0086c1ff4021b032f0086c0cb4021b001d0086c09c4021b04ef0086c0084021b097d0086c00dc021b053f0086c0c2c021b009d0086c0294021b00ab0086c0be4021b00270086c0264021b00690086c1e3c021b05fd0086c15dc021b05730086c15bc021b056b0086c12b4021b04ab0086c12a4021b06170086c144c021b05110086c143c021b09410086c040c021b01a50086c1594021b05af0086c15a4021b056d0086c15c4021b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f80ec801fe0616007f83fe801fe0a7e007f8552801fe03de007f828a801fe095e007f8197801fe065a007f8138801fe09de007f84be801fe0142007f804e801fe0156007f817c801fe004e007f804c801fe00d2007f8255801fe0952007f812f801fe04ce007f8135801fe0c82007f8322801fe0cae007f832c801fe05ea007f80fa801fe0c06) (ReplayFast.packedGroup 0 0x7f8086801fe006e007f8010801fe0fe6007f8067801fe01f2007f80c7801fe003a))))
def a9 : List (Nat × Nat) := [(27,0x3f01e00ae0518264082021), (63,0x2020fc07803781b40ae0518244082021), (129,0x3c01c20da06683041460a004f8260122041), (134,0xfc07803841b40ae0518244082021), (143,0x10107e03841a80c10518270130041), (167,0x1f40c105d828c13403a), (185,0x65d0bf03841be0d705182000fa03e), (252,0x32e85f81fc0ce05182000fa03e), (259,0xfa060828c13c09c04d0104074021), (260,0x2000fa071037012408a03b01800bc05a00c), (266,0x2b014609e04e0104058021), (277,0xdb068033415c0a303881bc0c802f), (292,0x32014609e04e0120082021), (313,0x7f83841a00cd060828c140099), (314,0x38014609c0480180082021)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177842f805de0f7e01778580805de00fe01778509805de017e017780bc805de032a0177808f805de067a0177819d805de027e0974808fc0294023f0369008fc0e0c023f036b008fc004413d100a58253802960b9600a580528047e027e011f84d98047e11da03d48052c12ac014b04ad0052c12a4014b07930052c2054014b095b0052c056c1119007f81c0801fe069e007f81e9801fe077e007f823782c12006f0021001bc12bc006f0027001bc0264006f0069001bc0074006f0a81001bc14bc006f046b001bc1fec006f07fd001bc144c006f0511001bc143c006f04ad001bc12ac006f04a9001bc00dc00ff0363003fc1e3400ff0381003fc0ffc00ff0435003fc0d3c00ff0a21003fc1ddc00ff046d003fc056c00ff00b5003fc174400ff00b7003fc030c00ff0179003fc15d400ff07bb003fc2a2c00ff0571003fc1ed400ff056d003fc15a400ff0565003fc158c00ff0561003fc29fc00ff0a19003fc23fc00ff0809003fc166400ff013302ed400de004200378257800de004e0037804c800de00d20037800e800de150200378297800de08d6003783fd800de0ffa00378287800de006e007f829f801fe00fe00a580528047e023e017781a8805de082e01778411805de0802017782ff805de020a01778042805de0f6a017783e7829ea023f014d008fc129c023f0473008fc11ac023f0069008fc1ff4023f032d008fc024c023f00b5008fc05e4023f01ad008fc1d24023f09a9008fc2ae4023f00e301fb4029608e600a58034802960ffa00a581968029607aa00a581e280296079200a580ad80296012600a58526802d200ff04af003fc009c00ff0099003fc01a400ff0021003fc007400ff0a81003fc1ff400ff032d003fc0cbc00ff0037003fc09bc00ff0521003fc144c00ff050f003fc14fc00ff0631003fc14bc00ff04a7003fc11cc00ff046b003fc1fec00ff0515003fc12e400ff04b3003fc12b400ff04ab003fc12a400ff04e3003fc29bc00ff085f003fc1c9c00ff0635003fc096c00ff0265003fc09a400ff05f3003fc008c00ff04c7003fc02d400ff020b003fc065400ff01ad003fc070c00ff0ae9003fc183c00ff01f9003fc15b400ff07a7003fc15a400ff07ab003fc1df400ff0af1003fc2afc00ff0417003fc0c3c140900378257800de004e0037804c800de00d200378010800de003a00378540800de0ff600378297800de0ffa00378197800de0a1e0037825b800de096600378254800de006e007f803f8029609c600a5842f8029604ca00a58134802960a3600a58274802960a4200a583ff80296056a00a580ee802960bee00a58144818b200ff03d5003fc0f1c00ff036d003fc0cf400ff015b003fc042411f900378034800de029a0037801b801fe0682007f81fa801fe13b60372801bc0534006f04a7001bc11cc006f046b001bc01a4006f0085001bc05dc006f00b5001bc0654006f01ad001bc1d94006f09a9020640076004e001d804c8007600d2001d8010800760ffa001d819780076065a001d828a800760a26001d828880076096e001d825980076095e001d8256800760956001d817c800760156001d805280076003a0037829f800de04e20037801b801fe00fe011f84078047e0fde011f80c38047e09ca011f815a8047e01f2011f83038047e023e022b8277808ae04560241847a809060d2e024182a88090609fa0241814480906128602418145809060a5e0241834d809060d4602418316809060d2a024180d5809060c8a0241825e809060482027783e1809de16020277801f809de0072027781c0809de06e6027780bb80db2045700210115c00dc0457007f0115c061c0457080f0115c03e4045707ef0115c1ff40457001d0115c14fc045700a50115c02ac045700270115c0264045700690115c099c0457026b0115c0b94045702e30115c07540457085f0115c1efc0457052f0115c2c040457003f0115c00e4045703810115c0dcc0457017701b64047e0ffa011f81978047e065a011f81388047e095e011f828a8047e0c0e011f807c8047e056a011f82728047e0a26011f80fe8047e0dde011f82f68047e0cf6011f81458047e0e36011f817181a5a00ff0037003fc1ff400ff032f003fc0cb400ff001d003fc09c400ff053f003fc0c2c00ff0021003fc027400ff00ab003fc0be400ff0027003fc026400ff0069003fc1e3c00ff05fd003fc15dc00ff0573003fc15bc00ff056b003fc12b400ff04ab003fc12a400ff04af003fc185c00ff0511003fc143c00ff097d003fc01fc023f010d008fc1fcc023f01a5008fc2504023f0565008fc16bc023f0569008fc15b4023f0571008fc2b8c023f0893008fc15d4023f022b008fc1744023f0777008fc1e34023f014d008fc2394023f01c5008fc091c023f02e5008fc047c04ef063905864091e055e024783fe8091e065e024781968091e04e2024783978091e0a460247815b807e2021b07fd0086c0cbc021b032d0086c09c4021b02f90086c1454021b04af0086c08f4021b00cf0086c181c0219023d8159808f603fa07328086c13b4021b07fd0086c0cbc021b032d0086c09c4021b053f0086c1454021b04af0086c2504021b02af0086c2a8c021b06750329401fe0042007f84be801fe006e007f83fe801fe065e007f8196801fe003a007f8138801fe0a7e007f8055801fe0132007f8013801fe0a2a007f8257801fe021a007f83f9801fe019e007f80f7801fe01f2007f80c7801fe0142007f811e801fe0a9e007f801b801fe021a007f83f9801fe0042007f8013801fe0132007f8055801fe0ffa007f800e801fe0a7e007f80f7801fe019e007f807c801fe031e007f84be801fe0142007f811e801fe048e007f8289801fe0e22007f8185801fe154a007f828a801fe095e007f8197801fe065a007f8138801fe09de007f817c801fe00fe02778322809de0a060646811ec1ff4047b032d011ec05dc047b003b011ec1014047b0a490212405de0ffa01778196805de06ea0177852480e0a014303cd0050c00ec06d9) (ReplayFast.packedGroup 3 0x1770105c0d0c041708930105c16bc0417053f0105c2bc4041704e30105c217c041706310105c2a4c041702690105c1c9c0417070d0105c082c15d101dd8268807760a2a01dd8257807760ffa01dd83c7807760bfa01dd8544807760c2201dd82b8807760a5e01dd8235807760f7e01dd83e18077604b601dd81308077604d201dd8014807760ffe01dd840b8167a02ef014d00bbc129c02ef07fd00bbc0cb402ef078f00bbc17f402ef013f00bbc273c02ef06bd00bbc224c02ef017100bbc06cc02ef084f0532400de095e00378013800de013200378034800de00420037800e800de1502003783fd800de0a5e0037801b805de09ba01778430805de10ca01778400805de144a0177812d805de04b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56f00bbc15ac02ef07fd00bbc0cbc02ef032d00bbc145402ef051300bbc144402ef050f00bbc12cc02ef04a900bbc20bc02ef034d00bbc0cd402ef079500bbc160402ef056100bbc158c02ef056500bbc15a402ef056d00bbc15c402ef0a8900bbc15d402ef052100bbc184402ef05d100bbc165402ef05d300bbc077402ef033b00bbc273c02ef) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x47300bbc00dc02ef002100bbc12bc02ef002700bbc026402ef006900bbc007402ef0a8100bbc14bc02ef046b00bbc1fec02ef078f00bbc17f402ef057700bbc15cc02ef) (ReplayFast.packedGroup 0 0x2ef))))))
def a10 : List (Nat × Nat) := [(14,0x1f80f0057028c082021), (27,0x2000fe07e03c01c20ae0518260120041), (63,0x3f01580a8051826012008003e010406e02f), (80,0x3801580a304c0104058021), (82,0xbc05c02500fe05602a014608003e81e40e203701800bc032011), (134,0xdb066830414609f04c0244082021), (143,0x5e02e012807f02b81580a8051827813008003e81e40e203e01b80c005e011), (187,0x4001f80f007082b814609804801f4082010), (286,0x1b60cd060827c13a091), (291,0x32e85f82000e106d83341460a004882000fa03e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783c78001e0bfa000782568001e0956000782548001e095e0007830b8001e0ffa0007828a8001e0a26000782888001e0a1e000782398001e094e0007801f8001e02b600078003805a606fa016982cd805a606f2016982c0805a60ac6016982b2805a60ad2016982b6805a60ae201698571805a60aea016982e8805a60b2a016982e9805a6138a0169802b805a61126016980cc8269a02b707fd00adc1e3c02b7010900adc042c02b7010500adc169402b705d104484001e094e000782398001e08d6000780348001e0f1e000782fe8001e0ffa000780038056e014a015b808f8056e02f2015b805a8056e00ca015b82b88056e1126015b82ba8056e138a015b82d281742023f07fd008fc0cb4023f0a57008fc015c023f088d044840296094e00a582398029608d600a58034802960ffa00a5819680296096a00a582598029602b200a580aa80296041600a582b6802960ad200a5803280296016a00a5805b8029602f200a580d68029614b200a5857d80296112200a5857880296143600a58427802960f5600a5818c802960d4a00a582688029605ce068a8032c15b400cb07fd0032c0cbc00cb05150032c12e400cb04b70032c12d400cb04af0032c0c1c00cb008b0032c021400cb0a450032c008c00cb07a70032c132400cb02310032c137400cb08e90032c0b4c00cb051b02774001e08e6000782358001e00d2000782e58001e000e0065847e80196032a006580c680196016a0065803281ad2007f04a7001fc1e3c007f05fd001fc1ff4007f0515001fc144c007f0511001fc143c007f0349001fc20bc007f034d001fc0cd4007f0795001fc1604007f0561001fc158c007f0565001fc15a4007f056d001fc15c4007f0575001fc1744007f0595001fc174c007f09c5001fc03f4007f08fd0449400de004200378257800de004e0037804c800de00d20037800e800de150200378297800de08d6003783fd800de0ffa00378197800de097200378259800de006e003f8131800fe04be003f8133800fe04d6003f8171800fe03aa003f828d800fe0046003f842a800fe10be003f83df800fe1602003f8290800fe007e00a5803f80296098e00a584738029605de00a5805f8029602f200a580ca80296023e00a580528056e15fa015b81b98056e06da015b81b58056e02b609dc801bc0084006f04af001bc009c006f0099001bc01a4006f001d001bc2a04006f052f001bc11ac006f07fb001bc1ff4006f050f001bc05b4006f003700b4c1e3402d3038100b4c0d3c02d303bf00b4c1ddc02d309cf00b4c001402d3013f00b4c174402d3080900b4c1eec02d3010500b4c1ed402d307cf00b4c018c02d306bb00b4c118c02d3016f0368400de02da0037801b805a602d2017680b6c00dc02db04af00b6c009c02db009900b6c01a402db002100b6c007402db0a8100b6c1ff402db032f00b6c0cb402db051500b6c12d402db04b300b6c134402db07bf00b6c1f0c02db026100b6c09a402db026f00b6c148402db061100b6c1ffc02db076700b6c09ec02db02790345405a6095e01698013805a6013201698034805a600420169800e805a61502016983fd805a60a5e01698256805a6095601698254805a60c2e016980ee805a602b2016980aa805a602d2016d8105805b60ada016d82b4805b60aca016d82b1805b60b36016d83d5805b6004e016d804c805b602b2016d80aa805b60416016d82b6805b60ad2016d8257805b600d2016d8010805b6003a016d8540805b60ff6016d8297805b6027e016d84e7805b6000a016d80b6808ae11b607ac8105c1e3c041705fd0105c1ff4041705710105c2b8c04170afb02ba405b6004e016d804c805b602aa016d80ac805b6063a016d8239805b60042016d8257805b600d2016d800e805b61502016d8297805b608d6016d83fd805b60ffa016d8197805b6065a016d828a805b60a1e016d8271805b610be016d812d805b604ca016d828d805b60c22016d8324805b60c96016d8193805b60646016d8529805b614d2016d857d805b602da089080b4c129c02d3047300b4c11ac02d3078f00b4c17f402d304ad00b4c12ac02d304a900b4c12bc02d3061700b4c1ff402d301690105c059c041701090105c0414041708930105c2244041708150105c15b404170afb0105c15a4041705650105c158c0417059b0105c0014041707d10105c0644041701a70105c2afc041706db0105c2ae40417048503f34077608e601dd801080776095e01dd801380776013201dd803480776003a01dd8540807760a5e01dd8235807760ff601dd83fe80776065e01dd825680776095601dd8254807760c2e01dd828a807760a1e01dd80ee8082e0ada020b82b48082e0aca020b83d58082e0ac6020b809f8082e0b36020b80028082e13ea020b83d68082e09c6020b842f8082e04ca020b81348082e0a36020b82908082e0c22020b83ff8082e00c6020b81868082e0d2e020b83b38082e056a04e88031c01a400c706bb0031c05e400c7016b0031c05bc00c700b50031c1ad400c70063033940776095e01dd801380776013201dd803480776004201dd800e80776150201dd83fd807760a5e01dd83c7807760bfa01dd82bb807760ae601dd82b7807760ad601dd83fe80776095a01dd825580776095201dd82b880776151201dd856e807760aea01dd82908077610e201dd80ee8082e10be020b8105808ae06d6022b83ce808ae0b5a022b80a6808ae0ac6022b84ed808ae0ac2022b8449808ae14fe022b8446808ae02d60a788105c129c041704730105c1ff40417032d0105c1e3c041705fd0105c04fc0417020b0115c224c0457014b0115c04140457088d0115c2c0c04570a170115c05ac0457036d0115c03a41559020b85008082e139e036c80eec145403bb04af00eec1ff403bb078f00eec17f403bb0a8900eec184403bb057100eec11ac03bb032f00eec143c03bb04a900eec096c03bb026500eec098403bb026900eec00a403bb07ff00eec167c03bb094300eec205c03bb069700eec0ad409d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb83da8002e0a42000b82b68002e00ca000b83e78002e0ede000b82b48002e072e000b82b28002e08e2000b82b18002e016a000b82b08002e016e000b853f8002e13f2000b84048002e001605588003c12bc000f00270003c0264000f00690003c0084000f001d0003c2a04000f07fb0003c14bc000f07fd0003c143c000f04ad0003c12ac000f04a90003c00dc000f0007001fc0d8c007f078d001fc108c007f0381001fc0d3c007f0777001fc045c007f010b001fc1744007f0575001fc1eec007f0a8b001fc15c4007f07b5001fc15b4007f0065001fc1f3c007f0569001fc1594007f0563001fc1584007f0a7f001fc27f4007f0799001fc1f1c007f0a6f001fc27bc0f59000782358001e00d2) (ReplayFast.packedGroup 2 0x6f0179001bc0cb4006f088d001bc27e41121000b82978002e08d6000b80348002e0ffa000b81968002e0a1e000b82578002e095a000b82558002e0952000b81b18002e0f1a000b81a78002e0eee000b82e88002e0aea000b83dd8002e1516000b85858002e0ae2))))
def a11 : List (Nat × Nat) := [(3,0x3f01e00ae0518260120041), (5,0xfc07c030415c0a304c824010007c038810405e020), (27,0x1ab838a14104001f40e206e018008002200e), (49,0x8003881b80d005002080f007002f0148080022008), (50,0x32e03f01820ae051810407e02f), (82,0x3f01820ae05182000fa07903881bc0a004802080bc040011), (143,0x5c014608003e81e40e206e0280120060011), (173,0xe005181c40a2011), (261,0x32e828c0d4066)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b8085804ee1126013b808d828420217013f0085c1ff40217032d0085c273c021700dd0085c27d406d900cb809f8032e0f1e00cb82fe8032e0ffa00cb82ed8032e0d7a00cb84498032e029a00cb84e780db2014b05710052c15d4014b078f0052c17f4014b07fd0052c2b8c014b032d0052c05e4014b01950052c176c014b00570052c2afc014b00d704494018608e600618034801860ada00618032801860ad20061805a801860f5a0061805f801860182006180bc80186029a006185198018608ae0061835e8018600c206d68008c11cc002300210008c001c0023097d0008c12bc002300270008c0264002300690008c007400230a810008c14bc0023046b0008c1fec002304d30008c0044014b056d0052c0194014b05690052c02d4014b07ad0052c02fc014b00c10052c05e4014b014d0052c0294019707ab0065c04fc01970a330065c115c019706bd0065c01840dad00a5811681efa006f07e5001bc14e4006f07a7001bc0bd4029d0011801080046095e001180138004601320011803480046003a00118540800460a5e001182538004608e6001180038004612fa00118235800460ff6001183fe80046065a001183c7800460bfa0011828a800460a2600118288800460a1e001182b880046151200118571800460aea00118290800460ba200118437800460ede001182ca800460b02001182e98004600220037805a800de02f2003780d6800de006e00a5802b80296070e00a580a68029611ca00a582ec8029601c608928008c009c002305130008c1444002305150008c1e3c002305710008c15d40023086f0008c1604002300990008c17f4002307fd0008c2b8c0023050f0008c1744002305950008c174c002300210008c12bc002300690008c007400230a810008c2a24002305210008c1dbc002300070008c14bc0023046b0008c0c1c002300910008c0214002300230008c00a40023059f0008c15340023000b0008c2b2400230a9901d14002e0a2a000b825c8002e096e000b82578002e095a000b826e8002e11d2000b811c8002e09de000b83898002e03e2090c8003c0084000f04af0003c009c000f00990003c01a4000f001d0003c2a04000f052f0003c11ac000f07fb0003c1e3c000f05fd0003c15dc000f05730003c15bc000f056b0003c159c000f07fd0003c1454000f05130003c1444000f050f0003c001c0017000b0008c11cc002300110052c20bc014b034d0052c1e54014b05810052c1584014b05630052c1594014b05690052c15b4014b05710052c2a24014b05750052c1484014b05d10052c1dbc014b05950052c0cdc014b05d30052c00dc014b00b50052c0244014b0acb0052c2a6412d5003782b8800de0aea00378253800de08d6003783fe800de065a003783c7800de0bfa003780bc800de032a003780d6800de00ae0037800a800de11260037806b82652002b012305084004600420011825780046004e0011804c8004600d20011800e80046150200118297800460ff600118003800460016001182538004608e6001181798004608d6001183fe80046065e00118196800460f1e0011800a8004610e200118008800de02b2003780aa800de04160037857d800de00ca003780a4800de027600378064800de01a200378473800de014a003780ca800de035a00378085800de0bae003782ec800de090a09348008c009c002300210008c02640023001d0008c12bc002300690008c2a04002307fb0008c001c0023000b0008c0054002304d30008c0bcc0023052f0008c11ac002307fd0008c0cb40023078f0008c17f400230011001bc00dc019703070065c02440197008b0065c019401970a890065c14840197076f0065c00fc019708950065c224c0197013d0065c0424019706bb0065c05ac019701990065c2b7c019700dd04ca400fe0f1e003f82fe800fe0aee003f82b9800fe0ade003f82b5800fe0ace003f84188259a006f04a7001bc11cc006f046b001bc01a4006f07fd001bc0cb4006f08e7001bc030c006f0179001bc0654006f01ad001bc1adc006f06d9001bc295c006f0111001bc03dc15f5001183c780046004e001180108004601320011800e80046095e00118034800461502001183fd80046000e0011800580046002a00118438800460a5e001182538004608e60011823580046095a001182558004609520011830b800460abe001183fe80046065e001181968004600220037801b800fe007e00cb82b68032e00ca00cb82b48032e11ce00cb82b28032e02f200cb80ca8032e035a00cb82d38032e14ae00cb802b8032e153200cb81868032e02b600cb83d28032e0e8e00cb830f8032e04be00cb857d8032e13620afc801fc1e3c007f05fd001fc1ff4007f04af001fc12b4007f04ab001fc12a4007f0a89001fc2b74007f0893001fc1484007f0a7f001fc2254007f076f03d9400de002200378235800de00d2003783c7800de0bfa003782bb800de0ae6003782b7800de0ad6003782b3800de0ffa00378197800de065a00378257800de095a00378255800de095200378065800de027a00378084800de14fe0037835d800de0ac2003780bc800de0ac6003782d4800de016a003782b2800de15320aca800ac11cc002b052f000ac11ac002b078f000ac17f4002b0577000ac15cc002b056f000ac12b4002b04ab000ac12a4002b04af000ac185c002b07fd000ac1454002b0513000ac1444002b050f000ac15d4002b07bb000ac2a2c002b0b0b000ac15c4002b0521000ac15b4002b0065000ac1dbc002b0569000ac239c002b0565000ac02ec002b0179000ac158c002b0561000ac1674002b0037000ac29fc002b044f000ac1144002b0477000ac1dcc002b09ad000ac1aac002b0581000ac1654002b0891000ac0ba4002b0015001fc174c007f013d054a400de08d6003782ba800de0ae200378032800de11ce003780ca800de016e00378034800de0ffa00378196800de006e003f801f805a60212016984ca805a601ba06b4801fc1ff4007f00a5001fc04141121) (ReplayFast.packedGroup 3 0x298183800a60046002980148032e0b3e00cb80658042e1126010b81848042e0c72010b85878042e0f56010b81b58042e1526010b847e8042e05de09128065c129c0197078f0065c2714019705db0065c1694019701990065c0864019702e30065c2afc0197030f042b4018600220061801080186095e006180138018601320061803480186003a00618540801860a5e0061825380186000e006184be8018608d6006183fd801860f1e006182fe801860ffa0061828a801860a2600618288801860a1e0061809f8018600c200cb82b88032e15c600cb85598032e0aea00cb82e88032e10de00cb82ca8032e0b0200cb82e98032e0196010b80cc8042e0366010b855f8042e0c12010b823f8042e0f12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2982ba800a610de002982c0800a60132002982fe800a60ffa00298571800a60a1e002982e8800a60b2a002982e9800a6095e00298034800a600420029800e800a6150200298544800a60a4200298030800a6002200298297800a6094e00298239800a6000e00298235800a60ff6002982bb800a60ae600298196800a6096600298052800a6016a) (ReplayFast.packedGroup 0 0x298013800a60a2600298288800a60a2a002983c7800a60ae2))))
def a12 : List (Nat × Nat) := [(3,0x1f80f0057028c120041), (5,0x1a80cf06082f81760a304e026412203a), (8,0x3f01e00ae05182640fa041), (10,0xbe02000fa074038813408201d), (20,0x32e83f01e00ae05181f40d0041), (27,0x197023c0fa060828c0bc03e010007c03a016), (31,0x5f02e014609c01b0078038018), (48,0x3f01e00ae05181f4082029), (82,0x19742820a304001f40f207103701a0070030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8425800761282001d828a800760afe001d8257800760c1e001d83a080076000e001d80f2800760956001d8256800760952001d83c98007607b6001d81cb800760056001d84c7800760022001d841f80076055e001d844f8007603e206fc8008c1ff4002304ad0008c12a40023053f0008c07440bdd000583fe800160f1a000583bb800160ba20005858580016065e0005825580016095a00058254800160f260005828780016095e0005800e80016069e0005800280046006a0011801c80046007a001181cb800460702001184c98004600ce001183b78004609d20011850481c2a000b02fd0002c10ac000b006f0002c0084000b001d0002c0d3c000b00070002c29f4000b03d30002c115c000b078d0002c12bc000b0a810002c14bc000b013f0002c0014002304230008c056c002300110013c0c1c004f00270034c107400d30821003440046027e0011822b8004608de00118287800460ffa001183c6800460eee001182e8800460f76001183da8004600de00118233800460a260011828880046016a00118008802361252008d805f80236092e008d853081662004f0a870013c0984004f02650013c1e34004f07770013c1744004f05750013c15c4004f056d0013c15a4004f05650013c1ff4004f0b0b0013c0bf4004f04ad0013c12ac004f04a90013c12bc004f06170013c157c004f05150013c12e4004f04b70013c0264004f02cd0013c2014004f08530013c169c004f02eb0013c0234004f00870013c27c4004f03f10013c0ffc004f03810013c2b6c004f0a1d027740016069e000583fe800160f1a000583bb800160ba2000585858001600de000580028009e060e002780138032e00d200cb820e8032e150e00cb81308032e013200cb81358018201330307004cc1e3401330777004cc174401330575004cc15c401330435004cc20040133008903d3401a6069e006983fe801a60f1a006983bb801a60ba200698545801a612ae0069835d801a602d600698439801a610da07d28030c145400c304af0030c184400c309430030c2a1c00c302cd0030c09a400c3064b0030c192400c308570030c1a5c00c304fb0030c141c09dd002782878009e0ffa002783c68009e0eee002782e88009e0f76002783da8009e16160027828a8009e096e0027825a8009e095e0027818e8009e1042002784268009e0cd60027820e8009e086a002781358009e04d2002783078009e1286002783258009e10ae0027834b8009e0c920027827d8009e0a0e04ee8002c115c000b046f0002c143c000b07fd0002c1e34000b07770002c1744000b07bb0002c1ed4000b0b0b0002c01bc000b04670002c1454000b04af0002c02d4000b00110002c02fc000b08210002c2134000b06d10002c2704000b041d0002c10d4000b00050013c102c004f060f0013c250c004f02e30013c1d7407010021840f800860ff60021805582852003b0007000ec29f4003b03d3000ec10ac003b006f000ec0bf4003b04af000ec0074004300210013c009c00c30a810030c14bc00c3013f0030c1fec002304570008c11bc0023006f0008c119c002300b50008c02fc002301790008c00440da1002780038009e0452002783c68009e0eee002782e88009e0aea002782b88009e0ada002782b48009e0aca002783fe8009e1616002782568009e0956002782548009e095e0027830b8009e0abe002783c98009e0a1e002780138018604860061812b8018604be0061812c80186034a006182d380186155e0061801880186072e006184c9801860ede0061858481c2a004f00070013c08a4004f078d0013c1ddc004f05d10013c15d4004f05710013c15b4004f05690013c1594004f04ad0013c12ac004f04a90013c12bc004f06170013c157c004f07930013c12dc004f04b50013c19bc004f07970013c0784004f01a50013c169c004f04d30013c00c4004f002b0013c264c004f03970013c0b8c145100218003800860452002183c6800860eee002182e8800860aea002182b8800860ada002182b4800860aca002182568008609560021825480086095e0021830b800860abe0021825b80086096a00218183800860cde00218335800860f2e002180f0800860b4e0021804680086010e002181f88008607fe002182648008614da0021816c8200a003b078d000ec0c74003b0821000ec214c003b01e5020e400460ffa00118196800460bb60011835d8004601b208088003c1ff4000f032d0003c143c000f04af0003c009c000f00210003c0264000f00690003c0074000f0a810003c14bc000f07fb0003c11ac000f00070008c25f4002300110030c04fc00c300610065c1e34019703d30065c1ddc0197046f0065c115c019705d10065c15d4019707bb0065c15c4019707b50065c0194019707cf0065c02d4019700bf0065c05e4019706d10065c176c019706bb0065c036410110011801080046095e001180138004601320011803480046003a0011854080046000e0011801480046077e001183d580046002200cb82b6815a2005304d10014c08b40f7d001180308004608e60011801080046000e001184be80046095e001180138004601320011803480046003a00118540800460a5e00118235800460ff6001183c7800460bfa001182bb800460ae6001182b7800460ad6001183fe80046065a0011828a800460a2600118288800460a1e001182b88004615c6001182ba800460ba200118437800460b2a001182c0800460ba6001180148004606320011809e8004602660011858780046112600118105800460f3a001180a58004600a6001180088032e016a00cb853d8032e018200cb80728199a002300610008c001c002300210008c00a4002303190008c2c3c002307ab0008c12bc002300270008c0264002300690008c007400230a810008c1ff40023078f0008c17f400230a890008c1484002300110065c14bc019705770065c15cc019704b30065c12a4019703070065c0244019700850065c2a4c019700230065c1dec019703af0065c206c0e19) (ReplayFast.packedGroup 3 0x2780198009e100a002781cb8009e0d22002782aa8009e15ee0856800ec0be4003b0515000ec1ff4003b057f000ec1e34003b0777000ec1744003b0b0b000ec12bc003b060f000ec212c003b0941000ec10ac003b057d000ec2084003b00db000ec15d4003b0571000ec15b4003b0569000ec1594003b0007000ec0cbc003b04ad000ec12ac003b04a9000ec185c003b0513000ec143c003b04b3000ec1aa4003b0741000ec1f54003b0435000ec0074004f03810013c0694004f00330013c0e5c004f02b50013c22b4004f08890013c18c4004f04e90013c1054004f09890013c1e9c004f073d0013c1e94004f00970013c233407a5001d817c800760ffa001d83c6800760eee001d82e8800761616))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2782578009e0c1e002784258009e1282002782ba8009e0ae2002782b68009e0ad2002782b28009e000e002782568009e0956002782548009e0c2e002781c08009e034a) (ReplayFast.packedGroup 0 0x27817c8009e0a2a002783fe8009e0afe002783c68009e0eee002782e88009e1616))))
def a13 : List (Nat × Nat) := [(2,0x3f01e00c105181f0082029), (3,0xfc07802b8146041), (8,0x6803241460a004e026412208e), (14,0x3f01f20f0070830014607c02080e0060021), (16,0x7e03c01820a80518204082030), (19,0x1f80f807803841800a304c01f0082021), (20,0x1f00f006082a4146091), (48,0x2000ff070835019e0c105f02bc146041), (76,0x3f81f80bc05181f008203f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9810880366033600d982aa803660626067c804bc1ff4012f00cb004bc0cb4012f0a57004bc1e3c012f05fd004bc0534012f0145004bc1eb4012f0afb004bc15a4012f0137004bc15b4012f0ae1035d4009e02f2002780988009e000e002784258009e0ffa002782bf8009e03ca002782be8009e000a002781968009e0f1e002782fe8009e0a2a0027825b8009e096a002780138025e060e009785438025e0bea009781118025e063a009781668025e012e00d98065803660ba200d98437803660eee00d982d2803660b0200d9841180366117a00d9853a80366024a00d980a580366028a00d9844980072019705750065c04b4019705710065c05340197056d0065c15a40f59009781838025e0956009782568025e0952009783c98025e0ffa0097828a8025e095e009782138025e083e009782168025e0b02009780928025e012a009780448025e011e009782c48025e1372009781fd8025e07d6009783bb8025e106e009784c18025e0ba2009781c98025e019e0097857a8025e024205368013c04c4004f00070013c212c004f07fd0013c15fc004f01e50013c15f4004f00050013c0cb4004f04ab0013c12b4004f04a90013c1e4c004f05150013c12dc004f04b50013c12bc004f0027004bc0b34012f0805004bc17d4012f066d004bc093c012f0253004bc088c012f00970065c109c0197041f0065c26e4019705810065c1bac019700310065c049c019705890065c104401970a550065c1ddc0197053f0065c1744019704070065c2bd41481009780d68025e02f2009780988025e017e009783fe8025e0afe009782be8025e08e6009782338025e095a009782558025e0952009782578025e0c2e009782af8025e065a0097828a8025e0a26009782888025e0a1e009780468025e01da009780ab8025e02a60097852c8025e15f6009781058025e0ada009782b48025e0aca009783d68025e0b4e009780a68025e11c6009784478025e1122009782c08025e0dd60097846481e6a011b01ad0046c05e4011b00c10046c02fc011b07fd0046c15f4011b032d0046c0fb4011b0a570046c15b4011b07a70046c15a4011b07a50046c1eb4011b014d0046c115c011b09d30046c04b4011b0763057d4009e02f2002783fe8009e0afa002780028009e08e6002782338009e004e008d8216802360af6008d82128023610ba008d808080236117a008d852380236125a008d80a582242004f01c30013c0014004f07fd0013c15f4004f01fb0013c1454004f05130013c1444004f050f0013c21ac004f01250013c1604004f090b0013c0074004f05890013c1ddc004f05d10013c1eec004f0ae70013c1ed4004f08590013c1664004f08850013c22640f71001d82b6800760ad2001d80e18007602f2001d8425800760ffa001d82be80076000a001d81968007610ba001d852b80076135e001d83d38007603be001d835e80076025a001d809b82bea000b04670002c001c000b04ab0002c12b4000b04a90002c1e4c000b07fd0002c12bc000b042b0002c1e34000b006f0002c1ddc000b05d10002c15d4000b0ae70002c15c4000b056d0002c0014003b057d000ec15fc003b00db000ec2084003b001d0013c207c004f04230013c290c004f00270046c07bc011b00310046c263c011b08050046c10d4011b00690046c0234012f0179004bc070c012f012d004bc1aec012f06c9004bc12640fe1008d83fe802360afe008d8402802360162008d82ee80236060a008d81ff80236049a08008034c0c1c00d3008f02484009e003a002782118009e103e002782158009e0f1a002783fe8009e000a002782be8009e1042002780378009e08ce002780348009e07a6002782378009e1196002780568009e1012002780bc822f2003b0007000ec0014003b084b000ec1ff4003b057f000ec0794003b042b000ec1e34003b057d000ec2084003b00db000ec01bc003b0467000ec12dc003b04b5000ec0074004f00690013c0f4c004f046f0013c009c011b03070046c17d4011b02cd0046c1f54011b08cb0046c02b4011b08090046c05e411f50027800e8009e00d2002781e98009e08de0027801380236062e008d83fe80236000a008d82bf802361096008d82be802360f1a008d83bb802360ba2008d82ba802360ae2008d82b6802360ad2008d82b2802360ac6008d82b08023615ce008d8585802360f52008d85458023606c6008d82158023608ce008d800380236095a008d8255802360952008d8257802360c2e008d82af802360bd2008d805e80236011a009781958025e0faa0097846e8025e100a009781098025e0b4e009781cb8025e0eda010e8046c11bc011b078d0046c1ff4011b057d0046c2084011b00db0046c01bc011b04670046c1c14011b08cb0404401a6000e00698002801a61096006983fe801a60afe006980f2801a60856006983c6801a60afa00698410801a601b6006983bb801a60ba200698573801a600de00698233801a60a2600698287801a6096e0069825a801a6096600698111801a60efe006982f5801a60cda00698182801a6060e00698110801a60bd2006983ea801a6086a006980bc801a611c20069835d801a6126e07f08013c10ac004f078d0013c1ff4004f00050013c15f4004f08210013c036c004f057f0013c212c004f006f0013c119c004f00070013c1fec004f04310013c04fc004f06bb0013c05e4004f05470013c02b4004f03070013c11bc004f0a870013c088c07a5001d83fe800760f1a001d83bb800760ba2001d858580076000a001d8425800761282001d8215800760afa001d84108007601b6001d82ba800760ae2001d82b6800760ad2001d82b28007600de001d823380076000e001d8256800760956001d825480076095e001d830b800760abe001d800e8009e0ff6002782188009e027e0027835d8009e02f200278013801a600d2008d82d380236004a008d84f0802360bba008d82378023607fe008d81e980236044607808034c1ff400d3057f0034c0cbc00d308050034c1a440e8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4ad006cc12a401b30793006cc145401b304b7006cc12d401b304af006cc0c1c01b305f5006cc0b3401b30293006cc036401cb04270072c10b401cb05810072c025401cb00890072c023c01cb05890072c26e401cb03fb0072c0fac01cb07770072c084401cb07cd0072c174401cb06410072c07d401cb0b0b0072c07fc09dd00d983fe803660afe00d982be80366000e00d984258036603ca00d9825b80366096a00d98183803660bea00d9814980366059a00d9818e80366150e00d9811180366004e00d9814e80366035a00d980bc80366000a00d981968036614ae00d98065803660ba200d983bb80366104600d9804a80366012e00d9835e8036611ca00d9829880366026e00d984158036615f6) (ReplayFast.packedGroup 2 0x3960a1e00e583fe803960eee00e582e8803960f7600e583da8039615ce00e58289803960a2200e584708039610b200e58485803960d9600e58442803960b3200e580c281ee201b30027006cc001c01b3084b006cc1ff401b3057f006cc079401b3057d006cc12ac01b3))))
def a14 : List (Nat × Nat) := [(2,0x1f80f005181f0082029), (14,0x19702820fe07e03c01800a304001fc0e206a02f0104060029), (19,0x2820fc07803801800a30400104060029), (52,0x18d014609f04c81fc08203f), (70,0x2820c005d02d81580a304001f40e206e02080f8060029), (75,0x5c01580a304001f40e206e036813c060029), (101,0xd5c1c50b802b010007d03881b809e030), (108,0x2820fc078030014608002080fc060029), (114,0x3a005f814608003f81f409e03e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8233802360ffa008d828a80236095e008d821380236079e008d81a5802360b02008d8017802360b12008d854080236016a008d83bb802360a5e008d82e882c52004f04b70013c12d4004f025d0013c09a40cdd001d80028007608e6001d823380076000e001d83fe80076065e001d825580076095a001d8254800760f26001d828a80076096e001d825a80076095e001d82be800761096001d82bf8007603ca001d800e8009e06560027840f8009e0faa002783fd8009e03920027814e8009e059a002784028009e0d52002783028009e0bea002783368009e13720027817c8009e042e002781098009e14ce002781838009e04a6002781808009e06f6002781c98009e07f6002780598009e07d60027800c8009e003e0027805e8150a003b0007000ec212c003b07fd000ec15fc003b01e5000ec15f4003b0005000ec11cc003b0467000ec0cb4003b04b7000ec12d4003b001d0013c009c011b00ad0046c02c4011b02f90046c0094011b03070046c2a1c011b05f50046c088c011b031d0046c0b34011b028f0046c0a4c011b006f0046c0234019b08230066c0224019b008f0066c042c019b014d0066c033401b305df006cc239401d900cd800380336109600cd83fe803360afe00cd80f280336000a00cd82398033608ce00cd800e80336004e00cd805880336015a00cd817c80336004a00cd825b80336096a00cd8183803360bea00cd8166803360afa00cd81498033600de00cd854380336044600cd818e80336051e00cd804680336104600cd804480336011e00cd808580336029a00cd806c80336127600cd806680486028200ec8085c1e3c021705fd0085c15dc021705730085c15bc0217056b0085c12b4021704ab0085c12a4021704af0085c185c021705af0085c0f140217039d0085c0f0c021705630085c260c0217059b0085c20dc0217003302ce403ce0f1e00f3828a803ce096e00f38257803ce064e00f380ce803ce0f0a00f3856a803ce03fe04ee8076c0c1c01db078f0076c17f401db07fd0076c145401db04af0076c224c01db01cf0076c209401db056d0076c1e9c01db06410076c191401db07a50076c07fc01db01f5027740336036600cd82e880336109600cd83fe80336065e00cd8196803360f1e00cd828a80336096e00cd8257803360bfe00cd828b80336019a00ed8076803ce064e00f380ce803ce033600f383c2803ce15f600f3809b803ce127600f381e2803ce078e00f381ce803ce15aa00f38137803ce03fe04ee8076c264401db067d0076c169401db031302aa40366095a00d9825580366095200d98257803660c2e00d983fe803660aea00d98065803660ae200d980b8803660ada00d983d3803660ad200d9841b8036603be00d982b2803660f5a00d9849d8036614ba00d982b180366028200d982ce80366001e08908046c1ff4011b032d0046c1ddc011b05d10046c15d4011b00cb0046c15c4011b01710046c06cc011b056d0046c15a4011b07ad0046c0534011b0a330046c24ec011b0a5d0046c0504011b07f10046c2244011b04a30046c03a40cf9006f8183801be0956006f8256801be0952006f83c9801be0ffa006f828a801be095e006f8213801be1372006f8216801be0b02006f8320801be0c8a006f8044801be011e006f82c4801be07f6006f81f5801be0eee006f80ff801be03ea006f82e8801be161604ee8013c0074004f00070013c212c004f07fd0013c15fc004f01e50013c15f4004f00050013c11cc004f04670013c0bf4004f032f0013c1454004f05130013c143c004f04b70013c12d4004f04b30013c12a4004f03010013c01bc004f09850013c1dfc004f05eb0013c19b4004f04270013c139c004f03070013c0a3c004f05810013c0e4c004f00af0013c1624004f02f90013c00cc004f07770013c1974004f06590013c0dec004f05d10013c0744004f01db0013c2c2c09d1001d8003800761096001d83fe800760afe001d80f2800760afa001d8002800760a2a001d825b80076096a001d80e180076003a002781808009e00de002782f58009e0cda002782138009e060e002781108009e0b02002782168009e0b1200e4800ec05e4003b07fd000ec15fc003b084b000ec15f4003b0005000ec001c003b04b7000ec12cc003b0027000ec0364003b010b000ec0234003b085d000ec03b4003b001d0079c208c01e707770079c174401e7012d0079c032c01e7031b0079c052c01e702230079c105c01e701db0343403b60ffa00ed8196803b614ae00ed82bf803b60afa00ed8239803b60df600ed8075803b6029600ed80a2803b6135600ed8382803b6026e00ed857d82242003b00d9000ec070c003b0005000ec1ff4003b057d000ec001c003b084b000ec009c003b008d000ec07ec003b057f000ec042c003b090b000e402360ffa008d82be802360afe008d80858023602f2008d805f80236017a008d80f28023608e6008d823380236095a008d8255802360952008d8257802360c2e008d82af80236065a008d825b80236096a008d816680236100a008d815e802360bea008d833680236049e008d8129802360446008d8046803b6104200ed8077803b601da00f380798048602ae012180a98048614b2012181058048615f6012182b6804860aea012182b4804860f4a012182b2804860f5a012182b1804860b4e0121847180486162a012184cf804860f42012183f6804860b360121816e817c20217029d0085c070c021700bd0085c0794021704730085c119c021704ab0085c12b4021704a90085c1e4c021707fd0085c1454021704b70085c12d4021704af0085c0d7c021704270085c1604021705890085c1ddc021705d10085c15d402170a8b0085c2b9c02170b0b0085c15c4021707a90085c15b4021705690085c1594021705630085c1584021700e50085c10b4021702cd0085c2014021705f50085c19b4021709b90085c094c021702230085c17340217076d0085c0fac021703cf0085c267c02170b150085c0dec021704290085c085c0d51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x56f0059c15ac016705670059c143c016702f70059c0234016700cd0059c1f84016707db0059c2bbc016707d70059c02cc01b30067006cc1dbc01b30633006cc28240e1500cd817e80336003a00cd80038033614fa00cd83fc80336004200cd80028033608e600cd823380336095e00cd854080336016a00cd82978033602f200cd809f803360d7600cd835e8033612ae00cd80a680f2a016702f70059c1e3c016705fd0059c15dc016705730059c15bc0167056b0059c159c016707fd0059c0cbc016705150059c143c016704af0059c12a4016707e10059c2bbc016707d70059c1844016702730059c1d9c09d1008d817e80236003a008d80038023614fa008d83fc802360042008d80028023608e6) (ReplayFast.packedGroup 2 0xd9817e803660ff200d9823980366067200d981ce80366140200d980a68036608ae00d984f680366001a082a8059c0074016700070059c214c016702cd0059c0994016707fd0059c0cbc016702610059c146c016702290059c09ac016700270059c0c740167078f0059c17f4016705770059c15cc0167))))
def a15 : List (Nat × Nat) := [(14,0x1f80f0060028c082029), (19,0x1820af051828411c041), (55,0x1fc0f006f028c14008e038010407e01e), (70,0xfc078028c12007002080f805201f), (89,0x1fe0fc07802c414608e02080f805201f), (102,0x3f01e00ce05182400e206e02080f8052020), (108,0xf0056028c13c09004001f40e206e028010405201e), (118,0x3f81bc0a3050023809804802080fc074036), (121,0x1abc1a80be05d828c13e07f03e81ec0a803a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb383c7802ce0bfa00b3805b802ce016600d985758036607d200d982b680366006200d984e280366146a08928059c129c016701810059c23b401670ae50059c071c016701290059c241c07f100a5800e80296000e00a58429802960a2200a5828980296001200a58122802960a9600a5812c802960ffa00a581978029604ae00a5828d80296047600a5812f80296048600a5811f80296004e00a5817e8029614fa00a583fc80296004200a580028029608e600a58233802960f1e00a582fe802960aee00a582b9802960ade00a582b5802960ace00a5825580296095a00a58254802960f2600a5828a80296095e00a5821380296085a00a584dc8029607d600a582c0802960b1200a583bb802960ba200a5857380296145600a5805a80296006200a5801580296005a00a584da80296136e00a581bd8029611ba00a5829081dba00bb001d002ec001c00bb0853002ec144400bb0513002ec002400bb0245002ec152c00bb0259002ec1ff400bb032f002ec095c00bb051b002ec08ec00bb0243002ec08fc00bb0027002ec0c7400bb02fd002ec29f400bb07f9002ec008400bb0005002ec0bfc00bb04ab002ec12b400bb04a9002ec1e4c00bb0515002ec12e400bb04b3002ec12bc00bb0867002ec14bc00bb0521002ec131c00bb02ef002ec0174014b008d04dc40176094e005d82398017608ce005d825580176095a005d8254801760f26005d825780176027e005d802e80296131a00a582008029607e600a580a68029608ae00a5822c802960b6e06bc802ec129c00bb0259002ec1ff400bb032f002ec095c00bb051b002ec097c00bb0473002ec02dc00bb07e1002ec02d400bb0195002ec029400bb08ed002ec15b415d50009800380026003a000980138002610a60009818e8002605fa0009853e800260ff20009801080026000a000982398002605fe000983fe80026065e00098289800260a220009825c80026096e0009825a800260966000983378002604ca000981308002604520009828d800260012005d8513801760a96005d842a801760a5e005d829080176094e005d82638017605de005d802e802ce027e00b3805980366067a00d981a880366068200d980a680366033e05c68059c04fc016702650059c1ff40167032f0059c09840167051b0059c09ac016702fd0059c1fe4016704730059c119c0167078f0059c02cc01b305d1006cc1ddc01b30823006cc02dc01b3015b006cc169401b306bb006cc00f401b30179005a402de0a2a00b78257802de0c1e00b784a1802de0ca200b7834b802de061e00b78189802de157e00b780cc802de036a00b7835e802de0e7600b780a680f12016704730059c15d4016705710059c15b40167089b0059c053401670b030059c28041121005d817e80176003a005d80038017614fa005d83fc801760042005d80028017608e6005d8233801760f1e005d82fe801760aee005d82b9801760ade005d82b5801760ace005d825580176095a005d8254801760f26005d83fe801760a2a005d825780176084e005d81e7801760696005d8046801761372005d82c08017613ce005d82c48017605ea005d83bb80176121e005d82e880176136e005d858a801760ede005d805a801760072037a8004c0074001304b70004c12d4001300070004c19bc001302650004c1ff40013032f0004c09840013051b0004c08a4001308530004c0bf400130a7d0004c1fe4001300210004c0014001304730004c119c001305150004c143c001304a90004c0b34001300b30004c0d7c001304270004c0f3c0013034b0004c106c001305810004c1624001307770004c1744001305750004c2a2c001305710004c15b4001305690004c1594001305630004c1584001308110004c03340013005d0004c0c2400130009005bc13a4016f00d9005bc02d4016f00b70409403660f1e00d982fe803660aee00d982b9803660ade00d982b5803660ace00d9825580366095a00d98254803660f2600d9828a80366095e00d9801a80366007200d9801e80366136e00d981bd8036600ce09b4802ec145400bb0427002ec160400bb0589002ec1ddc00bb05d1002ec115c00bb0473002ec1e3c00bb05fd002ec15dc00bb0573002ec15bc00bb056b002ec159c00bb04ab002ec12b400bb04a9002ec1e4c00bb07fd002ec12bc00bb0407002ec224400bb0151002ec222c00bb000d002ec017401b30881006cc1acc01b30aad006cc0b9c01b30035006cc00f401b3037b006cc26dc01b309b5006cc0a9c0c4d00cd807f8033601f608908059c0074016700070059c214c016702cd0059c12dc016704b50059c19bc016702290059c0bf401670a7d0059c1fe4016700050059c02cc019b09570066c0d1c019b03cb0066c2804019b01050546402ce003a00b38003802ce10a600b3818e802ce096e00b3825a802ce0cde00b38114802ce059a00b38066802ce016600d98132803660ffa00d981978036604c200d9828d80366004e00d9817e8036614fa00d983fc80366004200d980028036608ce00d9828a80366097200d982578036601b2010b82a78042e0c82010b83228042e05e2010b808580486029a0121803b804860d720121830c8048611a201218118804860332012182978048606460121809f818220217050f0085c0cf4021700350085c00e4021703870085c0db40217076f0085c07f4021708390385401de08e600778233801de0ffa00778196801de095e00778256801de095600778254801de029a0077822b801de13da0077835c801de0876007780b7801de02e2007780ba801de036600778519801de08920077800b801de105e00778199801de0c2a007783cf801de0ec600778022801de15f20077803b8042e08ba0110800bc1ff4002f032d000bc10ec002f0457000bc119c002f078f000bc17f4002f04af000bc12b4002f04ab000bc12a4002f0a01000bc0034002f00170085c2244021708930085c1b3c021708710085c15b4021705690085c1e94021705650085c0114021705630085c15840b15) (ReplayFast.packedGroup 3 0xb38003802ce10a600b38288802ce0a2600b38004802ce048a00b382a5802ce04b200b383fe802ce065e00b3812b802ce0a3600b3811d802ce048600b3811f802ce004e00b3818e802ce05fa00b3853e802ce0ff200b38010802ce000a00b38239802ce08ce00b3817f802ce097200b38259802ce0a5e00b38290802ce094e00b3809f802ce098e00b38177802ce01b200b38059803ee073a00fb81d1803ee029a00fb80cf8171a01b304ab006cc12b401b304a9006cc1e4c01b304af006cc263401b30401006cc0fcc01b3014d006cc115c01b30459006cc16dc0d7900b3809f802ce094e00b3812c802ce0ffa00b38197802ce04ae00b3828d802ce04be00b3817e802ce0ff200b38239802ce08ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x259002ec091400bb051b002ec152c00bb005d0052c029401f70a83007dc036401f704e9007dc0a6c01f7065d007dc196401f70603007dc076401f708ab03ee403660ffa00d98197803660a2a00d98257803660d5a00d9853180366141a07f28059c0534016709f50059c1af4016702e70059c05c4016706570059c0ba414b900a58052802ce003a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7fd0004c0cbc001305150004c144c001305110004c143c001304af0004c12ac001304a90004c214c001300270004c002400bb021b002ec090c00bb0257002ec097c00bb) (ReplayFast.packedGroup 0 0x4c0bf4001300070004c007400130a7d0004c1fe40013))))))
def a16 : List (Nat × Nat) := [(4,0x3f01e00a3047010407c029), (11,0x2500f005b028c0fa07102080c005a029010804401a00a), (59,0x7802d814609004001f40e206e028010407c03001680a4042016), (89,0x3c01600a0048823810007d03881b80d003c01c00c005a029), (91,0x100070835019e0ba056028c14008003f81f40f207103701a0070030), (102,0x6ae0e2814409e011), (108,0x80035019e0c9058028c14009e0488238082021)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7780b7801de02e2007780cc801de036600778519801de00ee00fb8297803ee09aa00fb816f803ee11a200fb8136803ee0b6600fb826e803ee116e00fb82d5803ee11de020a803bc129c00ef013f003bc044400ef06d7003bc03dc15f5002b8256800ae0956002b8254800ae095e002b830b800ae0abe002b83fe800ae065e002b82b1800ae034a002b82d3800ae09a6002b8015801de0b3a00778272801de1452007783b7801de0a360077816f81482002f008d000bc0024002f02eb000bc0bf4002f001d000bc001c002f0a7d000bc1fe4002f0021000bc0014002f07fd000bc0cbc002f04ad000bc12ac002f00fb000bc01dc002f04c3000bc12fc002f04c5000bc13d4002f0521000bc0b7c002f08d1000bc09b4002f021d000bc049c002f0549000bc005c0217012100854049e03ce0127803081f82002f0565000bc15a4002f056d000bc15c4002f0575000bc1744002f0777000bc1454002f078f000bc21bc002f0581000bc1624002f05fd000bc15dc002f0573000bc15bc002f05b3000bc005c024f095702cf4048605be012182568048609560121825480486095e0121830b804860abe0121828a804860ac6012182b0804860f2a0121801780486006a012182d380486159a012182ce804860356012183248048613a2012182838231200ef008d003bc03ec00ef0009003bc0bac00ef02fd003bc007400ef0007003bc29f400ef07f9003bc008400ef0005003bc1ff400ef032f003bc12b400ef04ab003bc12a400ef04af003bc185c00ef00ff003bc201400ef010b003bc2a6400ef076f003bc1f8c00ef01d7003bc09d400ef02e3003bc1d1c00ef030d003bc005c00ef0563003bc158400ef059d003bc00d40f290017817e8005e0ff2001782398005e0f1e001782fe8005e0aee001782b98005e0ade001782b58005e0ffa0017828a8005e0a1e001782578005e095a001782558005e0952001782b28005e0b5e001782b48005e08ae001782b68005e0ae20017856e8005e15c6001782ba8005e0b3e001782e88005e10de001784388005e0eee001782ca8005e0b02001782c48005e029a001784148005e00ee001784f68005e0d72001780b78005e02e2001780bd8005e116e001785198005e0416001782248005e094a0017800b804860f3e01218222803d2021700070085c2014021702fd0085c007402170a7d0085c1fe4021700210085c0014021704730085c119c0217078f0085c17f4021705770085c15cc0217056f0085c15ac021707fd0085c14540217050f0085c203c021700390085c03e4021705630085c1594021705af0085c15a4021704570085c15b4021705ab0085c15c402170a890085c2b8c02170ab30085c15d40217059f0085c041c021705d10085c21bc0217052f0085c1ddc021705950085c1604021704a70085c16240217061d0085c255c0217013f0085c0534021708290085c2bec021705c70085c26ac021701a30085c0664021700d503c4403ee001200fb817e803ee003a00fb8003803ee14fa00fb83fc803ee004200fb8002803ee0ffa00fb8197803ee144e00fb842a803ee0f2e00fb8132803ee04c200fb828d803ee0a4200fb807f803ee03ce00fb8085803ee007200fb82b1803ee01f60121830c81d12007304ad001cc12ac007304a9001cc12bc00730617001cc15840073059b001cc00e40f29010b807f8042e095a010b82558042e0952010b82578042e0c2e010b854c8042e0ede010b807d8042e0ac6010b82b08042e0b3a010b801a81e5201ff07d7007fc1dbc030d008d817e80236003a008d80038023614fa008d83fc802360042008d80028023608e6008d8233802360ffa008d8197802360486008d812b8023604b2008d8122802360a36008d807f8023610ce008d829080236011a010b805a8042e0fae010b83b78061a011b00050046c0074011b00070046c0914011b00ff0046c219c011b052f0046c129c011b023b0046c08fc011b02fd0046c29f4011b07f90046c0084011b078f0046c17f4011b05770046c15cc011b056f0046c15ac011b01950046c0234021705650085c16bc021705690085c16cc021704570085c15b4021705ab0085c23cc0217061d010540236032a008d80bc80236003a008d800380236048a008d807f8023610ce008d8297802360956008d8004802360486008d8256802360a92008d812c802360ffa008d81978023604ae008d828d8023604be008d811f8023605fa008d853e802360ff2008d801080236000a008d8233802360952008d8257802360c2e008d82af802360ac6008d82d3802360ac2008d80468042e0f2a010b809f8042e0c12010b855f8042e061e010b842b8042e02b6010b84cc8042e07aa010b80c080f0a01ff001d007fc096401ff07fd007fc0cbc01ff0257007fc146c01ff0007007fc091401ff023b007fc08fc01ff0009007fc0bf401ff0a7d007fc1fe401ff0021007fc001401ff0473007fc119c01ff04b9007fc12cc01ff04af007fc079401ff00fb007fc03fc02170a810085c02d40217052f0085c1484021701c30085c129c021704c70085c07e4021702ef0085c15b4021707a70085c15a4021707a50085c1164021707ad0085c115c0b6900ff8003803fe003a00ff8121803fe095a00ff8255803fe095200ff8257803fe0c2e00ff82af803fe0b4e00ff82b1803fe04b200ff83fe803fe065e00ff812b803fe0a3600ff811d803fe04be00ff817e803fe0a1e00ff80d2803fe005600ff82ce803fe0ede00ff8385803fe161200a4807dc0bf401f707f9007dc1e3c01f705fd007dc15dc01f70573007dc15bc01f7056b007dc1ff401f70515007dc159401f705af007dc15a401f705b3007dc115c01f7056d007dc16ac01f70571007dc2b8c01f701f9007dc15d401f701bb007dc06f401f705d1007dc21bc01f708f1007dc1ddc01f70581007dc2bec01f708b702c4402960ffa00a58197802960a1e00a5825680296095200a583ee802960fe600a5802e8029609d200a5815581dc200bb0a1f002ec16f40bc9) (ReplayFast.packedGroup 3 0x7782fe801de0aea007782c6801de0f120077829f801de002e007780a6801de091a007780a2801de078e0077857d801de01ba0077807b82942002f04a7000bc11cc002f0ab9000bc12140db5000980468002600120017817e8005e003a001780038005e14fa001783fc8005e0042001780028005e08e6001782338005e0f1e001782fe8005e0aee001782b98005e0ade001782b58005e0ffa0017828a8005e096e0017825a8005e002e00778114801de03ca007780f0801de0f2e00778335801de063a00778015801de0aca007782d7801de0ad20077822b801de0ada007782b8801de15c6007782ba801de0b3e007782e8801de10de007783bb801de0b02007782c4801de029a00778570801de0d72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ad003bc065400ef07fd003bc0cb400ef078f003bc04fc00ef0609003bc2afc00ef0479003bc11fc00ef00770046c15c4011b056d0046c15a4011b07ad0046c2c54011b014d0046c005c0f1100778233801de08e60077805a801de032a0077809f801de0c120077855f801de08fe007783fe801de065a0077823c801de15e2007780d6801de0f1e) (ReplayFast.packedGroup 0 0x3bc11cc00ef0467003bc02d400ef))))
def a17 : List (Nat × Nat) := [(4,0x7e03c01460a002080f8052021), (11,0x5f010007d03c81b00b6041), (21,0x17401fe0fc06082f815e0a304f0244082021), (28,0xb500a304c0240082021), (46,0xcd06082f017409e04e826412208a), (59,0x2b014608003e81e40e204101f00c0052020), (82,0x3e41c00d406082f01740a304f0244082021), (127,0x3d01820a304f0240082021), (144,0x5d007f83f01f20ee06a030417c0bc056028c14009904a0240082021)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5690004c15b4001305710004c15d40013078f0004c17f4001307fd0004c2acc00130ae30004c2a24001305770004c15cc0013056f0004c15ac001305ad0004c158c001305610004c05340013021f0004c09ac001302610004c09a4001302290004c1e54001300210004c002400ab0199002ac14cc00ab0109002ac04141029002183c7800860bfa002183fe800860f56002182b4800860ada00218559800860ae2002182ba800861512002182c780086029a0021825c80086096e0021809980086027a0021810580086102a0021800680086020a0021800e800860b260021850e80086075e002183ab8008600aa002180d48199a003b0017000ec046c003b00df000ec06bc0d9900098235800260f1e0009803b80026157e000983c480026061e0009800b80026036600098299800260d7a000981868002602b60009837b82142000b04d10002c08940f7d000180038000605fe000183c7800060bfa000182bb800060ae6000182b7800060ad6000182bc80006095a0001825580006095200018257800060c2e000183fe8000609720001817e8000608ce0001800280006003a0001853e800060ff2000180108000600120001818380006013a00018540800060a5e00018253800060002005f809f8017e00be007982d7801e60f5a007982b1801e60ad2007982b6801e60ae200798544801e61566007982ba801e600f200b580a5802d6028a00b58449802d6041600b584e7802d60b3600b58269802d6016a00dd803b803760c1200dd830f803760b4600dd80bf80376078600dd856d82bfa016b07ad005ac15a4016b056d005ac0514016b020b005ac1ff4016b078f005ac17f4016b014b005ac224c016b0199005ac02d401bb0097006ec225c01bb03cb006ec0cf401bb02290543402d6032200b580c6802d6096e00b5818e802d602ae00b580b3802d610a600b581e5802d610d200b580f280cf200f307ad003cc15a400f3056d003cc15c400f30575003cc1e3c00f305fd003cc1ff400f30ae3003cc2a2400f3013f003cc129c00f30473003cc145400f304af003cc01e4016b0199005ac06d4016b099b005ac1af4016b06db005ac0f2c016b031d005ac2144016b0327005ac2a1c016b054d005ac09ac0c91007983d6801e60ad2007982b6801e60ae2007982ba801e60f1e007982fe801e60ffa00798559801e615c600798544801e6027e00798233801e60a2a00798257801e600ee00798304801e60f1200798191801e6002e007980d9801e613360079835e801e607960079818e801e610a200798543801e60a9a007981358192a00bf013f002fc11cc00bf0467002fc1ff400bf032d002fc1e3c00bf014d002fc01d400bf0ab9002fc005c00bf047b002fc01e400bf0a33002fc05c400bf005f005ac064c016b0533005ac238c016b0077005ac038c016b07890448401e6094e007980a6801e60db600798193801e6027e00798183801e60f1e00798088801e600f200b58043802d60f4e00b582b8802d6041600b582ba802d60f1200b58046802d6032200768046c0534011b04570046c04fc011b06d70046c2984011b00f70046c06640d790087825c8021e096e0087826e808da00eb014d003ac115c00eb013f003ac11cc00eb0467003ac06cc00eb01a7003ac06a400eb01b5003ac266c00eb06bd003ac1b5c00eb06d5003ac01dc00eb0609003ac298400eb01b7003ac127c00eb00750043c1cac010f018b037040006003a000182578000605fa000180038000614fa000183fc8000600120001804e8000615020001829780006060e0001801080006000a000182398000608ce000183fe80006065a0001825680006095600018254800060c2e0001828a800060a1e0001825b80006096a000181af80006084e000181e7800060b020001822b800060b12000183bb800060ba2000182ba800061616000182b8800060e16000182b6800060ad2000182b2800060ac6000182b080006010e0001804680006034e000180d48000603620001852e800060daa0001841a8000600060001844880006001e000180708000611160001855b800060b3a000181a5800060ede00018114800060b36000182f5800060cde0001833580006000200b5820d802d605d600b5818e802d60d9e00b58223803d200070003047b4021e0a2a008782138021e0b02008782c48021e0eee008782e88021e0aea008782b88021e0ada008782b48021e0aca008782878021e0ffa008783dd8021e0f6a008785858021e08ae0087804e8021e060e0087817e8021e095a008782558021e0952008782578021e0c2e008782af8021e0a26008782888021e09720087825b8021e096a008780a88021e028e008784488021e0b32008784ef8021e1212008781bd8021e07d6008782488021e0ebe008782d38021e03e600878043802d609de00b581fd802d609ba0a1c8046c1454011b04270046c1604011b05890046c1ddc011b05d10046c15d4011b05710046c15b4011b05690046c1594011b05630046c1584011b07fd0046c2b9c011b0b0b0046c1ea4011b04570046c0d7c011b04a70046c11cc011b04670046c2ae4011b06db0046c005c011b05910046c1ee4011b008d005ac01dc016b0191005ac064c016b06d1005ac1b5c016b0a5d005ac1b54016b0441041a402360a2a008d8213802360b02008d82c4802360eee008d82e8802360aea008d82b8802360ada008d82b4802360aca008d82b1802360a1e008d83fe802360f76008d83da8023608ae008d825380236095a008d8255802360952008d8257802360c2e008d8289802360a22008d809c802360286008d82cc802361122008d830e802360336008d80918023607f6008d8216802360f16059c803bc182400ef047f055f4002600ee0009817c8002200ef02fd003bc007400ef0007003bc29f400ef07f9003bc008400ef0005003bc11cc00ef0467003bc1ff400ef0515003bc12bc00ef0a81003bc02d400ef052f003bc01dc011b04270046c0f3c011b05810046c2c54011b05890046c1ddc0ba1) (ReplayFast.packedGroup 4 0x4c001c00130a7d0004c00040013078f0004c17f4001305770004c15cc0013056f0004c15ac001307fd0004c0cbc0013032d0004c1454001304af0004c0c94001307fb0004c0014001303b90004c0efc001305ad0004c1e74001307ab0004c11cc001304a70004c158c0013014d0004c15a4001305610004c15b4001305710004c2a2400130ae30004c15d4001300090006c017c001b000d005ac1e54016b0079005ac2394016b06b9005ac0ec4016b0ae1005ac03f4016b03b5005ac0edc016b0a87005ac0794016b0219005ac183c016b025f0576401e60f56007982b4801e60ada007982b8801e60aea007983c7801e60bfa007983fe801e61566007980a6801e6094e00798239801e608d600798196801e602e2007980cc801e603660079836d801e6002e007983c4801e600ee0079806a801e6027a00798105801e6102a00798251801e6109e06668006c1eac001b05690006c15b4001b05710006c15d4001b078f0006c17f4001b07fd0006c2acc001b014d0006c129c001b046b0006c0084001b06b90006c2764001b01710006c0664001b01b30006c005c001b07890006c01dc001b00d50006c04f4001b020b0006c2054001b04a30006c00340ccd005f825b8017e096a005f818e8017e10a2005f8122819aa00ab014d002ac066400ab0193002ac06d400ab0533002ac047c00ab0133002ac246404150021808480086020a08148004c1eac0013))
def a18 : List (Nat × Nat) := [(0,0xfc078028c082029), (1,0x4a00f204901800a4048007), (2,0x1f00f006082bc1520a3), (4,0x3f01e00c105181e4082030), (14,0x10007d03c81b00d605b028013408200c), (16,0x1500a30388144050011), (42,0x32e85e414608003e81e40e205002400c005a011), (47,0x35783041600af05181c40de064), (58,0x5f410007d03c81c408203f01800b805a029), (59,0x5e010007d03c81a00ae038), (60,0x5c41500a304001f40f207102080c005a028), (67,0x1f40c105f02ec14603a), (70,0x25008003e81e40e206701c00c005a029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f000cc1e3c003305fd000cc143c003303d3000cc1eb4003303c3000cc0f54003308d5000cc15a40033056d000cc2a24003301fb000cc070c003305c3000cc0be400330033000cc02840033065d000cc0e1c0033081902fc40026000e0009825b80026096a0009853e8002600120019818080066003200318337800c60062003d8015800f603c20035801a800f600d6003d803880f3a006b033d001ac01b4069500318003800c614fa00318004800c60ff200318268800c60602003183df800c60032003183cb800c611a20031816f800c6096e0031825a800c60cde003182f5800c60ffa00318197800c609660031855d800c6001a0031831e800c6000200318256800c609560031817b800c60a92003184a9800c61452003180f4800c6004200318136800c609ba00318018800d600da003581e1800d614e6003581e5800d6070e0035822a800d6003e09d68018c1e3c006305fd0018c15dc006305730018c15bc0063056b0018c159c006304ab0018c12b4006304a90018c1e4c006304af0018c0fac006303fb0018c26dc0063041b0018c11540063001f04eb400660ffa0019819780066065a001980038006614fa001980048006606020019825a800660966001983fc8006609a20019855d80066001a00198063800660f7e0019825580066095a00198254800660f260019828780066095e001981218006604ae0019812f80066048a0019828d8006610ce001985478006612a6001980108006600560019800c800c6005e00318216800c600da098c8017c0c54005f078f0017c1454005f04af0017c28b4005f01290017c23640b49002b8255800ae095a002b8254800ae0f26002b828a800ae095e002b84dc800ae00da039c8010c0dec0043006d01b640066000e0019853e800660012001983fc8006609a200198180800660f7e001981228006610ce0019811d80066047e0019825980066096a0019831e8006605ce0019805180066013e0019805480066014e0019804d800660a2a0019801080066084e0019821580066079e001981f58006607f600198216800660b020019822c800660032002b82c4800ae0056002f82ae800be01ca002f818e800be0836002f80f28214a0057019f0015c07040057092b0015c016c1471002180038008614fa00218004800860ff200218268800860602002183df80086048a002184338008604760021811f800860ffa0021819780086065a0021825a8008609660021855d80086001a00218063800860192002180518008601520021805380086013600218000800860f1e002180368008607a6002183d6800860786002185398008607aa002182b48008608b20021800c80086033e00218525800860ada00218497800860d92002182b8800860312002180dc800860aea002183b081e22001b04070006c01b4078d000980038002614fa000983c7800260bfa000982bb800260ae6000982b7800260ad6000983fe80026065e0009819680026095a0009825580026095200098257800260c2e0009828a800260a260009828780026096a00098259800260012000d82978003609aa000d85418003605f2000d805580036001a0021811280086157600218010800ae0056002f811f800be0486002f812b800be04be002f811d800be048a002f828d800be0e36002f8433800be151e002f84a9800be014a002f814f800be034a002f818b800be11ba002f846f800be1236002f82b2800be0b5e002f83ff800be0492002f838b800be062a002f82b4800be0b66002f8190800be0192002f8103800be0ada002f82b8800be0aea002f82e8800be10de002f83bb800be0b02002f83c6800be1046002f82c4800be147a002f80a682792005704b30015c12d4005704d50015c08940057063d0015c0be4005707fd0015c0cbc005705150015c143c005704b70015c12bc005707970015c17ac0057066f0015c0b7c005708d10015c09b4005704e50015c00ac005f09530017c07ac005f01e10017c1fcc005f01970017c27fc151d002b83fe800ae065e002b826a800ae096a002b8259800ae1576002b8256800ae0956002b84bd800ae0686002b82a4800ae0fc6002b828b800ae0692002b81a2800ae058209cc8010c1ff40043032f0010c1354004304b50010c12cc004302250010c2aec004304b70010c12b4004304ab0010c0bb4004300350010c00f4004308670010c25ec004302450010c0b7c004305eb0010c19bc004306130010c15240043038d0010c0e44004305170010c0b04004309cd01c7400360012000d8297800361506000d817c800360002000d8003800360f1e000d82fe800360aee000d82b9800360ade000d82b580036095e000d82d6800360ac6000d82b080036001a002183ca8008610ce0021801c80086005e0021801a80086007a002181228008605be002181cd80086070a002181db8008609ca002184e8800860c26002185048280a001b00070006c0004001b00090006c14bc001b0a830006c0ee4001b000d0010c1eac004305690010c15b4004305710010c15d40043078f0010c17f4004307fd0010c2b8c004303bf0010c15dc004305730010c15bc0043056b0010c29f40043079d0010c0534004305ad0010c02ac004304b70010c12d4004302290010c017c004306b90010c0714004300210015c19bc005707970015c07840055002183fe800860f1e002182fe800860f56002182b4800860ada0021854480086013a002180558008605f2002181218008604ae0021812f80086047600218122800860736002180528008603f20021801882372001b07fd0006c1e3c001b05fd0006c1eac001b05690006c15b4001b0a890006c15dc001b05730006c15bc001b056b0006c16b4001b05630006c1584001b02f90006c12b4001b04ab0006c12a4001b04af0006c185c001b05150006c12dc001b04b50006c2b84001b00210006c0ed4001b07950006c0794001b02290006c19bc001b02430006c095c001b025f0006c08ec001b01a50006c0364001b00a50006c1c0c1089) (ReplayFast.packedGroup 3 0x19842580066130a001984a98006600420019825b80066096a00198003800660ffa001982bf8006603ca0019833680066150e00198110800660faa001982be8006605260019814780066060e00198197800660a2a001982878006604a20019800c800c608de00318036800c6084e00318215800c607d600318216800c60b02003182c4800c60eee00318072800c60ba2003180e1800c61616003182e1800c605f20031801d800c600660031832e800c6083e003181c9800c6103205f8800cc001c003307fd000cc00240033057f000cc2a1c0033024d000cc09440033084b000cc254c003304b7000cc12d4003301e5000cc19b400330221000cc1f540033057d000cc0a4c0033028f000cc0c1c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84b0018c2614006309530018c0084006300190018c00ac0063002d0018c11a4006304b70018c12d4006300070018c1ff40063057f0018c07940063066d0018c2a1c006302210018c1f54006303070018c15f4006305150018c11bc0063006d0018c02bc006304270018c10ac0063042d0018c070c006305810018c162401c900198180800660012) (ReplayFast.packedGroup 0 0x6303010018c00240063))))
def a19 : List (Nat × Nat) := [(4,0xfc0780304146041), (6,0x3c01900ac0518120082031), (12,0x3f01e00ac051827c082031), (16,0x3c01580a304c0104062018), (21,0x3c01580a304f010406201e), (23,0x2000f9066830414609103f817c0a801f), (24,0x3f01e00ac051810406202d), (26,0x1e00ac0518240082031)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b3000dc12ec003704cb000dc1dfc00370629000dc1a140037001b0036c083400db02030036c0acc00db069d0036c1c5400db060b011a4006e0ffa001b80048006e0afa001b82bf8006e096e001b825a8006e000e001b84258006e03ca001b83368006e0522001b81478006e00b6001b80168006e0a7e001b80358006e03da001b82898006e0a1e001b82598006e0976001b83bf8006e0c52001b83428006e0626001b82658006e05ce001b85438006e060e001b800c8006e0442001b83ea8006e0076001b82a38006e0386001b805d8006e12a6001b82568006e0956001b82548006e095e001b830b8006e00da001b82398006e03f6001b82b68006e0ad2001b83d28006e0aca001b82b18006e0ac2001b82cd8006e0b3a001b822a8006e1386001b84b78006e0d4e001b800d8255200db003b0036c0c2c00db00090036c212c00db002d0036c254c00db04b70036c12d400db00070036c1ff400db057f0036c079400db066d0036c0c7400db0a870036c088400db00190036c15f400db032d0036c10ac00db03970036c10d400db00db0036c0e0400db08870404401ae0a22006b8287801ae096a006b8259801ae0c7a006b8344801ae09b20638802dc00ec00b7030b002dc002400b7084b002dc00b400b70953002dc12dc00b704b5002dc001c00b707fd002dc15fc00b701e5002dc19b400b70a87002dc088400b707d5002dc15f400b70293002dc0a3c00b7031d002dc0c1c00b70019002dc0cbc00b7032d002dc196400b7065d002dc0ba400b701d9002dc0a3400b702e7002dc155400b7003d002dc10ac00b70397002dc10d400b700db002dc0e0400b708870404400f60a8e003d80e1800f60172003d805d800f60ffa003d82be800f6065a003d8256800f60956003d8254800f6095e003d830b800f60f1e003d8239800f603f6003d82b6800f60ad2003d82b2800f60ac6003d82cd800f60b3a003d822a800f60e62003d84e1800f60dca003d8353800f608f2003d8240800f60b4a003d808e81ee200770009001dc212c0077002d001dc254c007707fd001dc15fc0077057d001dc12dc007704b5001dc001c007701e5001dc19b400770293001dc0a3c00770a87001dc08840077032f001dc0be400770659001dc07640077028d001dc1554019d002d825b800b6096a002d8003800b60012002d8425800b60ffa002d82bf800b603ca002d8336800b6150e002d8110800b60faa002d82be800b6051e002d818e800b6060e002d800c800b60002002d83c7800b60bfa002d82bb800b60ae6002d82b7800b60ad6002d81dc800b6077e002d83d5800b60ad2002d82b6800b603f6002d8570800b60386002d80e2800b60a8e002d835c800b605f2002d80a6800b60296002d832c800b60f3a002d80ed80eca00330007000cc00240033084b000cc1ff40033057f000cc07940033057d000cc00040033078f000cc17f400330577000cc15cc0033056f000cc15ac003304ad000cc12ac003304a9000cc12bc00330617000cc144c0033050f000cc12dc003304b5000cc12cc00330301000cc19b40033028f000cc0064005b077f0016c139c005b002d001dc0be400770659001dc076c0077003b001ec16b4007b0385001ec2114007b0563001ec00cc007b06ad02cd400ee0012003b8425800ee0032003b83fe800ee0afe003b82be800ee096e003b825a800ee000e003b80f2800ee0602003b8336800ee051e003b8016800ee05f2003b832c800ee03b6003b832e800ee0a1e003b8259800ee0a26003b83bf800ee09ce003b8149800ee150e003b8110800ee065e003b84a9800ee0bf2003b8067800ee09e605548018c1ff40063032f0018c12d4006304b30018c0efc00630abb041f400b60032002d8180800b60a1e002d8259800b6096e002d8289800b60efe002d8273800b6060a002d825d800b60f02002d825a800b6000e002d8004800b61096002d83fe800b60afe002d80f2800b60cda002d8543800b60442002d83ea800b6063a002d8183800b60afa002d8000800b6065e002d8016800c60856003181df800c601b6003184a9800c60c760031855d800c607020031818c800c6107e00318234800c603b600318057800c6100e003180bc800c6063606be8016c12dc005b04b50016c1ff4005b057f0016c0794005b066d0016c2a1c005b02210016c0c1c005b002d0018c070c006301c10018c02bc0063045b0018c1194006304690018c007c006302510018c0eb40063095301b84007e0956001f82568007e0952001f83c98007e0062001f84a98007e12b6001f81d78007e070a001f81cd8007e033e001f800f801ea0063078f0018c17f4006305770018c15cc0063056f0018c15ac006305670018c12ac006304ad0018c12a4006307930018c0e0c006309690018c2594006303730018c067c0063001f003d400b60ffa002d82bf800b60afa002d825b800b6096a002d80f2800b60cda002d8147800b6063a002d8543800b60442002d8183800b6065e002d8196800b6095a002d8255800b60952002d8257800b60c2e002d83c9800b60f1e002d828a800b60a1e002d8259800b603f6002d82b6800b60f4e002d82b4800b60aca002d83d5800b60ac6002d84a9800b60e72002d831d800b61576002d82cd800b60b3a002d8173800b60632002d8234800b608aa002d8057800b60176002d805c800b602f2002d80d6800b6138e002d8398800b60d5e002d8406800b608f2002d8240800b60aea002d8585800b60f72002d83d0800b60bf2002d83bb800b601ae002d808a800b603b6002d8411800b60b4a002d8403800b60cb2002d82ad800b60636002d8108800b6025e002d835f826e2003304b7000cc12d400330007000cc00240033084b000cc1ff40033057f000cc079400330301000cc19b400330a87000cc0884003307d5000cc0c1c0033057d000cc261400330953000cc008400330469000cc0064005b002b0016c00b400630031001dc0f4c007707ad001dc11cc00770569001dc02bc0077056d001dc070c03f5) (ReplayFast.packedGroup 3 0x1b84258006e0ffa001b82bf8006e03ca001b83368006e150e001b81108006e0faa001b818e8006e060e001b800c8006e0afa001b82598006e0a7e001b801d8006e0a8e001b80bc8006e0386001b802d8006e00d6001b80f68006e0036007b831d801ee0632007b8036801ee03f6007b82b6801ee0ad2007b8038801ee11a6007b835e801ee0f5a007b818d8201a00e305150038c109c00e3042d0038c160400e305890072401b60856006d806d81aea0037005b000dc00240037084b000dc00b4003707fd000dc14fc0037006b000dc07b40037057d000dc15fc003704b7000dc12d400370007000dc07940037066d000dc0a440037028f000dc2a1c00370221000dc144c0037050f000dc12e40037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57f001dc001c00770a87001dc0c1c007704b7001dc12d40077084b001dc07940077066d001dc0884007707d5001dc15f4007701c3001dc07ec0077056d001dc15a400770179001dc006c0077031d001dc0064007706bd001dc1aec007705db001dc077c007700eb001dc105c007709af01fb4006e005a001b825b8006e096a001b80038006e0012) (ReplayFast.packedGroup 0 0x7707fd001dc00240077))))
def a20 : List (Nat × Nat) := [(12,0xfc078028c082031), (13,0x1f80f006682c0146041), (15,0x2740fe05d02c014609e04e02440fa03e01e00c8050018), (22,0x1f80f005802a0146041), (24,0x3f01980b8058028c0f8028), (29,0x14107e03c01600a303e81c40d0041), (30,0x1fc0e0060028c13809804001f408203e0180080018008), (53,0x1e00c805802a4146088), (54,0x2e00fc078028c10007c03701a009e030), (56,0x17e07f03c014608003e81c009e03e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b82be8026e0f1e009b82fe8026e0aee009b82b98026e0af2009b84058026e012a009b83d38026e0b56009b81d18026e078a009b81fe8026e0ae2009b85448026e1566009b82488026e00f6009b822b8026e0aea009b81b98026e0b46009b84e58026e0416009b80168026e0182009b82a28026e0066009b80c78026e1082038a804ac11cc012b02cb004ac12b4012b04ab004ac12a4012b04af004ac185c012b055f004ac1e3c012b05fd004ac1e4c012b07fd004ac1454012b04b9004ac12dc012b008f004ac209c012b05a7004ac129c012b0565004ac15a4012b056d004ac15c4012b0a89004ac2acc012b0575004ac1534012b058f004ac1744012b0093004ac13bc012b0593004ac0b4c012b0803004ac19e4012b064b004ac12ec012b04cd004ac0c9c012b02e1004ac08e4012b0969004ac1fd4012b05a5004ac045c012b0ab5004ac0464123d009382b88024e0aea009382e88024e0f1e009382fe8024e0ffa009385598024e06220093816b8024e0f16009383248024e0cf2009381708024e0646009382d28024e0fba0093841e8024e0fee0093855a81c1a011f07fd0047c0cbc011f032d0047c1454011f05130047c1444011f04b70047c12bc011f04ad0047c12ac011f01e30047c0b1c011f007b0047c0224011f04ef0047c09bc011f02710047c155c011f05bf014c4022605ae008980ff82b5200f702d3003dc07d4129d0079822a801e601820079805f801e60176007983fe801e608ae007984d2801e6005a0079801d801e613460079800c801e608260079829f8102200b707fd002dc251c00b7001b03dd400ee0ffa003b8289800ee0a22003b8287800ee0f6a003b857d800ee0b32003b858a81fb2005b01470016c014c0da9001b80d68006e032a001b83fe8006e065e001b81968006e0f1e001b82468006e0916001b80688006e002e001b803b81e2200330043000cc04e40dad000f80428003e0116000f80488003e08ce000f80048003e060e000f83fe8003e065a000f82558003e095a000f82548003e0f26000f82578003e07a6000f84c78003e07e2000f81ff8003e08de000f822b8003e1306000f84058003e1036000f81c08003e0862000f81cb8003e0066000f822a8003e13be000f80568003e1012000f805d8003e0182000f800780066133a0019807381a9a001307fd0004c15fc001300010004c212c001307090004c001c001304670004c0024003303e5000cc024c0869000983fe800260afe0009800080026109600098384800260afa0009800c800260126000980048006e0f46001b80b08006e02ba001b8105815b200330473000cc0c1c003307fd000cc15fc00330001000cc212c00330709000cc12ac003304ad000cc12a400330793000cc12e4003304b5000cc12bc0033095f000cc208c00330091000cc022c00330085000cc1ddc003303a9000cc0fcc00330401000cc174400330983000cc20dc00330801000cc0e0c00330399000cc12ec00330033000cc115400330233000cc02b4003302f1000cc02ec003300b9000cc1bd400330891000cc269413190009823980026060e000983fe800260afe0009800080026109600098384800260afa000983c7800260bfa000982bb800260ae6000982b780026096a000980498002614460009843180026012a0009804480026011e000983d1800261292000984a580026106e0009840080026073e000982b68002607120009825d8002610f6000984c1800260ae2000981918002606de000982ba800260066000984238002601e60009805680026038606de8003c12ac000f04ad0003c12a4000f07930003c0eac000f009304ad400060f1e000182fe800060aee000182b9800060ade000182b580006095600018256800060952000183c9800060ffa0001828a800060a1e0001825b80006096a0001800380006000200098004800660afa00198425800660afe001980f2800660032001b800d800b60446002d8113800b60f3a002d81dc800b6077e002d81dd800b60f56002d8237800b6029a002d80e4800b60b02002d82b4800b60ada002d82b8800b61512002d8571800b61566002d8570800b60aea002d82e8800b60b2a002d8414800b60d72002d80e2800b600f2002d81de800b6005a003b8183800ee0bea003b8166800ee12b6003b804a800ee0112003b8047800ee108e003b81cd800ee075e003b81d6800ee01e6003b8267800ee10f6003b819181b7a005b01c90016c1ff4005b057d0016c1e3c005b05fd0016c1eac005b05690016c15b4005b0ae10016c1454005b03bb0016c1604005b0ae30016c143c005b05710016c15d4005b05d10016c1654005b08290016c1ae4005b01c50016c15fc005b04b70016c12d4005b092d0016c07ec005b04650016c0b34005b03ad0016c094c0be9001b800c8006e000e001b80048006e1096001b83fe8006e0afe001b80f28006e0afa001b80008006e0a26001b82878006e096e001b825a8006e0966001b85438006e0cda001b81838006e0442001b818e8006e0faa001b80168006e12a6001b800d800ee0096003b801d8016e0856005b806d8016e082a005b80188016e119a005b825d8016e0efe03d2801dc00b400770009001dc212c00770953001dc006c0077004b001dc12dc007704b5001dc001c007707fd001dc15fc007701e5001dc19b400770a87001dc0884007707d5001dc0c1c00770019001dc15f400770473001dc02c4007701c3001dc00ec00e1004b83fe8012e065e004b825a8012e0966004b81818012e08d2004b855d8012e06ea004b828b80dda0077001b001dc00b4007704b7001dc12d400770007001dc00240077084b001dc1ff40077057f001dc07940077066d001dc2a1c00770221001dc1f540077057d001dc0a4c0077028f001dc0c7400770307001dc00640077032f001dc0cb40077050f001dc12cc00770179001dc295c0077003b0025c0c64009704390025c1a24009706910025c074c009705f90025c1804009709450025c2c2c0097085b0025c04040095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5670007c12b4001f04ab0007c12a4001f04af0007c185c001f05150007c12dc001f00910007c022c001f00850007c003c00f30473003cc026c00f30ac1003cc291400f30ad7003cc0f0c00f303a1003cc2b4400f3056d003cc078c00f3081b003cc022400f3073f003cc13bc00f3009d003cc02b400f30079004fc0fbc013f02db004fc0b3c0c9500798256801e6095600798254801e6095e0079830b801e60f1e007982fe801e60aee007982b9801e60ade007982b5801e60ace0079839f801e60ffa00798571801e608ae00798196801e6064a0079803c8027e1626009f81b88027e0b0a009f810780042013b02f9004ec00cc013b0645004ec07c406e1009b82398026e08ce009b83fe8026e0afe) (ReplayFast.packedGroup 2 0x11704570045c119c011707fd0045c0cb40117078f0045c17f4011701ad0045c2c4c011700170045c054411250079816d801e6059e064a8007c119c001f07fd0007c15fc001f00010007c0024001f02cb0007c0c1c001f084b0007c1c24001f078f0007c17f4001f05770007c15cc001f056f0007c15ac001f))))
def a21 : List (Nat × Nat) := [(0,0x7e03c0146041), (3,0x3f815c0a8051810407e028), (4,0x1fc0fc06002b01500a3040010407e030), (7,0x7e03401800ac054028c10004101f80c005e029), (12,0x9401e40ce03801800bc052024), (13,0x6af0a0828c10007d03c8194082038), (22,0x9601f40d603c01800bc05a024), (29,0x14107c028c10007d03501980c803c01c00c005a029), (37,0x3301600a90518260082039), (45,0xa083e014608003e8194082038), (60,0x3fc1f20f107703781ae0be), (61,0x1fe0d705f02dc14609f), (68,0x3fc1b60be05d82a813e03a), (69,0x19742820a304001f40f205b02080c005a029), (71,0x3fc1dc0d006782f81760b7051827c12203a), (73,0x32e83fc1e20ee06f036c17c0bb051827810007903a013c082038), (74,0xff078834019e0be05d82dc14609104001f409e04101d00e006c01e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3570021c1eb4008704730021c158c008705690021c02c4008705610021c15b4008700c30021c2b740087000f0021c2c7c008700410021c2c74008706d90021c01640087004301054004e0012001380268004e08ce001383fe8004e0afa001382378004e08ae001380588004e017e001380608004e0186001380458004e1636001383c68004e005a00138009801ce0fda0073802d801ce0032003a8009c00240027004d0009c01cc0027056d0009c15a4002705650009c158c002705610009c02140027032500094022e0012008b80268022e00e6008b82b68022e0ad2008b82b28022e0ac6008b82b08022e010a008b82338022e08de008b80588022e0ffa008b83c78022e0ee6008b81b18022e10e2008b83bb8022e162a008b800981fb2010b04670042c11bc010b00b10042c030c010b00c10042c02fc010b04570042c1ff4010b057f0042c15f4010b05150042c144c010b05110042c143c010b00510042c113c010b04530042c11dc010b07730042c0d8c010b03650042c2684010b05810042c1654010b002d0042c0594010b05870042c165c010b00430042c27cc010b06d90042c123c010b00f104994014608ae005183fe80146065a0051858d801460f1a0051841180146005a005180b28014600fa005180288021600820085851880216008600808020c12bc008304ad0020c12ac008304a90020c2c7c0083058b0020c01040db1008183fe80206065e008181968020615160081806982bea00fb07fd003ec0cb400fb06d3003ec10ec1639005383f68014e06c20b1a8009c1ff40027057f0009c0004002702cb0009c00240027004d0009c01cc0027056d0009c15a4002705650009c158c002705610009c119c0027046f0009c02c4002700c10009c02f40027084b0009c1c240027057d0009c12b4002704ab0009c12a4002704af0009c185c0027055f0009c12e4002704b50009c0b6c0027007d0009c014c00270a370009c228c002700410009c202c002702d10009c133c002702550009c092c0027022f0009c169c002707a70009c2a9c002702f10009c004c010307290040c24c4010309550040c03bc0d8d005382338014e08de005380588014e035a005380618014e017e0053822b8014e0ffa005382be8014e00020053818f8014e065a0053817d8014e13e6005383ad8014e1476005383a88014e06320053830d8014e00a600818334802060b760081818d80206111e042e803ec01cc00fb056d003ec15a400fb0565003ec158c00fb0561003ec119c00fb046f003ec02c400fb00c3003ec02fc00fb0457003ec1ff400fb057d003ec000400fb032d003ec144c00fb050f003ec058c00fb0043003ec27cc00fb06d9003ec28c400fb0751003ec0c6400fb0b1f003ec19a400fb035b003ec14fc0c5d00738233801ce08de00738058801ce038600738060801ce017e0073822b801ce0ffa007382bf801ce0afa00738000801ce0f1e007382fe801ce0a2600738287801ce0ae2007382ba801ce0ba2007383bb801ce0f1a00738016801ce03f600738041801ce041600738165801ce0fda00738021801ce05b6007384f9801ce0ea20073818c801ce112600738334801ce0616062e8026c1ff4009b057f0026c0004009b084b0026c1c24009b057d0026c1e3c009b05fd0026c15dc009b05730026c15bc009b056b0026c12bc009b04ad0026c12ac009b04a90026c1e74009b03bf0026c16b4009b03bb0026c1eac009b03550026c11bc009b05630026c15a4009b05610026c15b4009b0add0026c2b8c009b0b1f0026c003c009b00250026c0eb4009b00330026c116c009b045f0026c11ac009b03bd0026c013c009b01fb0026c06f4009b01bf0026c00b4009b06b70026c1b64009b020b0026c0144009b004d02c54013e0ffa004f83c78013e0bfa004f83d58013e0ad2004f82b68013e1512004f828a8013e095e004f81658013e0a9a004f816d8013e1016004f81688013e0496004f833b8013e075e004f81938013e009e0073835b801ce0102007c8019c1ff40067057d0019c003c0067078f0019c17f400670add0019c2c7c0067046f0019c12bc006704ad0019c12ac006704a90019c02c4006709310019c030c006700510019c014c006706d90019c162c0067004d01054009608de0025823280096127a00258061802c2001f01630007c057c0415000983fe800260afe0009800080026109600098384800260f1e000982fe800260aee000982b9800260ade00098183800260012000f81658003e001e002581d5800960f560025804880096010a002585658009607360025804780eba001f00090007c1ff4001f057f0007c0004001f084b0007c1c24001f04ab0007c12b4001f04a90007c1e4c001f04670007c003c004b07a30012c2584004b03c10012c15b4004b04730012c15c4004b05750012c1744004b07770012c00cc004b039f0012c009400e7043d0039c02b400e7008301f1400ce0a2a00338257800ce0ffa003382bf800ce0e12003384a4800ce0a9a00338239800ce0f46003382b6800ce08ce00338165800ce060e003383c7800ce0bfa003382bb800ce0ae6003380f1800ce00e600338277800ce0066008b80568022e0106008b81f18022e05b6008b84058022e0c92008b816b82b02010701ad0041c0304010704570041c1ff40107032d0041c1e3c010705fd0041c129c01070b130041c224c0107084f0532400ce060e0033817c800ce0c82003380fe800ce03fe003381c4800ce07b200338564800ce0066008380418022e1306036e8039c1e8c00e7056d0039c15c400e705750039c115c00e705150039c12bc00e707fd0039c15fc00e709490039c153400e704730039c252c00e704670039c0b2c00e703070039c1e3c00e705fd0039c15dc00e705730039c1e1400e7007b0039c0f5c00e70ac10039c206c00e703890039c01e400e703e30039c129c00e709090039c082c00e7008b0039c051c00e701a10039c02b400e700170039c22c400e708b30039c06d400e70073004dc1d3c1125) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5650022c158c008b05610022c115c008b094d0022c0d64008b04af0022c12b4008b04ab0022c12a4008b00490022c011c008b058b0022c1edc008b080b0022c0b44008b024b0022c1894008b03d90022c0c9c1239004383c78010e0bfa004382bb8010e0ae6004382b78010e0b62004382b28010e0ac6004382b08010e08ae004383d18010e0ada004381ac8010e0ffa004381968010e028e004384e98010e0daa0043852e8010e07b2004382518010e106a0043833e8010e01d2004384498010e0ea2004380228010e0f6e004381258202a002700090009c1ff40027057d0009c1e3c002705fd0009c15dc002705730009c15bc0027056b0009c0134002704670009c004c008703d30021c16bc0087) (ReplayFast.packedGroup 1 0x22c1454008b07a30022c15b4008b05710022c15d4008b05d10022c1ddc008b05830022c0ca4008b078f0022c17f4008b05770022c15cc008b056f0022c16c4008b))))
def a22 : List (Nat × Nat) := [(4,0x1f80d006002b01500a3040010407e030), (7,0x65d05181bc09e02f), (9,0x1f80d006002b01500a3040010406002f), (18,0x30015c08003901b80c804101f00dc06002f016804801c004), (25,0x32e96001800a3040010407c03801800bc05a012), (32,0x2c004b814606e02780f806002f0148048014004), (33,0xbe04b02500ff07c82b814608003e81ac07803801800b805a029), (34,0x13a09604001fe0f9077037815c0a3039019c07c03001700b4052027), (39,0x7f83e41e20cf05b82a014606e01f00f006403001780b405000e), (40,0x2c004b825812807f03f014604f01f00f007003001780b4052012), (41,0x12e07c028c0f004f01f00c005e029), (62,0xb0012e096028c0dc04f01f00f006002f01680a8048012), (64,0x5181a80cc005), (65,0x19742820a304001f40f203c01c00c005a029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1426 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1426 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1426 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1426 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1426 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1426 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1426 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1426 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1426 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1426 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1426 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1426 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1426 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1426 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1426 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1426 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1426 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1426 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1426 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1426 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1426 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1426 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1426 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1426 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1426 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1426 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1426 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1426 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1426 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1426 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1426 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1426 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1426 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1426 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1426 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1426 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1426 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1426 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1426 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1426 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1426 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1426 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1426 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1426 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1426 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1426 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1426 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1426 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1426 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1426 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1426 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1426 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1426 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1426 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1426 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1426 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1426 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1426 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1426 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1426 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1426 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1426 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1426 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1426 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1426 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1426 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1426 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1426 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1426 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1426 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1426 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1426 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1426 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1426 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1426 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1426 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1426 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1426 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1426 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1426 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1426 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1426 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1426 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1426 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1426 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1426 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1426 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1426 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1426 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1426 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1426 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1426 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1426 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1426 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1426 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1426 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1426 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1426 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1426 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1426 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1426 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1426 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1426 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1426 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1426 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1426 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1426 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1426 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1426 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1426 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1426 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1426 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1426 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1426 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1426 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1426 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1426 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1426 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1426 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1426 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1426 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1426 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1426 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1426 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1426 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1426 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1426 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1426 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1426 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1426 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1426 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1426 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1426 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1426 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1426 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1426 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1426 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1426 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1426 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1426 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1426 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1426 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1426 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1426 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1426 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 17, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1426 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9297) : outRef i%2≠0 → outRef i/2<1426 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he73_109 : i<6976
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
        · by_cases he100_104 : i<6656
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
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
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
    · by_cases he109_127 : i<8128
      · by_cases he109_118 : i<7552
        · by_cases he109_113 : i<7232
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
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
        · by_cases he118_122 : i<7808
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
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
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
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
      · by_cases he127_136 : i<8704
        · by_cases he127_131 : i<8384
          · by_cases he127_129 : i<8256
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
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
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9297 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9297 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9297 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9297 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9297 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9297 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9297 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9297 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9297 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9297 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9297 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9297 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9297 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9297 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9297 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9297 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9297 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9297 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9297 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9297 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9297 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9297 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 18, newAt (1408+i.val)<9297 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1426) : newAt i<9297 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
