import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1688f7d16bce60397c5b540885b439ac59a39a85aa3d8a1ae864e1563668ed20a44ecd3b26154368016f366416d365cd963158582237c54029a8561158089c2db056b14c0a4929221330a0427f253c94e09fa15184ca121058815f0fcc151053026709903e60f7c3de03380cd082013b else (if page < 2 then 0xf503db0f64410562440e55cd56d0ccc33250ec330879d42d040943f040143a03f543250c21dd87561cb87021b1865a18985d21592f48bd341d0bf62f550b63110c4f2de902d2e2903f46f0b8287521ca24b0eb324d89623b6895b257a1c986bcd7b1ce476e369c76684d85c1168ce7f else 0x86d615e5721051413904f566505041a159b418d596566213e3e6d51c3a854b63a596be3a5ce9f3a7a1ea87821d8873a19a86321778574c6831a95c356fd5c12e68bae2e655862ea95122a0d50d87f1623241090a24255f4243160b17605cf52a05d2542c5d5175156e528d5068736199)) else (if page < 5 then (if page < 4 then 0x674d9cd678580667559d067398026525945643d90d64098fd63f17fa5fdd7f661a98694f6d3dc4f7d3dd4f813e34f793e188f223b88e622f87ba1c886e219e864223a88e222e87b61e3876e1d188d52bc4aed2c058f223788b61ec878a23285b11c747351d058516dc88b21eb87661cf else 0x47791d64765c7378811dc6c5db156c95e476ca5e4f6c49ea06c89e167861e817a0de7a65dd9767a1197579fd97365c9e7b6449dec786989e627589c783d89b6b0dd5b72d1ac76b5dc6b71a9c6c73d5cf773bd96473c596371b988a719d8887191c63621daf9640d8f368e9a4e6901a3c) else (if page < 6 then 0x7509d40736dce273660346d15b446cfa02d6d0605568dd56156d19ee7ff2046810591c7fe9ff87fc98a6629600d511d446514144e5131d8a504d4155041d6975b9ed57599d727b61d677cbdd6c7b49d717cb9f7c49b927449bd2c573fdcfc4b392c74b29cfe4b31f31716917f46191d4 else 0x43e906f3e78ee23a88db03590c752ec4967244c7741c1c5dd104c33708bc1047f85fe2843dfe67fa21107fa60e3844611e7f15fa87e31f967e660c684160b77cf1f3e82b60f77b99ee5820a07e82021077addec081b1ebc83a610079a9e7180f5e7080f1e6f80ee0f1760e0777609d3a))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x141450c13ec4fd13784d113144ab12a84a9128448e123448c121447c11ac46a11a446c119c4651190463117c45d1144450115444e110843a10e443d10d843310bc42b7fb94235e597895e0976f5db17545d3d7365c356ff5bd16e75b7569c598164b58b1600573946b4d493094851110 else 0x2af8abb2ae8ab62ac4aae2ab0aa92a90a9e2a74a9c28aca2728c8a1c2868a0128009f327b09c026f89bb26c099d25e497725d496c21a4874218084d2110842210083920dc83020108031fe07f61fd07f11fa87e21f847d91f407cf1ec07ae1eb07a21df149651d522a44e50133cbc508) else (if page < 10 then 0x489d22244d512e44a511d402d00a405100e4004fff3fa8fe83f74fdb3f64fd53f4cfd13f38fc23efcf4f3c74f123bf0ef138e4e3638bce17383ce0537f4dfa376cdd13708d0f33a0cb82d10b402cfcb4c2d0cb362cd0b3a2c84b1f2c54b0b2c1cad42b4cad22b58ad02b34acc2b08ac0 else 0x57cc68357ed5f657c80ae4beca793e11288480c8fc3a2d1a43a211a21c18d634c1cd5e484510c44280f735680f535580f43550cca32b0c9e32740e81be86f403946f2186460a096825704f40f605a814389f97565d7d73d5c7171854e953153f14fe53c148d51d147351c947051b5353)) else (if page < 13 then (if page < 12 then 0x7985f2b7329e5c7ca9c327139dfc7111c4877e1df77d81c4677d9f177c5582d77c582c77bdc3d6e7db8a652d87d61b182e60297fe5fd595e620d872604d7ff5fc95f957f55fc5d30edd3b814d13b796ef36ad46a5b5cd6235854415af56d85b0d4ce51987711c0d44050f870457d543d else 0x5f0d7a01c50c2d6d78d751f5cc294280e087155ab45e71fd6528a0ed83b211a8451e8e8405e2583d60f277e60098021dd183ce0e8839204a741a0a6712e0078019c4c82620056e01c1e70660c5829dc17827609982557eb5081d337abdd2974c9f7874b5eab7dddcd27989cc47d8dcd1) else (if page < 14 then 0x5bb0031012d49b5d8175d5d917385cdd7397f215607dd52837ca119c5e1d77f89fe27889c226f89ba26c89ae26a89a6268899e26689922635dd00365269cc846143a57fbdf417d0ddd077044547e4c3877749b7f24c1c0968ae06980e8e3e2f7cbce1c49b2a2fe412780ad7be70cddc5 else 0x3324a6f63c16df89c95935c39dbe31d9055241c0063ca1dc361359805ec807030d5dcf7bfd87c79657cc5efc0402fc4b6064f985f828e0d63260c97003801400686dc1b5c6d61b546d91b4c6d8465d0163d70e404f312802a40c9c326ca3b21e96cd5b516ba5ae550310546085c4172c)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0xe8501c771d7bd5e692f75f08e033775ef64878fc90ec9e6c545e09189d18ed71294515f897f0612d84c28f487c2a4975b640585578217a168b194f68c1fb368a57a757f814500c9ca4580611729615fa3fc0bf557fd98466c981064e0bfe845907178490944b916a9564998866250a5 else (if page < 17 then 0x62a598562a18ad7c01efe7d597986315a767ed5fb67ee1a186849a13687d8d4775a02478d5e346a0205166e19b566d1de15ea5e987a59e8d66dd78641d583c75f499e708627b473015b7fa94016ea03c377951df7089dc90e104af5e95dce01b9b7e5ecd7d5815ddc676f5f1d4b3d1f8 else 0x1aec2cb0629a041201b31608d8b8602d0c760cdf950471f987d35f8f631d8c86859c2b6669d477515ec27529c5f7f2599d6661fca7f31d4863598df63718d57825deb79dde2682c1f5f7d65f5558f9ceb7ed20d07e81fa57e8a02163001dd68558aa689da288211efc767d8c263058b3)) else (if page < 20 then (if page < 19 then 0x64d585e5fa192e82f1858615a0947e4870f6338bd12f690a95f999f7772109641251ec7a9415381602766190f2938241ee47d08334bb92e60ec40420014c2c56dcc2f30a8d1e34d82f147c11f7060d31e4c7c3750e203ac427d5b842990a2428c36e0ea83bc0671ef90a9c1b01a819fe else 0x3fb4fef5a34b237b34ce7603d83f50652df35cd07046500e222086e83e2d3137bcde677ae9f5d76881556c6189a6508deb6b81e0a4fd595c721d8ba663d81b636d89468b99597428bff06e1b1c08d523a58b9144581c236047520d2739a9e7cf5e447d9c80c7921d287c99f25616de0b) else (if page < 21 then 0x565405700b5b5670b1e4b3464d7603686993715744055e27c774cbd46da1dbf4641dca5f0569e37b8d402ecde517a8c59915f169f575955a3fb9ef766701890e5cd740bb47174c84bb43ec501754115053d78e4255a53ce4a09199000149d2a456053725d2e22bd5d57e25f9a47242d1 else 0x67d8c326c20a3f6d6db016635b486c0998c36a01f53b6c5137295c5025e877d1e507b13729558595db4a5a3c5e01575ddf76ecdb4021d3855ad41f85120b067081b5036d547621e181972f58212875b4e074d5d389e41ac78e995f46b128e017005f15c806a0b218da5a99b675681830))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x3657de5ed17b501ccf7455180fa3db48984f8807d6da9a24639154950699a2065d57977117dc1b88ddc75741ca6d1c8b54c69c5e46e172b43280d46e1c7690328b3135dd6a7315509728603b86a1db006bf9aff67e1e0c31ca275346869a6c356d130d12e05be81a84ba5afc6a19a88 else 0x5dcd7211159c9711b443e33587b525f879a790dcc05c7c5115c9cb5628e5f144425b5301546ca5f64b4e41fcb4d3d65b495e790730ee873741c97e75f581ab01803a223f83b00df41e95ef004667d53124a4c19d171129409d05cb46e9dbc0a843950f2810d0dd0e6e03848fa473c5a9) else (if page < 25 then 0x5e8554009c6a906c426b29388752ce13701f68a8f15958733fe4f404bb154034a473a44e1285239d1ca47a46c114891e828c58dd2b154f26c1db0b2d2cf544d75cc12cbce29380897b65b07fa21cd68454009e72c048be4ab0e52495c1e07ab1b0e62400a702980a1027c0a802800a9 else 0x4ccd7d85ac0e7d5f817df6da4d684444db14b855442d90459776120b60c50835ad105a5640bde079008378b1b735ab12790d197b05ed97e577010a449dc34529402f56dc5b720f005ab29719b026a501a6d35b4f3a41019016d25a3a3c8ff6db454c6db03937708e450649b4c166cc02)) else (if page < 28 then (if page < 27 then 0x709489f5fc4dc40f3962424003ad60380495c45c275f4a0a05f757232e598ee61294ee66c5b6b54094295520be551297ce2f912555edd44901d8e3a6bb55452f81b6e4cd17aa40600350f051695f857cd42197cb5f5d087305954c5ec580c794103c485501b30507935f296b15ee1345 else 0x5b29b06177c1960d7c8c061060ee49757d34cfd271307daef828534025fcc1a61012d76dd5b74305ddcd7731b706dbcbe34371ecc779def443790ea77558e243750b74999339231d1e54b74e610d11570580841239bd6cb772d1e605787a025b4b425d340996a348b00799afd3188ee3) else (if page < 29 then 0x78c52544edd7da5c6909e5b19c365f19dd45d143d10d59cd06b11efa54220ae4204e7b6aec7360dad0e6765db2e7181d3174c1d2b73b1c905818c0415d98af3ac4c230e19c2843a06c07bc83696b2d0fd01513d9396ca7d228a0a22f417db65c48c1808071d315d7c835f10793ec9603 else 0x8a055e36a3d2564321d705c21ec822148f6757c8aa6ae9d6468d57071ff5a7838ddc236210bcb5ca9ab67581d574095e605509d15)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3f0be76c447478c8836518047be50f51168c89d248c885fd8c89e0e7bada1b8c89253310458e431593102a981435e186a8c88c348c881a4000418b6df9e1231203670d3074175745fe51094400ec12ea30c8603180803d606c39f5394c99684143e51045fc382543f038834914bc5eb else (if page < 2 then 0x8c890a10f0a3228c8a3228c8865a486d06b0dc17ad5f2d2438c8a3227f3232203fa0bd8c8a0188c8a32249923228c8a3228c89dc530423228c8a3223fbe3224d613840a0109b2f19e2343f4b90537632210284c931e858541a458431c1ec732794df4c851f71efd7fb115409e0144c11 else 0x60ddc0b8c8a3228c8a3228c8a3228c89778302e322098e322402936d8c889378c884d68c8a3221cda3228c8a3228c8a3228c8a3228c8843d4072322539e3223d0e3228c8a322368cc1d8c892171ea8c68196d3638c8a3226f7164e8c8806031cc0ab4281862538c6040174bfd80f83e4)) else (if page < 5 then (if page < 4 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a32208e232286114528c8922b4d9632280923228c88dc25128c715c9e322111a3228c8a3228c8a3228c884768c8a3225dd4e278c8a3228c8a3228c89e678c8a32248fa3228c8a322303a322 else 0x8c8a3228c8a322782a3228c899ad8c8a3228c8a322018a3228c8a3228c8a3228c8986b4ae232260fd83a8c89c5e8c8a3228c8a3228c89a838c898244ad5a578c89f7b72e23228c898178c88c4a818a32227cd8518c8a3228c899538c898478c89fbf8c8a058604a3228c8843b8c8a322) else (if page < 6 then 0x5e4e3228c884998c8a3228c89b138c8a3228c8a3228c8a32261a23228c8a3228c8a3228c8938047da3228c8a3228c89b0468247c460ed82e3385866338a3228c8a3228c8a3228c8a3228c8a3228c88ac34d2e322584d9608c88ac22b121858c8a3228c8a3228c8a3227bce11d6471f6d else 0x8c8a3228c8a3228c8a3228c8a3228c8a32265da3228c8a3228c8a3228c8a3227cfa11c8c8a3227f0a3228c8984a8c8a3228c8a3228c8a3228c8a3228c8a3228c88c0f8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a32277623226342322))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322701e3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3227b2e3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c89c068c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322) else (if page < 10 then 0x8c8a3227b31bff8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3226a063228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a32203b23228c8a3228c8a3228c8a3228c8a3228c8a3228c898468c8a32279f23228c8a3228c8a3228c8a3228c8a3227006322)) else (if page < 13 then (if page < 12 then 0x4ad20468c8a32260fa3228c8a3228c8a3228c8a3228c8a32260623228c8a3228c8a3228c8a3228c8a322606a322663a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3223f5e3228c896058c8a3228c889388c8a3228c8a3228c8a3228c888f0318e3228c8a3228c8a3228c8a322 else 0x8309be48c8a3228c8a3228c8a3228c8a3222dfe3223e918cf60e23228c8a3228c8a3228c8a3227dd23228c8a3228c89f738c8a3228c8a3228c8a3226d2197322c58394b5db7f8c8a3228c8a3228c898ce60be3227a263228c8a3228c8a3227f563228c8a32261863228c8a3226151855) else (if page < 14 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c883928c8a3228c8a322492186c619581e8c88309605a3228c8a3228c8a3228c8a3228c8a3228c898598c8a3228c88b807e21edd else 0x8c8a3225be23228c8a3228c895738c8a3228c8a3228c88b8b6fe5bf87f163228c88a6f8c88a1b8c88b3460f63228c8a3228c895cc6f798328c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228669be018163228c8a3228c8a3228c8a3228c8a3228c8a322)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x8c8a3223e2d6ca8c89e6260ae322607e3228c8a3228c8a3228c8a3228c89bda8c8a3226f763226f7d6128c8a32240f51218c8a3228c88e0f8c899d68c8a32247b16478c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c888a38c8a3228c8a3228c8a322 else (if page < 17 then 0x8c8a3228c8a3228c8a3228c887c21ea23228c8a3228c8a32226ae3221f823228c88b7e572a3223e813c38c8a3228c8a3228c88a4f4fadbe12d8a3228c8a3224f59f2c8c8a3228c8a3228c8a3228c8a3228c8a3228c8880939d63222b04e4f8c8a32226b88ab8c8882a41223228c8a322 else 0x8c8a322164e3228c8a3228c8a3228c8a3228c8a3228c8a3228c8852d8c8a322693a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c89b9a8c8a322276a3228c8a322292a3228c8a322)) else (if page < 20 then (if page < 19 then 0x8c8a3228c8a3226a1232232e23226c523226c55bc08c8a3226ed9a826ece3228c89bb58c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3226c5a3228c8a3228c8a3228c8a3228c8a3228c8a3226ed23228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x616e3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c89df48c88af88c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3222d8e3228c8a3228c89abb8c8a32255963228c8a322) else (if page < 21 then 0x8c8a3228c8a3228c8a3228c8a3228c8985f56e185e8c8a3224eae322700d4b752d8c197d1e3228c8a3228c8a3228c8a3228c8a3228c88a6456ee3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322389a3228c8a3228c8a3228c8a3228c89bfd else 0x60d23228c8a3228c898338c8a32260c63228c8a3228c8a3228c8a32260c127561740788c891bf3a118588c895b74e7632270223224e70c1f8c8a3228c8a3228c89bfa8c8a32256ea3228c8a322609584b8c898488c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c898566182322))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x61712bc26c1c058c898505581ff181e1b9e7029fd170263228c896978c8a3228c8a32223dc04a8c89852433a3228c8a32255d23228c8a3228c8a3228c8a3228c89bfe8c8a3228c8a32265d232232a585a61d18cd612632211c23228c8984c8c8a3228c8a3221f055b68c892b356f982c else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c887a6) else (if page < 25 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322)) else (if page < 28 then (if page < 27 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322) else (if page < 29 then 0x8c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322 else 0x23228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a3228c8a322)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x8203101480478810406202d820310168047880c405a0298203101680a7880c405e011e204101880be080c405e011e203101780a7101780a40230406202f014e202f0168046080c405e02d9784a65e11f978447101780ac04fac07602f015f602f015802f580ec05a02bec05e02d015ca42239c06e02f013ee02f013801f380dc052027dc052027003e701780a404fb80bc05202781030810404384082021008e1020808403304042019008e1020808403b8404201d008c101080740230404201d00ce1020808403f8404201f008c201f00c80470808403e01d8202100f80763610dec03e01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005c6422317086c5c213b807c02e007f806402e0079e02f00f803e780bc01e007bc03e00f003cf017803c0177807c01e00b9e02f008803e7807c02200fbc03e011007da0110068017a0110068016900c804401348044012007,0xaa80a7a0a4c0a1e09f009c2099409660938090a08dd08af08820854083e0828081207e507b7078a075c072f071906eb06be069006630635060805d905ab057d054f052104f304c504970469043b040e03e003b2039c036f0342031402e702bb02a5028f0279024c022001f201c401970169013c010e00e000b30086005a002d0000) else (if page < 2 then (0x14e03701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d9e05f027803f3c0de05f027e7814409e00fcf037814409f9e05f028813f6813408a00dba04d02280376817409a0459a04b022803692141b20510248117140aa045002e281940aa045c5026811400b8a055026811714092045002e28194092045c502a812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f00700300104081040720318203d01880870408203f010fe03b017807ff01d80dc05ffc08203f00fff02080fc05ffc08203f01bc101f80ec03f3b09bcec25f3a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c80357607b01d806eec0f603b015dd80ec05601bbb01e80ec03737097cdc2533605b01d807c03801b80c804d3605b01d807c03801b80c802d6e07701b805edc0ee037013db80dc04e01798843788104062011e2031014804788104062029,0xce90c850c210bbd0b8e0b5f0b300b010ad20aa40a760a480a1a0a0409d609a709780949091a08eb08bc088d08770861084b0835081f080907f307dd07c7076306ff069b063705d305a405760547051a04ed04bf049104630435041f040903a5034102dd02ae027f02500221020b01f50191012d00fe00cf00a0008a005c002e0000) else (0x2e2129b88447881bc0d2051fe06f02780bf7819c09e02fde06b02780bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce02fe206f033813f881bc0d604fb68437e81c40da02dfa0710368137c81c40d2029f2071034812748194092029f207103481974819c092029f206903380a7881a40ce029b08506c213bb084dec212fb0847ec211db08466c2111c205902880870817c0a202181030817c0a3840be059028e102f81740a3fc0be04f00fff030817c03f840be04f00fff030817c09f840be05700ffd030817409b840ba05500ee102e815409b590a3c081e40c2059f20590248067c81640aa019c205902a8067c81840b2055f205902b8067c81840b2057e2061028804708144092011e206102881270814409a011e206102881378814409e011c20510278047881840a204fc205102781270814409e04da784be9e11f,0xa320a1c0a0609d809aa097c094e092008f208c408960868083a080c07f607c8079a076c073e071006e206b4068606580642062c0616060005ea05d405be05a8057a054c051d04ef04c1049304650437040903db03ad037f0351033b030c02de02b002820254022601f801ca019c016e0140011200e400b60088005a002c00160000))) else (if page < 5 then (if page < 4 then (0xb1056824411b4209d04882373415a09d046d6827411a085cd056824411b9a09d0488236b413a091046ce824411a085ad04e82341173a091046822f64192099044e482a4132089c90548244113920990488226a4132091044d48264112085a9048822410b320910448216a4122089043cc8244112087810388184083020790308106040f2071020c081f40c20418103e81c40830207d03c8106040fe061020c081fc0e2041bf85f6fe179bf85c6fe161bf8506fe12dbf84a6fe11fbf8476fa179be85c6fa161be8506fa13bbe84defa12fbd85b7f81ec0d603bfa07b03580eff81f40f603bfe07d03d816ef2171bc8586f2141bc84eeee169bb845ff81dc0ae037f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e2141b884dee212f,0x91408e508b608870858082907fa07cb079c076d073e070f06e006b106820653062405f505c6059705680539050a04db04ac047d044e041f03f003da03c403ae03980382036c03560340032a031402fe02e802d202bc02a60290027a024c021e01f001c201ac01960180016a0154013e011000e200b4008600580042002c00160000) else (0xf705f82dc06f7e0b704b80defc16e0a701bdf82dc14e097f705c82dc14f7e0b905b80dfc41620a9048e082c4152091f105882b4123e20b105682a7c41620af048f882c415e0a9b105782a4123e20b105782b6c415e0ad048df82bc1560a7bf05882bc14f7e0b105782aefc1760af055d882bc15a0abeb05d82ac117d60af055822fac1760af055dd82bc15608beb05d82b4157760ad055822ebc15a0ab045dd82bc15a0abe90548294113620a90538296fc16e0af053db82bc14e087e7054829c10f6e0a9053821f9c15e0a9053d782a414e087a104e8264123c20c1050827f0414209f04cd0827c132091a104f8274123be09f04d825efc13e09b04bdf828413e097bf050827c1377e0bb04f826e8413e09d04ddd827413608bdb04f82741373e09d04d822efc16e09f04bdb827c12e087d705b826412f6e09904b821f5c13e09904bdb827c1320979f04c825c10fa20b1050824744162091044d8824411a089a104f824411f9e0af04f823f3c15e091047e7827c12208f,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x3f41c20dd04efe83741b609df906c8324133f20e106c8267641ae0c904cfc83641ae0c9f1068833c123c20d106782474419e0c9048f8834419e0c9d10678334123e20d10678337b81bc0d0067832818c08eee06f034019e0ca063013bbc1a20cf027e8833418a08ddd066832c18bd60db067832fac19e0cd065ec832418a089e906c832418bd20d10648317a41920c7062f3833c18e087d7067831c10fae0cf064831f9418a085022ea831410a045e506a831408baa0cd0628117541920c5022c001820be05e02e01600a0808304162041808304172041c105c82c4083fe0bf057827ffc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d827ffc17e0bb057df82ec15e09fff05f82ec16f7e0bb05b827efc1760b7057e082fc17609fc105f82ec16ffe0fb05f82eef81780bb05902a813403afa05f02f01760b204d00ebe81780bb05902a813403abb055826c077f60bb055826eec1660ab04dfd82fc17603bbf05d826c0777e0bb05580eefc1760ab04ddf82f417603bff07b82fc16fec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc16409601b5b829c12e037,0xd220cf30cc40c950c660c370c080bd90baa0b7b0b4c0b1d0aee0a980a420a1309e409b509860957092808f908ca089b086c083d080e07df07b007810752072306cc069c066c063d060e05df05b005810552052304f404c5049604670438040903da0384032e02d802a9027a024b021c01ed01be018f0160013100db0085002f0000) else (0x5880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e6c037320199700bca8056440231e00f8d006c480261400b0107c83841830107e83841830107e83e41e30107f83c41830107f83e41830107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f3fe0fb07b82fff41da0dd05efe83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb06dff83f41f60ebf907b83a41b3fe0f707382dffc1f20f705bff83e41ee0d7ff07c83dc1cffe0ef06782bfc41de0cf057ff83c41de0cff1077839c19fe20ef075833e020fd07883b7c41da0cd056fe83c41da0adfd07883b419be20ed07282b7f41e20ed072fe83c41da0ebf10748324153f20f107482a7e41e20e9064fc83a41ce0a9f9074839c193e20e907382a7c41d20e7064fc83c41d20e7ff06f833c13ffe0df06d833f841be0cf04ffe837419a09d,0x9f709e209cd09b809a3098e09790964094f093a0925091008fb08e608d108bc08a70892087d084d081d07ed07bd078d075d072d06fd06cd069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1fc0f804801f80f0010fe07982400fc010fe07802400fc0700087983c01200700087c03301200780260043301900900260120021e00c004801c0080010fe05702400fc02e0087e02b812007c0170043e015c09003c00b8021800ae048010005c010fe05402400fc0280087e02a012007c0140043e015009003c00a0021800a80480100050010fe04801f8046010fe04f02400fc01e0087e027812007c00f0043e013c09003c0078021e609e0480078021e009e04801c003c010ce04f024009c01e00866027812004c00f00432013c09002400780215c09e04800b803c010a804f024005001e0087e027012007c00e0043e013809003c0070021e609c0480070021e009c04801c00380109e04e024003c01c0087f026012007e00c0043f013009003e0060021e60980480060021e009804801c0030010cc04c024009801800857026012002e00c00427813009000f0060021c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05dd902cea8157440a38e047bf01fde80f6e407366033,0xcad0c640c280bdf0ba30b5a0b110ac80a7f0a3609ed09a4095b091208c90880084407fb07b20769072d06e4069b0652060905c00577052e04e504a90460041703ce03850349030002b7026e0225020f01f901e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1e00ac04f01c005801ecc056027809802c00f6402b013c048016007ab815809e01700b003dfc0a804f01f805001ef805402780f002800f7802a013c070014007b3015009e02600a003d5c0a804f00b805001efe04f01f804601ef804f01e004601ef004f01c004601efe07e02700fc07c00e7f03e013807e03c0073f81e609c03f0073f81e009c03f01c0039f00f004e01e00e001cfe06602700fc04c00e7e033013807c0260073f819009c03f0120039980c804e013009001cfe05702700fc02e00e7c02b81380780170073c015c09c03800b8039fc0ac04e01f805801cfe05402700fc02800e7f027813807e00f0073e013c09c03c0078039e009e04e01c003c01cae04f027005c01e00e7f03e013007e03c0063f81e609803f0063f81e009803f01c0031fc0ce04c01f809c018fe06602600fc04c00c7c03301300780260063c01980980380130031f00c804c01e0090018f006402600e004800c66032013004c02400633016c09802600d8031900b604c012006c018fe05702600fc02e00c7c02b81300780170063c015c09803800b8031980ae04c013005c018fe05602600fc02c00c6602b013004c01600632015809802400b0031fc0a804c01f8050018cc054026009802800c6402a01300480140063f813c09803f0078031f009e04c01e003c018f004f02600e001e00c57027813002e00f00627813809800f0070031f80c804981f0091980c80498130091900ba0498120075980b6049813006dfc0ae04981f805d980ac0498130059fc0fc04801f80f8010,0x11b11168111f10d6108d10440ffb0fb20f690f200ee40ea80e6c0e230dda0d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08d20889084007f707ae0765071c06d3068a064105f805af0566051d04d4048b044203f903b00367031e02d5028c024301fa01b10175013900fd00c1008500490000)) else (if page < 10 then (0x7c032017407802400eb301900ba0260120075f00cc05b01e0098036f806402d80f004801b66032016c04c02400db301800b6026010006dfc0f805701f80f002efc07c02b80f80780177f03cc15c07e0177c03cc15c0780177f03c015c07e03800bbe01e00ae03c01c005dfc0ce05701f809c02ef806702b80f004e0177f033015c07e02600bbe01980ae03c013005de00cc05701c009802efe06402b80fc0480177c032015c07802400bbc01900ae038012005d980c8057013009002ef006002b80e004001766030015c04c02000bbf81f00ac03f01e0059980c8056013009002ccc06002b00980400166602d815804c01b00b3f815c0ac03f00b8059fc0fc05401f80f8028fe07c02a00fc0780147f03c015007e03800a3f81980a803f0130051fc0c805401f8090028cc06402a009804801478030015007002000a3301800a80260100051fc0ae05401f805c028c005702a008002e0147f02b015007e01600a3f81f007e03c008f3019004c024008ff815807e016008ff81f809e03f01f003dfc0f804f01f80f001efc07c02780f807800f7f03cc13c07e00f7c03cc13c07800f7f03c013c07e038007be01e009e03c01c003de60f004f01c003dfc0ce04f01f809c01ef806702780f004e00f7c033013c078026007be019009e03c012003d980c804f013009001efe05702780fc02e00f7e02b813c07c017007be015c09e03c00b803de60ae04f00b803de00ae04f01c005c01ecc057027809802e00f6402b813c048017007bf815809e03f00b003df00ac04f01e005801e,0x11cb1182113910f010a7105e10150fcc0f830f470f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c083307ea07a10758070f06c6068a064e061205c90580053704fb04bf0476042d03f103a8035f031602cd0284023b01f201a9016d012400db009200490000) else (0xba05902ad5009f302adb02ad702ad100c8054026012008a004fa04101ec101e8076080f405b0407a03bf204101cc101c8066080e4053e4072037e406e0298203901bf500af5012f501efa025ea039f4067d80dc0679404a005ca02d012da025002e5014809690128016d01480973011d60239c0472808ea805400b5403a015aa01900ae402a005e806402bb009dc02758034017b006802ee009003c501280163003d801fa01cb7f81f80f803f01f00f1fc0f807981f80f1fc0f803f01e00e7fc0fc07801f80f8070fe07c03c00fc0780387f03e019c07e03c013bf81e00ce03f01c009dfc0fc06601f80f804cfc07983300f804cfe07803300fc0700267f03c019007e0380123f81980c803f0130091f80cc06401f0098048f806603200f004c0247803301900700260123381980c80270130091980c80600130090040,0x9e809c709b3099f098b0977092008ff08de08bd089c087b085a0839081807f807d707c307af079b0788077407610741072006ff06df06be069e067e066b065806450632061105f005cf05b00591057f056d054d052e050f04ee04db04ca04b20469042d03f103a8035f031602cd0284024801ff01b6016d012400db009200490000))) else (if page < 13 then (if page < 12 then (0xc105c82a7e41720b7b905b8266e416e0a9c105c82dfd01780b80590290129ea095f5052d28256f412b7a0a5b9052de82e6cc12b660a5b9059dd82dc1675a0a5042f282a414b520a5042d682a414b3a09904acd824e5c1275608d045d3823c10f2e089043e2829410b8a08d042e2822410b1a089042c9822e4c10f1608793042c582161c10bd40ca055fa07502af903a8157e81e40ebac09602bf606b015fb035812f681ac057ec0da06bce047013f7033811fb81a40cfb40ca025d2065012e90328117681a40cbac0cfcc0cbec0b604bee057023d902b805ea811402bd40aa045ba055022d902a8057a81640ab640aa045,0x788076607440722070006de06950680066b06560641062c0617060205ed05d805c305a1057f055d053b051904f704e204cd04ab0489046704450423040103df03ca03b503a0038b037603610340031f02fe02dd02bc029b027a02590238021701f601d501b4019301720151013d0129010800e700c600a500840063004200210000) else (0x6782bc1440920478212ec14409f04d82181091e02f00f804001f00d005ac008003081780b805001079037c1a80cf04f824a5c06e01f00c005e02a0135c82dc0f002800c5800c205e02e01600a0020b802000e206c03401400616803801a40cc06402400a37817c0a004f826812d520a004c8258128091a2049022810c084e106f03701b00d0060f1409a049fd07a8397e41ea0e5fd07c83d7ec1e7da0eb055fd83b41d7ee0e7053fb83bc1cfee0e9073f2831414bda0e5062f4839418be40ea0730390145d60e7eb072f38397ec1b60cbdd06d826fdc1b20d7d50628257d41aa0c5dd06a8317641aa095f506c8357641aa0c5f206d03581a8092f3049ed824fcc1b7b60d7d5049f983576c1abae0d5e406a03301900c50427203501980c50420113f417a09dfd05e82b6f415a09dc105e8277f417a0bbbd05d8276f41760adc105e82efe4172099f905c82a6e4152099f906082e704172099,0xac30a7a0a3109da0983093a08e308a7085007f907a20759071006d4068b066806460624060205ed05cb05a9058705650543052104ff04dd04a1048c047704620440041e03fc03da03b8039603740352033002f402df02ca02b502a0028b02760261024c020301ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 14 then (0x75639683a80d55f8114086042002800c004aa808a0420028009a20cba0c802476907f03e00fc078ed20fc07c01f00f1dac1f0078ed474107901cbb41cfc1e4072eae0f203971419c0c0e2830009dc405d710075c405b71006ddac1fc07eed60fc03e7683a0f14376eb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da82c0da62bff6907f03f00fc07caa80860420018009e60c80244001c20c105f02f0160099f305c02dc15e09601b4b80dc03e017808c01dcc0e406b03501980c80638316000f9072836018a0b88003e41ec0e506282e3fc1e40ef072033c1450007c83d81e40ea06c02a4145c5066032013809000e0042000fd07d03e41b80bb8003081780b005001f008003e01a0077f83c81e20ef072028bfc1e40df06a033c1253a03d00f807803b015006b9418a0bc05c024fb817c0b0057829811dc507283378a0e5064d4024c05140060020008203e0180082800c0040010407803801780823c04f01f008003e01a00b4001c20c105f02f01700af048d0017e0b10400104070020a301980ac048023801b8a0cd064d782881240910478213d01820bb05b8290129e40ef072033c15e0a2,0xd970d650d0c0ccd0c9b0c5c0c1d0bf80bc60b940b6f0b4c0b290b130afd0ae70ad10aac0a870a6f0a570a3f0a270a0f09f709df09c709af0997097f0967094f093708f808b90897084007f707ad074a070006b6066d060905b2056804eb04a20459040203c6037d035a0337031502be025a0203019f014800fe00db009200490000) else (0x4b80dc03e01800bc0474103c8154078038019009003b920a90510248114089eac70307201e40e206a034eec357f5638183900fe06f032013fa084041e40c103f01c80e1e40e607203341820bb05682a4145e00e406a03481980c8048014008ba01c5c0de04f017de00fa079038812403330058022009004001a00a0030012d807003681a80c804c0167903b41cc0cd056828b3415a0a2049023410da00cd05482881400920488238119dc0be05782b41520a2049023810955010804f00f803c009c00d006002c013c09c0488238118020f207883bc1c80cf0517c83c41dc0ec06802c2e01600a9052023c10fe20ec073834019e0b0054f8833c19a0a9051028012409104267828812409104782121804c016004001a00a00250018008003f810407803701050018008002080f006e02000ff503681980cb0456b03381900c70437f03e01ee0e606b7e03ec1de0dfb781c80d4066032008ada07203501980c8022e405a02b0150044012005001800917011004801400600251404401200500180097d03a00f007003201200527607401e00e006402400a4dc0e803c01c00c80480149781d007803801900900296103a00f007003201200525207401e00e006402400a5040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403aba45a7051027804401eba45a9051008ae8169c144022b5057f04e0072d415fc130018e8071507503980d4066e58717073019b961c0c1c8064e2c6ed0720193581a1c19804cb005550490240024010afc555049004bb51cfc1e40f003901c3ab1d041e0070,0x12b7126d120911c01167114f10f6109d102d0fbe0f7f0f350ec60e6f0e260ddd0d6d0cfd0cb10c340beb0ba20b590b030a930a4a09f3098f092b08ef08b30877084807fe07b4074506fb06b1065a060305ac055504fe04a70450041e03ec03ba03880356032402d802a602740242021001c401920160012e00fc00b0007e00320000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x60010407c03c01c00c005e02a013008001dd58e0617004001c40d805002280c005ffe0f2077839015e0a2a204f824812208f0426402a01300890430213f019009c024010407b9e0a204f824811e084e283301900c00540100051c5066032015c0a801700a2000f1077039418a0b0cc064030017404001d7141980c806002b808002e9700f806e03001780a805200e8003c41dc0ec06802a78a065026f0235783681ac0d4e046b1c505482881240910450227901980c80628257880c5022f903901bc0d0067832818c0af0510248109e20e406a034419e0c50427602ec1600ad0510248118086ad051024812208d0435a604e0072d3026003174014409e011007b8a0fc07c033019007c03c7203501980c50548244113ac09e04c025c10ddc0e8073835c19e0b70537703b41cc0e405f02c015e0a60510218109da0eb05802bc14c08ebb05b82c015e0a6047022fb817c0b005782a811dfe0f3077037817ddc0be05782a814c08ecc04e024011a08a0427141f00f303c01565c03e01b80c005e02a007001eaa002800c004f305e02dc14809d04ce870e283cc0abac41e71c030815407601f00ef141e60f003801578a0f3057015405d4006001c408203e01e00e0041c507f03cc0fc055c9058028012208e0465e02c015a0aa05202334018a0b0050024410be60ae05602ac1150007903b01d00c205e02e0160070020e046af079d0018008002080f80760380187903a81c80b7054829ee008003881b80d004d0185f010007d03a01b00b803ceac70303501980c9d58e06071037819009f7809d04d026412208cdc05e02741320910465c010007503881b80ca030,0x12d3124911c91180113710ee10a5105c10050fae0f640f1b0ec40e600e160df30db40d9c0d460d0a0ce70c5d0c070ba40b5b0b360b110ad20a7b0a2509e90993090908c0086a082107e5079c0753071606b206800637060505ed05a30566052904c50488043f03f603ad037102f402cf026b022201cb0174013500e900a000570000) else (if page < 17 then (0x3401400910470230111a00b0050024411c08cb0050024411c08c0446802c01400910460222000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8c804c02401120860426c02e014009904a0223801800a104f02701210007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023af814009f04d025811dbc0a004f826812c08ede05f028013e09a0475c02c01520a60520223a01700b00548298149f00f007483981c80c8f807803a41c80c80547c03a41cc0e406402a3c01a20ce0660320121f80f007683a81c80ccec05e02c015a0aa0467602f01600ad0520233b01780ad0550290119d80bc05802b41540a4cc056027011a08a0427e03c01da0e406602b3c01da0ea0720330159e40ef0748390157d80c105682a4119dac2000fa07b03b81bc07ecbc6350a0030010003e01e00e0061c50648217fc1c20dc06c030413fc506a82a013802800e6b1049f40381de010007903a01c40ce0379700f806e03001780a8022007e806c03401920c6062710126041fc07002f014009d049d041fc0bb05b82b810007f03700f807603701800bc01de20eb05d82c015a0a4e282dc06fb00b8050026412c0948003e41e40f107703901a00cd058028ae8047814409e02b813c07c022010006401d6c09001b00437817c0a2050027c12c0920448213fc1f00f207783a41c80c8051554017807c01e004f2070837c1a80cf0497903b81c80be05802bc1520a20490238109e40d406782f81440a004f8274124084fd07c83c41dc0e80678337c81e20ef07202bc145d58e5a0f607903b81d40e8072031814c0a2e202cf8a0bb01dde010007d03c81d80d0038,0x133612ed12a4125b121211c8117e113410eb10a21059100f0fc50f7b0f320ee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1d09e10988091508f208a9085f0847082f07d80774072b070806bf060d05c405a1055804da044d041e03ae034b030c02c3023901bc0166011d0090007a00570000) else (0x8e017007802000e80680291c02e00f004001d00a003220050018008002200c00476833418a0b0050024411d3003800c405c02c0140042000f1076033c15e091c505e028013a09a042db82bc1520a404882234018a0a0048823810b5c0a804801c4082031c505e02c015a0aa042c001fa0f407883ac1771602b00780300170034001fa0fa07a03b01770007c83d81e80c905c4001fa0f407603701776e0a004e826412c088b805002741320960447082f813e09a04b023b701780a004e8268129b80bc04e826812808cfe06002fc16c0ae04f6002fc1740b6057027bf81800bf05d02d815dfc0c005f82e816c09ef606f03601ae0c604b4041f80f80780380181b80bc050027412808cbc05002741340940464041fc0f807803801810107f03f01f00e00607f030017e0ba057027ba01700a90530290111d00b805802a414c088e805c02c01520a40447402c01520a60520223d81dc0e8073831814de80ec07403941880a4fa07703b01d60ca0557803001620ae05602a2000f907b03d01d00d88003e41ec0f407402e2000f907b03d01b00b8f907b03d01d00d805c5f010007d03d01b00b9f40de06e036c19409aff07d03d81dc0de05f4001fe0fa07b03b81bdfa0fa07a03b01b80bc8003f41f40f407602f2000fd07d03d01b80bcf807003641ac0d40645c028013209604a02225006801800a404c008de05f027c1340960476802c012208e0460222f81600af055029811ddc0b005782a814c08e8003c41dc0ec0740343c41dc0ec07403401610007083701b00d00506c02e013209604a02236014009904b0250111a00b0050024411c088,0x1298124111ea1193113d10e6109c1053100a0fc10f780f2f0ee50e9b0e510e070dbd0d740d2b0ce20c990c500c070bbe0b750b2c0ae30a990a500a0709bd0973092a08e10898084f080607bd0774072b06e20698064e060405bb0571052804df0495044c040203b8036f032602dc0293024a020101b8016e012500db009200490000))) else (if page < 20 then (if page < 19 then (0x5d02b81580ab0457302d815c0a70437202b01500a50425d027813809b0457f03f01f60ea06d6b02d813c0970436b02d81300970437e03e01ea0e406a4001fe0fd07a03701778008003c81d80b004101f00f004001900b7903a817c0b705902c01520a605102581110007f03d01b80bc04101f00f00700300106002000c205e02e014008203e0180082000f107703a01a00c005702a0120030de06782ec1440a004f826c132084d006682c01520a2050024812208e8003e41e20e806c03401700b00515c019e08003881b00be04f0185c00e2068030813c08202fbc02000f207402f815c071fe0fd07883b81a00b0056c6006e02000c80500220078003f41e20ee074033c19b1c02e00f004001d00a002f3c1920a604b0238110087b601f00da06a03201300596803c01a40cc06402400a290058028012408c0440045e010007903b01d00b0038ac01e00b205602a01200317c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00e86013005801c00680280090802400a00300090030012c008003081780b005001058010006102f01700b0050b002000c205e02e01600416004001840b805802800825006801c00c00520260124b00d803c01800b40540249600f006002d01500900197804001e40e806802c00e2f008003c81d80e806801c4400a00200088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d1002800c00400110070022000fd07883b819e0cd0584400a0030010004401c00c8c016007002000c80500111802c00e004001900b00533c1920b0050026412208e,0x161715db159f1563152714eb14af1473143713ed136312d9124f11d2115410e4107410030f9f0f480ef10e9b0e440ded0d960d400ce90c920c3b0be40b8d0b360adf0a880a3109da0983092c08d5087e082707d00779072206cb0674061d05c6056f051804c1046a041303bc0365030e02b70260020901b2015b010400ad00560000) else (0x358033815c04e01771415c09302a80bb578380126060e2827812605500f4001e20ec068033c1600afe283c00e004c024008eec13e09d04882178a0cd042f10182041be02000fa06c03081540792e02780f806002f015009a800c004001040760370187b039c17c0b705902a406d2c01e00c005a02a00880163c04f02080dc03e01a00cd040e805c02c0154088014be02000fa074030813405b7e03f81d80e206102780fa000f1072833c18a0b08003e41e80d806482a6000f107703a01a00adfd07c83d81e20e805c7c83841bc0dc06802823005800f80640220078003c41dc0c90548247a01700b0054829010f780af05682a411808bcc06402d81500360147602bc15a0a404e8247d81e20e7067832414dfc0fc07c0380102041bb05802b4148091045c001f20f307002e0131700ad0548298122088ec05e02b41520910466c03141700a004c82179c1700b005482901116e0b00548290132087ee05f02bc1540a90475d828013a094048822e000fd079838017609ca002ec10004101d8082300580208074032008f107282f015a0aa048c680b401e00e006c0157a03e01ec0d405a01d5e80fc07c03d81a80b57603c01dc0cc05601b5d80fc07803b81980ad1a02d00e803801b0054580ac03600c005c00daa0b60540104073aa0b604e00d80395a0a004e824c123fe0fd07c83a016fd80bb05782b41530007e83e81d80b9d505b026006c018f107382dc15a0a9f106682b415209dfe07c03dc1ac0b6fe07b83981ac0b6b605702a014e086e605b02b81500a7,0x11a21163112610f410b7106010160fda0fb70f940f3d0ee60e8f0e390de20d8b0d340cdd0c860c3c0bf20ba80b5f0b160acc0a820a3909f009a7095e091508cc0883083907f007a7075e071506cc0683063a05f005a6055c051304c9047f043503eb03a10357030d02d102950259021d01e101a40168012c00f000b40078003c0000)) else (if page < 21 then (0x3a01bb40fe06f032013eaa05380dc05e02b814009e04900f806c02e00e0025a011007803801b0050018009f20f206d0364132092cd05d828013e09d04a7c83c41dc0d006682b4153da8d5e02397013c07c03b01800bc05a026880140060020008803800bc08d5e013bf45d107883341920bb05c028812402c01470235781ce2005002780c0052020008801fb51c0fe41e40f107503a41454006001fc08203c01c00c0041e40f106682ec16e0af0568288125e40f1072033c19a0bb05682a41450007c83a81d00e405f02dc15e0a201b4001f20f1074036019e0cd05b828abc14409f049023c109c0c1c807203501980c98d01f20f1077034015e0360145040ba05501e00e0064024a082000c205e02a80f00700320120083e41e20ee06802dc15e0a9f1074033c19a0af056d5409704a015c06501f00ec07003701800bc052011b002000c205c02a8124040011ed46af03901a80cc064d6205a02b0153b81bc0dc068033c19a0be05d828813e09d049013ab814409e04901fc0c205f02a00bbfc1f20f107703401920b0db066828013e09d04a02322004f018008002200c0044780c205b01f00ec04001f0075b825c07e03801a80cc03e01800bc054026e2050410007d030808003a00c8f017807c03b010007c03a016bf02000fe07302f00fb1a030015c0ac036010407603801200831b02d815c0360175fb05700bb448330099ab819804cbf00ac0165f805400a357033809d970180040cb80ba01d63405b00db1a02b805da18190048b520a204f008803dbb01b40d602d015afd02b015002c0144001fa0f406d82ec13b1802c015406e02000f8067811abc0b405602a7f83f41e80e106d82eff81fa0fa07c03d01c00dc06002f2f007903b01d00e205801bc7007802000e806803200c,0x1456140a1363130112b8126f121911f4119011391114108710620ffe0fe60f9d0f390ec90e590ddb0d6a0d210cd50c6f0c180b9a0b440afb0a5409f009a4097208ce085e080807b2075b06f7066c060805a4055a04da049b04760451042c040703e203bd03980373034e0329030402c50286024701fd01a60167011e00ae00570000) else (0x1a00ad0548288140092048823b8807f03e8083c41d60bb0568290123c403e8154070024010007c03be40e106e835813a0928003e41e40f1077034015a0a2048de02b41540a90488233e41e40da06a02dc14009904a024be41e40f1070833415e0a2048dd82bc15a0a404882331b174415c0a801b809eaa009c01a00a004e3405702b007602bafc0900087101e60a404e82677817c0bb04f8274132096ba00c1051028412401e00e5d2060828814201e00e0062e803041440a104900700317401820a2050824803c018bf00f107602ec15402c0147703b01bc0dc06d834019e0cd051024812004ed600ce051027812407f030817fe41e40cf05f02ec1700a2050027c1320960496b10700183f81f80f906002880230007d03881b809a03001000740239a0bc05802b41540a4f2073039019a0bb05802b41480a2c680cd05d80b8058028e406402d01580a804c0240114024004aaa0f207803001440920380103ab1c0c0fe0710378192aa006402200a004f903841bc0d6067832418a0a004e8264124045e283c013c070026012003dc08d5e093e106c033c18a0be05d82e014409f04c824b1b17441d80bb01700b0051ac0cba1c50260122e80288130018d806482e0132096042fc83241600a90520267d018a0bc05c02c8132085aaa0f207802881380920380073e41e40e105d82dc14409f04c824a5003801800a4046008ed45a705101680ac054e7c6ed8c00e00400190098023b01760b005682a8153760ad050027412808bbf02000fe06e0358178076037eac7030bf03f810007f03e81900bc04f01f00efab1c0caa812e037019007c03001780a401c004eac7032aa04b815c06e03200f8076030017803800955022005002680bc052020008d54027804401e0048e018409a03c010007402800cf907882bc1520a404476a35781a80cc064ee06783141760b705802bc15a0a204967832418e0bb056828813a092042013fa018a0b805802b4152085,0x165115ee15be1575151114c81457140e139e133b12f212a612671228120311c61170111710be1065100c0fb30f1c0eb60e1f0dfa0db10d410cf80c880c3c0bc00b5a0b0e0acf0a3809e109bc093208d9089a0868081f07d60780071a06aa0660061405fc05b20569052004bc0422038802e1027b023c01d8018f015000d300560000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x6c02280f006002d010004401c005f2072033c1820be05782a414409204279039019e0c105f02bc1520a20490238109e40ee072030417c0af054828812408e0427802b814409204801c003e00f00275638185c01e008003f81f40e2050022810406002df207203781a00cf06682f81600af051024810804e9601b008a03c01800b400b7004001fc0fa071024811408202f016d041e008003e81c409204502080b404001d00cf3f07f03f01e40810388106aa033810808003881b80d805e028013c08a0300168080022004ff07c83c81c80de06a030417c0af051024a000ff07903901bc0c105f02bc1520a20474001f20f607402e01600a90447d83c81dc0e607203781ac0d006783201440860277141f20f3020ee02f014009d04c82337014007c030017809804001100700235881840be054027fe83c81da0e6056828bc81c80cf05f02bc1540a605102481094103481940780380190052aa82b81500a204900b8051e40e406782f815e0aa053028813f18030815407002000c8023880f9048f100e806102a80f004801f00cf0235787102fc08003f81b80bc05401f7c83781ae0cf06482dc12d7e04001fc0e206702f00f806fac41e0070bf40ac05401c40820319400e0060029013003400bc407e83e41e40f104971028208003f81c406002f00bcb007803001680a8012005f2078028813c09203801a80cc06400f4b80e206b01f00ec06002f0136b103501980c9e009e04c01c00c2041010dc0100071034019c0c204f0187903c014409c04901c00d406603200725c07103700f806e02f014803bc419a0a9051028013e092048c001f20f2078833c15a0a2048c001f20f2078834019e0ad0510247e41e40f1070833c15a0a2048e803241600ad05102801240910476382b81500a7ba00a204e0260124061010f57358eb1011eb1009f602ec15a0aa0548247ab1c0c0fa071036819b880fe07c83c80fa020be02000fa07a0308154079fc0cc05601f80fa071036d54088014006002f0100074022008be01f40f40740360184079e40e606682f015a0a905102474015a0a9051028013e092048f0833415a0a9051027c124091,0x18731804178716fd16731603155c14b8146113e3134b12f21224119a110f10ab10070fd70f8e0f120ed30e8a0e0d0db60d5d0ced0c960c730c0f0b8f0b390ad50ab00a640a0d09c3095f0908088b082707f5079f073b06be065a05f70593052204bf044f042003c703af0397037f033602ea02a0024901f30180012900c600630000) else (0xe7e0fe07e01f80f9cfc1fc0f003f01c2e9027012001c0086482dc13e09d04cdd204f024003c010ba409804800600217404c02400e804774813c09800f0062e9027813801e00e5d204e0260038018cd05d82bc15a0a9f106482b4152099e7e0fc07801f00e17401440900086af078024c0e174014409e00f5d00510270039e40ba05b02cee816c0b30197f83f41f20f207703901bc0d406682fc1440990494b815c072037019007c03701800bc05a0120070013c010007d03c81c40d804f01e00c80600290120053f01e40dd06a033c1980be051028013e0920427903781a80cf05f028814009f04c823810801efc06002000fe07d03d01b80bc05c02080f8061e40de06d833414409f04e826412408e042007a000f207883b01c80d0066830415a0a204600b3c81c80d606a032018a0bc050027c13a09404977039817c0b605782a814409f04902181098008003f81d80dc05e02080f80780380186002000dc04101f00f007003001780a801d6c08003f81d80dc05e01f00e006e03200b6002000e206e036014008203e01e00e00610007903c41d00d406783141600a204279035019e0c105f028813e09d0490212aa044010805002781140600200088022aa04b80dc06701f00ec06002f00700130010006e02080f806002f013008001d8008003081780b805002080f80780198003881b80d805001f00c005e0260075b01780b003e01b809804001f00c803af012804001e40ec06801800a4011bc0d705f02ec1440a004f8238109c80d406401b80bc04e01200500134019a0b00510280132092048823afc08003f81f40d605e02780fafc08003f81d80da06b01f00ee2007103080c00400110070022fc03b01780ad0460104062011bf02000fe07603701ac07c03b9700f8076030017809802200ba002ec10004101f00ec070011bf01fc0f2071037017807c037f207883b41700ad054829814510038818406001f0088038019c40a081ec06002f010007c01d2e03881ac07c03b01800bc01dc80d4066014809402400a0034780bc03b010007c02c00ee204b80e206b01f00bc0532801c00c00520260088016f008003e81e40ae03700cde010007f03c81d00d0037eac7032aa05040dc06c032011407c03c01800bc05a011,0x19a01961192218e318a71868182917ed17ae176f173016f416b816791647161515e315b11582155314af140a136612cf123811a1110a10720fdb0f510ec70e3d0db30d290cab0c2e0bae0b2e0ab10a3409b7093a08c9085907ea077a071606b2064e05e80584052004bc045803f50391032d02c90267021001b90162010b00b40000)) else (if page < 25 then (0x155023005801b808003200a0046102e016009e03e00f80680239005802801280480140060024600c204901c00dc03e01900a60010407c03000e806402c0088e00f003e01d00a0044017c40a0815408202400f8077880a904e826412208400c55507903c013c092038007aaa83801800a203001500815541500a204c0248050018aaa0a8051027805002200f58010006102a812403a011cf06482bc152096047021eaa838015c0a2049018005d5541c00ac05102480c002cbe01fc0fa07403881ac079ac0aaa0fe06702480fc04e9401a006e03001780a4049c509b01d808203b01b805b1b15541980b6049013006d7c03f81f40c205501e00ee8207902a80f006402400cde010007f03c81d00b0037bc01e40e807103081240711c03e813405a02000e80523c06102780f803e016008de00fa0790388160092038aaa0fe05102700fc01cf907882c01520a4044555056028813c02c00f55507803301440700267883341760ad0520247c419e0bb05782981235541fc0a204f01f803d5541f80ac05101f00595541900c00510120081c407c832415a0a904cd55070028813c06000f55507002a014406001455506002a0144040014555051027813801e00e5d82c015a0a404e822eaa82b81440980170062aa83f814409803f0062aa83f81c00a203f0182aa83f81980a203f0132aa830014409c0200072aa830014409e020007a3006102a80dc03e019be01fc0fa06102a80ee5006801b80bc05a029e505d028811408601d4a006e02f01680a4011fe0eb06783341760adcd05e02b41540a9048db82a414009d04c821eda06401600a004a004b4819005802801280123606401600a004a0048681900580280128012ee06401600a004a0048b81900580280128012f606401600a004a004,0x145113eb1389132712c31260120911b2115b110210a910500ff70fa00f4a0ef10e980e410de80d910d3a0ce10c8a0c330bdc0b850b2e0ad70a800a3409eb099f0953090a08c10875082907dd0793074706fb06af0663061a05ce0582053604ea049e0452040803be0374032b02e10298024f020601bc0172012800de0094004a0000) else (0x18d015c0a204f010407fe40d406782f816e0a2050027c124084fe06702b80fc0710378193ab1c0c2e008003e81c40dc05001800a7c81c80cf05f02ec1600af0510248109e40e4067830417c0b005782b41440920427141e40cf06682f816e0b00578288125280328114070030014809afc0be05e02ec1700b7051024810808003f81b80bc03e01d00db1a02d815c0a8013eb10e285f010007f03e81c40d406602b00f3b81bc0cf0650318144092048821009dc08d5e16004001840b0050022808003f7402000c105f02e015a0a200e0043a01cc0b805b02c015c0a90526a82d813004101ce282e016c0b005702a410b0007d03a01c40dc05c0280134082030ed46af03f81c40de064d5e0fe03881bc0c802fd5e0fe03881bc0c804fa002d815009803e81c408203e0180083b51abc25007103500e006002f0148023ab1c0caa812e037019007c03001780a40220048003e41e00e406a832018a0b80547f83e41e40ee07203841a80c105f0288125d58e060e607201980c9fc0fc07603a817c0bc05d82c015a0aa01d4801b80a003e01b80bc05202000c804401ddc0b705782b41520a204c824811c084f2078839017c0af054828812408e0427903701a80cd051027c13a09904b8212000f207883b81c80d006682c01520a2eac7030b803900fa07903881b80a0030f107703141760b705782b414409f01d5401a00a00300148090040019008803b0017404101d80e0064030015007c03b0007103701b00a003c01800b404800cff07c83c81c80d4067830417c0a20497f83e41dc0e406f03501820be051024a000fa071037014007c03b01780b401d55038812e096019408202f01680478817c08e02000fa061012808003be40ec073037019e0cd0648288119580a204e02480d406603200b0039c40bf04b810007f03380f806002ff207083601760b7051027c132092f2070836017c0b7051027c132092e205e0150079038816008203e014db82000fe06b02080ec06e030017d5409701b807c02f01680a401c004fa07703b01d60be05e02ec11603ac003c81c40dc05002080f8078029c003c81d00d006102080f80780198003fc1fa0f506782f816e0a20494001f40f20710360124060019008c001fe0e406a033c17c0b7051024adc0bc04101b80c005e02000f803bd41cc0e406682ec1600ad0515f807c839c1700b705802b4051c401f007c03a0190088038011f20e106682f014409d04c824a5c06e02780f806e02f0148047f81f40c205e02a8140076020,0x1c7d1c311bb41b5e1ade1a6119d719591902183617f7176a16ed166d15fa1597155b15051488143c13f013a4132612a6120c119b111110c5103b0fb10f340eb70e3a0dbc0d3c0cbf0c420bc50b480acb0a4e09d1095e08ed087d080d079c072c06bc064b05db056804f80488041803a7033702c6025601f3018d012900c600620000))) else (if page < 28 then (if page < 27 then (0xf906b82e014009f04c8253c8124082030014809003a019e203c815a0a905202881240910430216fd029410a02c0146b109701ec0ee06e03200f806002f0075d0060828814009404401e40c2059f207403401840bc05002080665c03e01d80c005e02d013003adc14009f04c824410b74014409804900dc04401700500138183c00e4070d706482e016e0a004c8253880d5060828814009d04d0264124084d6065d0e28357c81c80b705782ac14e0a204902135783c01b40d606a02480e1ac40be054027807f241440920488228113e20cd05d82c015a0a2049023010da242000e406782c014407c0380132ec1600ad0550290119c507903901c20de06783341940c60578288125a2438a0cf06082f815e0a9051024809997c18a04c0240116000ff07c83c81c80de06b03501a00cf066832017c0a2043013bf01f20f006082b814409202080c0041fe0f9079033c19a0c506082f8144092022e783341600ad05102801240910427e03e41e00c104901c40820300107702f81780bb05802bc15a0a2049023c10803af207703901820be05782b41440920470213fc1f20f2067832418a0c105f0288124045aa804f017803c0095541f80a805102480f802880030417c0b8056827c123e40ee07203781a80cf0648288124091042013bf01f20f006082b814409203881300820300107141fe0f9079033c1820b7051024b1a02d814409e02080ff4019e0b0051028012409104602131a15f826c12e09402d815c0a804902100dc04f02280f807003701800bf2f18d42740ba03d016807c03c01900bc04401e00e0018009d58e0612e03881b80c803e01d80dc06002f0077f83e41e40e406f03501820be05b8288124036f2072033c17c0bb05802bc1440920426783241600ad05102801240910425c0100071032814008a030c906082c015e0ad05102741240910427c83241760b805802b41520a204e82481097004001c40dc06502280c2c008003081780aa0450107903b81c80de06a034019e0c9051024811c04ef206f035019e0be05d828814009f0490238109a00c5058024411c085e283d817c0bb05c02dc15e0a9d6217e04001fc0fa07103201780a803e017f142fc0c105e02ec1700b7051024810808003f81b80bc03e01d6af0b803f8100071036014008a030017d8010006102a814008a020ba00dc060828811801c00c6783341820b0054828813a09204882133815c07f03881bc0c9e40ee07202f81760b0057828812408e04263405b02b808203f,0x1c641c0e1bac1b2e1aef1a6f19fc199a193618ed187a184817f21774174216d21679163a15f11581150e14c5142d13ad136e12a21225119b112b10bb10240f9a0f100ed10e780e210d8a0cf30c820c360bc60ade0a1d098308ec086f07ff07a8072b06a1064a05f3055c04c5047c0418038b02bf023f01e8018f011200c9003f0000) else (0xd6065d0e28197f41e20bc05682a81480918083f81f20f106002880231002800c003a0110070022c011004001c40c205e028013408a02f010004401d97438a16004982000fe061027807c03397c38a085cbe1c5072f7031417c0bb05802bc15a0a204900eb7819e0be05d828814009f04c8248109aa0b6057010407ff40be05d82a813403ad6216004001e40e206102f01500a004d0107083781b80d8067827c12397c38a0d5df05b02b808203fba00d506283041760a204f8078039ac42c008003e81840bc0540280124041ac0cba1c5042df010007d03d01e409a04501e4001fe0f907903b81c80de06a02f8144092ff07c83c81c80e106f035019e0be051024b588580100079030815009e0490104001fe0fd07c83c81de0e406e03041450007f83f41f60f907903bc1c80b80514001fe0fd07903b81c80de06a02f81740a20497f83f41f60f207703901bc0d405f02e8144092ed60fc078030412407103701700a004d02080c00417e0af0498104063e20ec074034019e0b0057e8833418a0bc05802b4149e20ee072834018a0b0bf05c024c082031c680ae0560104063920c505c02c01520a60527402e01600ad0548222fc16e09302080c6fc12604101c80c6e812603ac6810007f83e41e40cf06282b814404101fdd005102400dc05002780f806e02f01480800337e0bc02000fe07903a019c0bc03e01c75638185f01c808003f81f40e8072033019009a03ceac7030b804a00e206e034014008a03701680a62007102800a403e019008803b58197438a061028813f58197438a055e283000a200fd6217f03f81f40e204101780a72f87140cbfe0fd07d83e41e40f105b828b58850410007d03c81700b004101c4600b00380100064028007b905b827805001e00c5702a013c09c02080c403c01ce820f807902780f001eed610007d03b017607903ad540e2047805e02b010007c009d00bb05c02b41520a404902463007902a80dc04001f00ce002000d004101f00ec06e02f0148022000f9078836019a0b805802a4144091ba00a204e0260126041010e5c05d02b815802b,0x17e417b2175c170516ae160915891564153f14c21445140913c0133312dd12b8127c12091189115710f310680fde0f6b0eed0e6f0dd70d400c990c5d0c070bb10b680b2c0aed0a970a4e0a1209d609b40927088d080f076806ce066a061e05ec05bc0556053104ce045b040403bb0358030c02b3024d01ea019301160098003f0000)) else (if page < 29 then (0x3e41e00e407083541900c506082a2000fe072037c1b40cc064031417c0bc05d82c81600ad050027c12e091047021c10803ae106a830413e040de06782f81760b7050027c124084e7e0f807903c00f0070b802000e206e0328140061c507e033019007c032fa03041700b205682a4129b00c806082a014009904a024010947ac40e797025c0ba05702b00dc03e018003a2004f02680c004001d008803a000f907a03c41920b804cfe833417809d04c8247fc1fa0f1074034019e0b0b802000e206e03601a009e04dfd07c83d81e80f107403631a02d815008003f81e40e206e02f014007c030b802000f20710370140060029fd066828013a094048db01fc0f2071037017807c03801b80c802d780b803e01d808003e01d00a003afc02b0150041018c001c20de06a8314141fe0de068033c1940c60578247e41ec0de06b833c1920968003fc1fa0f406d82f013b0007e83d01e20cd05e0276000fd07a033415a09dfd07d03781b60cf066826b841b80bc04e8268133bb038a05a02b500180079030810407c03c0105000fe07102080f807803801000474019e0af0568244118088e284e80fa06b01e00ec06e02f01558010006102e016009e0208f018409e03e010007c03400e8003e41e80c906282e014009904a63405702a00820318003e81e409a041016808003a0148003c41dc0ec06483141611e01f008003e0130077c83d41920a004c8246f013605b02000fa07903380f80700370196002b8100072037019008203e01b80c005e02d00900380097c04001f40f206c02d8107c01600a0048823810007d03881b80d003c01c00c005a029be02000fa074038813408201d8003e81e409204502080f806001d00ceae0e28356800c002080f80780370180083c81c80cf05d82bc15a0a6051027c124084f2072033c1600af0568298117ab823006102a807c033ac0cba1c506603228013606002d808203701800bc05202000b5d204c02400c2041010f141aa0bc056028013a09404802126c0b603b00f807603801b809b2e02e815c0ac051027813809003d0104076030c680c105f80d805dab838a055,0x182617b6169c166015f015a4154d150314ad143d1435141d13aa134612ef12a6125011ec119610fc1098104f0fc50f560f170ecd0e6a0e140dbd0d660d1c0cc60c7d0c4b0be70b760b200aaf0a5809f40983094408d4087d083307ea075f06a1064a058c052804ab048604220398033502e902aa021f01d3016200fe006400250000) else (0x3b51c08c681c507e03841aa0c105b02b81440a004882000fe07c038817808203000eeaf0e283f01c20dc06c033019009f04881fc0f805f02a7e03e01e00e407083301900c506082ec1700b005682a4124091e406a83041760b005782b413e08401d63406a830417609f0388104063c20d506082e813fc507f035415c071037ff03c01de0ce0575d004e024010004101f00b4034019c6c0d5066032016c0ac04e02400fa071037011408203600cf083541820b1054827fb503541820ad05402800fa071037010407c02900f0067701780ad0500274128091e106a83041620ad04fff03e01ee0d605f02c015e08ee283f81aa0c1056827c0e206fbf40d806082b014009403881040620188003841aa0c104f82438a0f007083541820a803c00a3601820a004c8258129b00b8050027c132094043eb103f81f40e206402f015008203801800bc041c20d5060827c0e1b00b80548280132094048c001e00e106e036019c0cc06403041760a904fc001820bb05c02c014009fbf40ac048010406202f8003e41e80f106c02e0153c507f03381980c803f013b5418a0bc05d828013e09d,0xd020bf30b3f0a7409f709910955090b08cf085c079b0752069e064805ff059c053804b8046e040a03c1036b02d10295023f01a70150010400ad00560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1886 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8833 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x4000000000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000001000000200200002004040050002000190020000400000020001000020000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8834 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8834 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8834 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8834 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8834 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8834 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8834 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8834 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8834 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8834 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8834 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8834 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8834 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8834 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8834 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8834 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8834 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8834 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8834 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8834 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8834 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8834 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8834 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8834 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8834 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8834 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8834 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8834 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8834 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 30, refAt (1856+i.val)<8834 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1886) : refAt i<8834 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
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
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8834, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1886) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8834, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1886
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1d00e1c344403870e9100e1c367c0387072100e1c20d40387003905574062e0b5e018b80e18062e033a018b80d98062e124a018b86d68062e18be018b80c5833aa052f09ef014bc3abc052f0573014bc0ecc052f0631014bc18dc052f03b1014bc0b1c052f0e4f014bc221c052f02c1014bc1ae4052f0393014bc0e2c052f0383014bc180c052f05f7014bc17fc052f0deb014bc06dc052f06df014bc1bcc052f05af014bc396c052f06cd014bc3594052f07df014bc2c64052f0cbd014bc070c052f019d014bc06cc052f0925014bc36b4052f0c5f014bc062c19d501b78736806de13de01b78532806de0fbe01b786b2806de0d9a01b78364806de0d8a01b78510806de1d4a0aae80bfc39b402ff0eb100bfc182c02ff02a500bfc39ec02ff09ef00bfc200c02ff0e8f00bfc0e8402ff0e1900bfc1ddc02ff0a9f00bfc0ecc02ff063700bfc18c402ff083700bfc0ec402ff02c500bfc0b0c02ff063900bfc0b2402ff02c700bfc08d402ff062500bfc188c02ff062100bfc0d6402ff089b00bfc238402ff0e4f00bfc221c02ff0e9900bfc0ea402ff034100bfc0e7402ff039300bfc0c0c02ff038b00bfc1fe402ff084300bfc3a2c02ff0e9d00bfc3a8402ff0d3b00bfc39fc02ff0eb500bfc1ae402ff05e900bfc178402ff038300bfc17dc02ff09c100bfc37ac02ff066700bfc39f402ff086300bfc0db402ff029700bfc355c02ff036100bfc1f2402ff01b700bfc05fc0a3b01c9028ec074c0a3b06f7028ec14740ddd017f8736805fe0762017f81d9805fe058a017f8161805fe0592017f8312805fe1226017f80e1805fe02fe07ef80c081fbe030607ef849181fbe0efe07ef836f81fbe1d0607ef853281fbe0fbe07ef86b281fbe0d9a07ef836481fbe143207ef836281fbe1a5e07ef838b81b02036f0e6d00dbc27bc036f0de300dbc1b3c036f03b300dbc0dbc036f0a1700dbc1c94036f06cd00dbc1b14036f0d6500dbc377c036f0aaf00dbc1f7c036f057100dbc00e4036f0a6500dbc2804036f06df00dbc06dc0fdf01c9049141f2600e607c9804081fba016b0e6d005ac3ac4016b02a5005ac3a3c016b03a1005ac39ec016b09ef005ac3864016b0777005ac2a7c016b03b3005ac18dc016b0631005ac20dc016b063b005ac18e4016b03b1005ac0b24016b02c7005ac1894016b061f005ac2ffc016b06dd005ac2994016b07df005ac3594016b06cd005ac3acc016b0b09005ac1f24016b00b50667c02b4199f00ab0667c351c199f0a170667c2864199f0a570667c17dc199f06830667c25ec199f0ea70667c3a7c1a2507c9867781f261cf607c9874781f261d6207c984f781f260dba07c9853281f260fbe07c986b281f260d9a07c9875981f261c3207c983bb81f26153e07c981d981f260c6e07c9831881f26106e07c985ff81f26076207c9816281f26058607c9873981f2619b607c9831181f2616d607c9811a81f26199e07c9830181f260bee07c982ff81f26057a07c983e4838ee1cb60e3b81c58221a199f0cef0667c39ec199f09ef0667c1b74199f0a650667c1f7c199f0d650667c1b34199f06230667c3864199f07770667c2a7c199f0a690667c1bbc199f0e8f0667c0ecc199f06370667c18c4199f08370667c2ffc199f03b10667c0b14199f02c30667c39cc199f0cdb0667c2dac199f0eb10667c0e84199f02c70667c08d4199f0bad0667c1bd4199f035b0667c333c1c770ea7074442eb61cda0bad873d82eb61d1e0bad875882eb61d660bad84f782eb607660bad81b782eb60d920bad836282eb61bbe0bad82b882eb60c760bad831882eb607620bad816482eb6046a0bad831282eb60c460bad82b582eb61d760bad80df82eb603760bad80e282eb601860bad801d82eb600720bad85f282eb6155e0bad843782eb619460bad874682eb606be0bad850c82eb614420bad80c682eb602be0bac8677c39b419df0e7b0677c27bc19df06dd0677c299419df07df0677c359419df06cd0677c1b2419df0b090677c288c19df06c50677c386419df07770677c2a7c19df03b30677c18dc19df06310677c20dc19df0bff0677c3a3c19df06230677c2dac19df02350677c3ac419df060b0677c3a0419df02a50677c0e8419df03b10677c0b1419df02c30677c0b2419df02c70677c0e3419df06250677c0e4c19df0eb90677c393c19df06650677c0afc19df02bd0677c214c19df07f30677c33dc19df0ab50677c39e419df085f0677c2abc19df0deb0677c0db41d550b09873682c261cf60b09874782c261d620b0984f782c260dba0b09853282c260fbe0b0986b282c260d9a0b09875982c261c320b09853682c260c4a0b09853982c260d920b09836282c260e2e0b09836082c260e0a0b0981d982c2606de0b0986ef82c260ae20b0983bb82c26153e0b09831b82c260c620b09841b82c2617fe0b0981d882c26058a0b09816182c261ce60b09866d82c260c460b0985b582c2610060b09816482c26058e0b09875082c261d6a0b09850b82c26015a0b09867782c261d320b0985f282c2606b60b09815e82c2600760b0983e482c260ad60b09871d82c26018a0b0980c282c26037e0b09875d82c2607260b09833282c2607160b09848a82c261cb20b09858483af607320ebd851083af606be0db8875dc39b41d77060b075dc200c1d770d0f075dc2e5c14310cef8736833be1cf60cef84f7833be1c320cef83bb833be153e0cef81d9833be0c6e0cef8318833be106e0cef85ff833be0dba0cef8532833be0fbe0cef86b2833be0d9a0cef850b833be015a0cef8747833be1d620cef8759833be06de0cef8364833be0d8a0cef86ef833be0ae20cef81d8833be058a0cef8161833be1ce60cef866d833be0c460cef85b5833be0c160cef8152833be10060cef8164833be046a0cef81c6833be0c4a0cef875c833be1d760cef8410833be0bee0cef8651833be19de0ebd855783af6037e0ebd82b483af6007200c2875dc39b41d7709ef075dc1b741d770a65075dc1f7c1d770d65075dc1b341d75) (ReplayFast.packedGroup 3 0xe19028ec1ddc0a3b0a9f028ec188c0a3b03b3028ec18dc0a3b0631028ec20dc0a3b0b6b028ec08d40a3b0eb1028ec182c0a3b0e81028ec0dbc0a3b01b7028ec1bcc0a3b0359028ec35940a3b06cd028ec1b240a3b0a19028ec1b140a3b0a21028ec06340a3b0ddf028ec2abc0a3b015f028ec00e40a3b0801028ec066419a9035982d780d6600e6035982b980d6613de035981d980d660c620359831b80d6607620359816380d660fbe0359858c80d660386035981c980d660cca035981c580d66197a035980ce80d660366035984ac80d6618be0359867580d660ef2035980c48200203870e6d00e1c02b40387007300e1c15cc03870de300e1c1b3c038706cb00e1c0ec40387038d00e1c062c0387))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6390056c0b24015b02c70056c08d4015b06250056c02b4052b0e71014ac175c052b0eb7014ac1474052b0859014ac191c052b09b7014ac2144052b0cc9014ac21c4052b05cb014ac0a540eab07550431414760bae051d86dc81476139a08708056c39b4015b0e7b0056c3384015b00ad028ec3a3c0a3b0073028ec05fc0a3b00b5028ec27bc0a3b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xeb10056c182c015b02a50056c39ec015b09ef0056c200c015b0e8f0056c0e84015b03b30056c18dc015b06310056c20dc015b03b10056c0b14015b02c30056c18ec015b) (ReplayFast.packedGroup 0 0x56c05fc015b))))))
def a0 : List (Nat × Nat) := [(86,0xf807083541820b805b02c015a09f04c01fc0dc02f), (90,0x1f80e106a830413e07c), (191,0xfd070835418209f), (197,0x6b10e285c410007f03e81e40e206e02f00f8078038), (219,0x76a06a830415a0a805002600fa071037010407c01e), (225,0x35887141aa0a804e026010007f03e81e40e206e02f010407002f), (331,0x10007f03841aa0c105f02f01600ae056828010007d038810406001e), (428,0x35883841aa0c1054027013008003f81f40f2071037010407002f), (654,0xe806402e01600ad0548260120084), (996,0xe283301900ae05401c4082031), (1494,0x31a03841aa0c105c027c10007f03c81b80bc03e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x191805a806460ae60191870c806460eee0191854f8064616d6019181d080646058a0191816180646071a019181b7806460376019187468064610a601918332806460726019180e3806460de601918532806460fbe019186b2806460d9a0191836480646143201918362806461782019186ef8064617ca019180c88067e0076019f85048067e033e096880e3c3a3c038f0e7b00e3c01cc038f017f00e3c02d4038f057300e3c27bc038f0e1900e3c1ddc038f0a9f00e3c188c038f03b300e3c18dc038f063100e3c20dc038f0b6b00e3c08d4038f0eb100e3c182c038f0e8100e3c378c038f06cf00e3c0ec4038f02c500e3c0b0c038f0bad00e3c3954038f06cd00e3c265c038f072700e3c2064038f0d6500e3c00ec038f0acb00e3c288c038f018b00e3c2dbc09ed01bb8736806ee0c4201bb873d806ee13de01bb81d9806ee0c6e01bb8318806ee106e01bb8758806ee100601bb8152806ee0c1601bb80bf806ee076201bb8164806ee046a01bb831d806ee0c0201bb8749806ee0cfa01bb8312806ee0cce01bb812b806ee070201bb830f806ee0c4601bb8651806ee130e01bb874a806ee06d201bb8161806ee156a01bb83a2806ee1d1e01bb81d0806ee1d5a01bb86f5806ee10de01bb81af806ee058a01bb8163806ee108a01bb8039806ee1d5e01bb805a806ee0ae601bb870c806ee0eee01bb854f806ee16d601bb842b806ee1cde01bb84c1806ee0ff201bb845b806ee10be01bb8324806ee072601bb81cd806ee193201bb81d4806ee124601bb80dd8071e038e043182188132e0b5e04cb872a8132e1bb204cb84a18132e02c604ca8218c0e8408630e190218c1bcc08630cd3074b40d66015a0359874780d661cf60359803980d6613de035981d980d660c6e0359831880d66106e0359875780d6602fe0359805a80d661c32035983bb80d66153e0359831180d6616d60359811a80d661d620359830580d661d02035981ac810c6070604318301810c60bee043182ff810c6057a043186f5810c61c9e043180db810c6072601c281acc39b406b300ad01acc3a3c06b30e7b01acc01cc06b309ef01acc0ecc06b3063701acc18c406b3083701acc3abc06b3017f01acc02d406b30e1901acc1ddc06b30a9f01acc188c06b30b6b01acc08d406b30eb101acc182c06b30e8101acc0a9406b3080301acc0e8406b303b101acc0b0c06b302c901acc0b1c06b3062501acc188406b3061f01acc3a2406b3035b01acc0d640863067d0218c199c086302570218c178c086305df0218c25cc086308630218c19ac086307f90218c37ac086303930218c21c4086301b70218c0a7408630ce100e1c01cc038709ef00e1c0a14038707df00e1c070c086306f3053240a761176029d84db8216204af029d012bc0a7c04af025704bb40d661cda0359811a80d661d620359874480d6606b60359805680d661d1e0359873d80d6600e6035984f780d6607660359831b80d660c620359841b80d661d5e035980bf80d66016a035982b980d661c32035983bb80d66153e0359831180d6616d60359830580d661d020359815280d661bc60359836780d660d960359836380d6607620359816280d6605860359816480d66058e035981c680d660c4a0359830f80d660b7a0359814180d66108e035986f580d6619c2035980db80d66050a035983ef80d66162a0359858b80d6616320359873580d6614ca0359838c80d660de6035981ac810c6052e04318366810c60eaa04318362810c60e4604318393810c602c6043183f7810c60d52043183da810c617da04318389810c6007604318565810c60e0a04318061810c608620835806c82e020f6b007303dac15cc0f6b07b5041ac0104018506a9803981aa60ae606a981d881aa60d52083585fa820d60072083583da8030a0fdf0e6d03f7c1fe40fdf07dd043d41ed602c607b582d781ed600e607b582b981ed6019e07b580c281ed6033207b580d781ed616e207b5868e81ed616de07b5841781ed6170a07b586d581ed61c420ac283aac39b40eab05af03aac15cc0eab09ef03aac0ec40eab03b303aac0b140eab02c303aac0dbc0eab0ddf03aac2abc0eab003903aac386c0eab00c303aac1be40eab01af03aac3874144d0297873680a5e1cf6029780bf80a5e016a029782b980a5e1d1e029784f780a5e1c32029783bb80a5e153e0297831180a5e07660297831b80a5e0c620297841b80a5e16d60297875880a5e06de0297836480a5e175a0297836280a5e1446029781c980a5e1bbe0297855780a5e02c60297833280a5e0072029781c580a5e0186029780c28244a050b0e6d0142c15cc050b03a10142c27bc050b03b10142c0ecc050b02c50142c0b0c050b036f0142c3594050b06cd0142c1b24050b06c50142c288c050b0ddf0142c2abc050b00390142c14d4050b00c30142c0324050b0b6d0142c3134050b0709050a406de1cda01b784f7806de1c3201b783bb806de153e01b781d8806de076601b78162806de058601b78311806de06de01b7836f806de14ca01b783ef806de14d201b786b2806de0dde01b78366806de0dee01b78364806de0d8a01b78511806de1bbe01b78557806de007201b7829a806de1c3601b787168142a015b0e8f0056c39ec015b00730056c27bc015b03b30056c18dc015b06310056c20dc015b0eaf0056c05fc015b00b50056c3864015b07770056c2a7c015b06230056c2dac015b02350056c3ac4015b060b0056c3a04015b02a50056c200c015b03a10056c0ec4015b02c50056c0b0c015b063b0056c0b24015b02c70056c1894015b061f0056c0dbc015b02970056c0d6c015b02bd0056c0a54015b05bd0056c3a4c015b02830056c37ac015b00ad00dbc1b7c036f01b70142c175c050b0eb70142c2734050b07b50142c2164050b083f0142c191c10a10283841080a0e0bbe0283810c80a0e05060285814281d560caa0742814ac39b4052b0625014ac1884052b067d014ac199c052b024d014ac37a4052b029f014ac25dc052b05e3014ac195c1091) (ReplayFast.packedGroup 3 0x3b8536800ee1aca003b8377800ee0d9a003b837b800ee0d92003b8362800ee1446003b86ef800ee0e2e003b8360800ee0e0a003b801d804360ff2010d8746804361442010d80af8387a00770e6d001dc01cc007703a1001dc27bc007703b1001dc214c00770be5001dc19940077000d001dc04340077003b00cfc0e4c033f0b7f05b4406461cda01918310806461cf6019184f78064607660191831b806460c620191841b806461d620191840180646054a019183058064602fe019181d88064605920191811a806460c7601918300806461d260191833e806460c4a019183338064604ae019181c0806461d2a019181b4806460c4601918651806461bd60191855a806461d1e01918039806461d5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b8312800ee156a003b8056800ee1d1e003b8039800ee0c6e003b841b800ee1d5e003b80bf800ee016a003b82b9800ee1c32003b83bb800ee153e003b8311800ee16d6003b81d0800ee0762003b8162800ee0586003b831d800ee0592003b811a800ee06de003b80c8800ee0dbe003b8585800ee1d06003b8532800ee14e6003b83ef800ee14d2) (ReplayFast.packedGroup 1 0x3b8736800ee1d62003b8305800ee054a003b81ac800ee0d72003b81ad800ee1cf6003b84f7800ee0766003b8318800ee0c02))))
def a1 : List (Nat × Nat) := [(29,0x7083541820b0057027c07002f), (219,0x1fc0f806a83041760ac04f826010007e03e810407c030), (225,0x3e01aa0c105d82b015009f04e026010007f03e81c40dc05e02080f807002f), (299,0x1fc0fc06d02f81780bb059026811603a), (321,0x38a0fe07c035817c0bb05c02dc13e087), (322,0xd600d506082ec15809f04c02000fa07102080f8070030), (330,0x7f03f01aa0be05e02ec1600ad04f821810803a), (331,0xc680e106a83041700ac04f82600fe07903700f8070030), (334,0xf807803901900b805802a4148088), (428,0x7083541820b0057027c13002f), (938,0x1974ba00d506082ec13e09804001f40f207102080f8070030), (1015,0x18a0b0054828013e0920488230114084)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f070f406ee1cda01bb8042806ee00fa01bb859f806ee0e4601bb83f782f92033f0e6d00cfc08d4033f0e7b00cfc27bc033f03b300cfc18c4033f063b00cfc1894033f03b100cfc0b24033f0eb100cfc200c033f02a500cfc05fc033f003b00cfc023c033f062300cfc295c033f02c700cfc340c033f019100cfc3a4c033f063900cfc3ad4033f061f00cfc18dc033f083700cfc182c033f00ad00cfc3a7c033f010d00cfc00e4033f06cd00cfc3594033f07df00cfc2994033f06df00cfc0e7c033f0cf700cfc02d4033f0e8f00cfc3864033f077700cfc2a7c033f0b6b00cfc3a04033f0de300cfc1b3c033f02c500cfc0b0c033f019f00ddc02ac0377099700ddc26340377072700dd402ae0b5e00ab82b5802ae13de00ab86f1802ae0d9e00ab8365802ae015601bd83aa806f60e4601bd8390806f602c601bd80af806f6122e01bd80ce82e0a033f0e6d00cfc08d4033f0e7b00cfc27bc033f03b300cfc18c4033f063b00cfc1894033f03b100cfc0b24033f0eb100cfc200c033f02a500cfc05fc033f003b00cfc023c033f062300cfc295c033f02c700cfc340c033f019100cfc3a4c033f063900cfc3ad4033f061f00cfc18dc033f083700cfc182c033f00ad00cfc3a7c033f010d00cfc00e4033f06cd00cfc3594033f07df00cfc2994033f06df00cfc2c64033f0e8100cfc0b14033f05bd00cfc211c033f039f00cfc33dc033f00b500cfc15cc033f0e8f00cfc3864033f077700cfc2a7c033f0b6b00cfc0e84033f0de300cfc1b3c033f06cb00cfc0b0c033f023900cfc1fbc033f088f00cfc214c033f037900cfc094c033f084100cfc1994033f064900cfc2734033f039300cfc0e5c033f037300cfc2c44033f019f00dec1b14037b072300dec1c9c037b092f00dec02ac037b01bd05cb4067e1cda019f82b58067e13de019f86f18067e0d9e019f81d88067e0766019f81628067e0586019f85578067e0eaa019f805583aa200730e6d001cc08d400730e7b001cc27bc007303b3001cc3ac40073060b001cc3a04007303b1001cc0b24007302c7001cc200c0073003b001cc023c00730eb5001cc0b1400730625001cc0a940073017f001cc188c00730a57001cc340c00730191001cc16f400730847001cc0e7c0073061f001cc18dc00730631001cc20dc007300ad001cc3a7c00730cf7001cc15ac007300b5001cc3a3c00730e19001cc1ddc00730a9f001cc2dac007302c3001cc18ec00730639001cc0dbc007306c9001cc3acc007306c5001cc288c00730ddf001cc058c0073019f001cc043400730e93001cc286400730aaf001cc00e4038f053500e3c38b4038f01bb00e3c1fbc038f0be500e3c3244038f050b00e3c02ac052d01bb801c806ee144601bb829a806ee1c5a01bb80b1806ee0ae601bb81d0806ee12f601bb8510806ee0bea01bb82a3806ee1afa01bb81c0806ee17aa050280cfc39b4033f0e7b00cfc27bc033f03b300cfc0ec4033f02c700cfc0b24033f0eb100cfc200c033f003b00cfc023c033f0eb500cfc1b24033f0a2300cfc3a3c033f0eb300cfc0a94033f062300cfc1894033f0a5700cfc340c033f039f00cfc15ac033f017f00cfc02d4033f057300cfc3864033f077700cfc2a7c033f063700cfc18c4033f083700cfc2dac033f03a100cfc08d4033f05ff00cfc0af4033f0a2100cfc3a64033f015f070f400ee1cda003b811a800ee1d62003b8152800ee0c16003b8056800ee02fe003b805a800ee1d1e003b873d800ee13de003b870c800ee0eee003b854f800ee0c46003b81d9800ee0c6e003b8318800ee106e003b85b5800ee1006003b81d8800ee0592003b8163800ee0c4a003b830f800ee0de6003b8532800ee0fbe003b8534800ee1aca003b8377800ee0d9a003b837b800ee1d66003b801d8067e14ae019f875a8067e1a06019f874f8067e0322019f80cf806ee070601bb82fb806ee0c0201bb850c806ee0156028480cfc27bc033f0d6500cfc1b34033f0eb300cfc0a94033f03b300cfc18ec033f063900cfc18c4033f03b100cfc0b24033f02c700cfc0434033f0e9300cfc2864033f0ce100cfc02ac0509019187368064614ae0191833e806460cce0191842f8064604a2019183a0837a2021b06830086c344c12f5003b801d8285a015b035b0056c180c0581008f87368023e1cf6008f84f78023e1bc6008f83678023e0076008f83928023e0d8a008f8047802b6155e00ad82b4802b6142e00ad8366802b602fe00ad805a802b61d1e00ad870c802b60eee00ad854f802b60c4600ad81d9802b60c6e00ad8318802b6106e00ad85b5802b61d6200ad8305802b6054a00ad8401802b6076200ad8162802b6058600ad8164802b6058e00ad8312802b60c4200ad830f802b6074e00ad8056804360eaa010d86f5804360bee010d82ef804360506010d833e8043604ae06668056c39b4015b06c50056c0e84015b09ef0056c0ecc015b00850056c01f4015b07c90056c2f94015b0a230056c17fc1d6d008f87368023e1cf6008f84f78023e0766008f831b8023e0c62008f841b8023e0076008f850b8023e0d9a008f86b28023e0fbe008f85328023e0dbe008f858c8023e1bc6008f83678023e0e4a008f87478023e1d5e008f80bf8023e016a008f870c8023e0eee008f854f8023e0c46008f85b58023e1d62008f83058023e054a008f84018023e0742008f83658023e0c76008f81d88023e0592008f811a8023e0c4a008f83108023e06d6008f83008023e1946008f874a8023e1d26008f835c8023e1bd6008f85158023e06d2008f833e8023e0cce008f814a8023e06b6008f82b08023e04ae008f874d8023e1446008f83798023e0702008f80c68023e1caa008f8047802b6072600ad80c1802b60cca00ad81c582dd200770e6d001dc3ac40077060b001dc0a9400770e7b001dc27bc007703b1001dc0ecc007702c5001dc0b0c00770631001dc189400770623001dc0d6400770ca3001dc1ae40077035b001dc00ec015b05610056c15ac015b04f90056c198c09f5) (ReplayFast.packedGroup 3 0x3b8515800ee14ca003b8366800ee015606f2801cc39b400730e7b001cc05fc007300b5001cc15cc00730e8f001cc27bc00730e19001cc1ddc00730a9f001cc188c007303b3001cc18dc00730631001cc20dc00730b6b001cc08d400730eb1001cc182c00730e81001cc0a9400730803001cc0e8400730de3001cc1b3c007306cb001cc0ec4007302c5001cc0b0c007302c9001cc0b1c00730625001cc00ec0073056b001cc023c00730a57001cc3ad400730d03001cc0e7c00730191001cc16f400730847001cc00e4033f06cd00cfc3594033f07df00cfc2994033f06df00cfc06ec033f019f00dec17dc037b05ff00dec1804037b02bd00dec02ac037b0e9900dec1c9c037b09c900dec288c037b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3981d0800e61d6200398152800e60c1600398740800e602fe003985b5800e6016a0039801c800ee06fe003b815d800ee057e003b8750800ee1d4e003b8727800ee110e003b874c800ee1cfe003b84bd800ee0726003b8105800ee0d1a003b8341800ee10de003b8757800ee1bc2003b84cc800ee036e003b8142800ee0386003b83ef800ee142e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3981d8800e607660039870c800e61bc600398163800e605920039831b800e60c620039831c800e60c7600398161800e60eee00398367800e6106e0039854f800e61d1e) (ReplayFast.packedGroup 0 0x398311800e6046a0039873d800e613de))))))
def a2 : List (Nat × Nat) := [(28,0x70835418209f), (86,0x3e41c20c105f02f01600a0), (134,0x1c507b03d01c80c105f02ec1700b705782b0128084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58f83688163e0daa058f84928163e1246058f807e8163e01f6058f82d48163e0b22058f82c7816860b4206af852181abe141206af86ff829520c6f00af031bc04dc0c6f018d031bc278c0c6f01b90492418c6076606318318818de0c6e06af801c81abe007606ea8138c18e404e30271044041a9600f206a582a3832d20c770615075140bc605e2063b8408818ee15ee09d28309c1ac40c27063d0357408860c1e02218607808860baa0221810580886044208d88083c2d64020f01070309c37740c2701490309c1a940c2709210309c28dc0c270a7d0521417f6114605fd8433817f6065608ca8082c16bc020b010502fec04b40bfb01b1033c408f60bf2023d8105808f60c72023d811e822f20b9f09bd02e7c22440b9f088102e7c173c0bfb01fd04234030e1bd600c384cc8030a0b5f05af04ef40d4e06a600de82e5c172c0f8902c981d880b26076602c98164817f60c7605fd830983822066b056b019ac075401850233811980cd604220e94806fc17f401bf033504554036e076600db81d88036e01b600df806f81dce0d320773834b8140205ff07a9017fc1f7c05ff0e6b017fc1dcc10610069817f83902000f054d0003c01a4000f00070496423ee13de08fb803880302016700b3047dc003c11f7002b0488400c600620a30829bc14dc18f100b18372802c60dc200b18058823ee0ac208fb82b6823ee00e60bbe801ec00f411f70117047d41ef60dce07bd837181ef604ce07bc85c0c2fb41703021105f74085617020215811b808560baa0215810a82e0e1362020a85c0c08dc170305d505c0c26c4170308df05c0c076404150b7f87368358a16fb0e6d06f742dee1cda0dde85bcc39b41b950b7787368373216eb0e6d06b342dce1cda0d5885b8c39b41b9d0b6f87368374216db0e6d06c242dae1cda0dd685b4c39b41b350b6787368375216cb0e6d06fd42d861cda0d7485abc39b41b5d0b558736835b216a30e6d06f642d3e1cda0e0485a3c39b41aa50b3587368355216570e6d06ae42c9e1cda0d828592c39b41c290b238736835ea16430e6d06ad42c7e1cda0d20858dc39b419c90b1587368352216170e6d068442c261cda0ce88582c39b41a890b0387368346216030e6d068b42bfe1cda0d02857ac39b41a850aef873682de215bf0e6d05bd42b761cda0d0e856dc39b416f90ad9873682dda15ab0e6d069442b4e1cda0d3c8568c39b419f90acd8736834e215970e6d069942b1e1cda0ccc8561c39b419fd0ac1873683532156b0e6d067942abe1cda0d4e8553c39b41a610aa587368349215430e6d068342a161cda0d1e8541c39b41a4d0a6d8736833da14d70e6d05b9429a61cda0cf48531c39b41b610a5f8736834d214bb0e6d06a54296e1cda0d40852cc39b41a6d0a57873682d5a14830e6d0623428fe1cda0b608509c39b416a10a01873682d9a13ff0e6d05aa427361cda0b4e84e4c39b418850997873682cd2131b0e6d05b24261e1cda0c4084bbc39b4163d0973873682c6a12df0e6d0581425ae1cda0b2684b4c39b415dd0963873682bd212c30e6d057f4257e1cda0b2284acc39b41649092f873682c02122f0e6d0590423861cda0be4846dc39b419510895873682c12111f0e6d06534221e1cda0b2a8438c39b415b5086f873682b7210c70e6d056f4217e1cda0ad8842cc39b418750857873682b5210a70e6d061c421461cda0c368422c39b4154d0843873682b0210830e6d055a420fe1cda0c32841bc39b418d9083587368322a103b0e6d06354206e1cda0c30840bc39b418d108158736830ba101f0e6d0616420361cda0aae8404c39b41851080787368318a0ff70e6d063041fe61cda0ad283fac39b4158d07f38736833120fbb0e6d056841f5e1cda0c8483e9c39b4154907d1873682a0a0f970e6d051f41f061cda0a6a83dbc39b414b507b5873682a820f1b0e6d061341dee1cda0c2483b8c39b418450765873682f820ec70e6d052f41d861cda0a8483afc39b414b10759873682f7a0eab0e6d061041d461cda0c1e83a7c39b414ad07458736829020e870e6d065141d061cda0cc2838dc39b414c507198736832820e2f0e6d056641ae61cda081a8356c39b4177906ab8736833020d530e6d040b41a8e1cda0bc68346c39b417a50685873682f420d070e6d040e41a061cda0cbe833fc39b41029067d873682f620cd70e6d05e64199e1cda0bca8332c39b40fa10663873682eaa0ca70e6d03fd419261cda0808831cc39b40fb90635873681fe20c670e6d065d418961cda07d28311c39b4101d061f87368201a0c170e6d03eb4180e1cda080c8300c39b4177505ff87368305a0bef0e6d03f94178e1cda07c0828bc39b41729050387368324a09f70e6d052e413e61cda0c8e8265c39b4174d045b873681dc208630e6d065940e7e1cda0cb081b5c39b40ef5035b873681d9206b30e6d03ac40d361cda07508181c39b40ec502c7873681d8205870e6d03a740b061cda075e815fc39b40e2d02bd87368258a05770e6d038c40a961cda0a12814cc39b40e350297873681f2a052b0e6d035140a1e1cda06aa8142c39b40d590281873681a0204a70e6d033f409461cda06848120c39b412c1023587368257a045b0e6d033e408661cda096a8105c39b40ccd01cf8736819220083090b0020c37e40083004105f6407261cda01c9815680726048201c98140807260cfa08da80e3c15cc038f057100e3c1fd4038f0663022d4070e069a096e80dec39b4037b06c500dec2884037b0be500dec2abc037b015f00dec000c1129016d80b6806f602de09fe80ddc073c037701c90290406de1a0a0cfa80cfc13cc033f0171028b406460c660191831a817d202ff0e6d00bfc217c02ff086500bfc08640cf900b583bb802d6153e00b581c6802d60c4600b58379802d614ca00b585a3802d614d200b5837b81bba015706d70055c1b44015706f90055c1c240157015d03c64023e1cda008f81568023e0532008f833e8023e045a008f81208023e050e008f83db8023e0ca60742801dc0c0c1bc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc10002c0ec4000b06eb0002c0484000b01230002c046c000b00190002c0324000b00c50002c032c000b00cd0002c31d4000b0e670002c37e4000b0a390002c2a8c000b00f10002c00140177091f005dc1cdc01770027005dc15d401770593039d402a6018200a9805d802a614c200a981c3802a60152015d81d780576039a015d836f805760e3a015d836e80576067e08688072c06d401cb01b30072c057401cb0c490072c0394123106af80b081abe1cbe06af80ce820020b53077702d4c0eb40b530cd702d4c1c0414fd05a18532816861ad605a1836e816860ed606f282c8c1b440b2306d502c8c37d413f5058f86d2824e2037303b100dcc368c03730d1b056740406037201018517804060202) (ReplayFast.packedGroup 2 0x11b82ea8046e0bf6011b81d98046e0762011b86b482aea01e305330078c14c401e300c10078c032c0d1d00bb8151802ee0e3a0e028013c1504004f054303ff400661abe0019852180066004e091e8002c000c000b0a9d0002c15c4000b0c870002c14d4000b09ab0002c31dc000b))))
def a3 : List (Nat × Nat) := [(2,0x460180079027810407c03801800a404001f00e806402200e), (3,0x4b007802f01680a8022005), (12,0xd6211e02b015009e03e010007c03a00e), (19,0x18004101f00f0070030017808c04000e), (24,0x8f01840bc03e01d807c03a016), (29,0x1c20dc06c033c13e091), (30,0x8801c40c203000e8044018008), (32,0xba411004e02600a0041018004401c008), (52,0x1fa0e105e0274134099), (71,0x1fc0f806f83581760b805b82c815e09f04d823810803b), (84,0xed665e31a85001dc0de06001e408203c01c00c004001f), (85,0xd6065d0b8033019008003c81c40dc030), (88,0x1c406002000e206e036014008202f), (89,0x47807602f010007c02c00b), (90,0x1abc38817e07f03e01aa08003c01b80bc03e), (93,0x19781820bf05b80e806c02e), (97,0x2800d505b02b815008002080f0060020), (109,0x1c50728300080005), (111,0x2000ff07c83d01b00b7), (114,0x2fa08003e81e40e206e036012408a038), (120,0x18004f02080f8078038018008003e013), (128,0xcba1c508f839019c08003f81b80bc054028013c07c00e), (130,0x8003e81e40c205e027813405a020), (131,0x6b12aa053810007d03701840b0054027812407c03b010007c01c004), (141,0x7141e40e106f033c1920b70500274132092), (182,0xd600ce05701fc0e206f), (191,0x6f02f81760b7050027c11c084), (200,0x1b20d505e02e01640a4), (207,0x7f03e019c0ae03f01e00e206f), (219,0x1fc0ce05701c40de064), (220,0x32e87142c00e004001780aa020), (221,0x3f81f80f804081e00e2041), (222,0x5f809402a013009003c81c4060026), (225,0x1fe0fd07a03841b80bb), (227,0x7141f80cc064027008203d), (228,0xe105d82dc15e0a704f8238108037), (231,0x7903a81cc0e4), (261,0x49022810c084), (266,0x2ec16e09d04c8248122084), (268,0x1e40ea05f02dc1640b0054829812c088), (272,0xdc05d82dc1520a004e8264124084), (278,0xbb04f826c10c084), (281,0x1b00c105b827c132094), (282,0x8003e41e20e806c03401700b0), (286,0xe806282dc1600a90490244114084), (288,0x6803341600a9050024812208e), (296,0xaf049024411e084), (297,0xcf057824811e084), (312,0xd006283041520a0049024411c08a), (320,0xf2077839019e0af), (322,0xff07903bc1c80cf), (323,0x4001f20f607903a81b00a9), (330,0xff07903c41de0e4), (331,0x2e8027804401e), (332,0x5d22d3827804401e), (338,0x2d4827804401e), (349,0x1748b52022), (350,0x6f033c1760a004f826c132084), (351,0x1740b4e022), (352,0x7702f815e0ad054824811c084), (353,0xcf049024411e084), (355,0x6803341520a0049024411c08c), (356,0x7141aa0c1056028013a090), (376,0x1f20f207083581a80cf0500274124091), (383,0x6b108083040fc070), (385,0xcd056824811a086), (410,0xa001e40c204101f00f0060020), (422,0x78833c19a0a90500248122084), (425,0x1fe0f907a03601820b7), (428,0xf207883bc1c80cf), (429,0xf2076839819a0ad), (437,0xc90548248114089), (463,0xff07c83b81c80de06a030417c092), (536,0xff07c83c81c80d4067830417c092), (557,0x7903981c80cd06082ec15a0a9), (613,0x6803341600a004c824812208e), (636,0x8003fc1c80d406782f816e092), (637,0x7903c41c80cf06682ec15a0a9), (641,0x8003fc1fa0f506782f816e092), (651,0x3c81e20ed05c02b41520a6), (667,0x8c018409203801b807c032005), (711,0xd6065d0e2858010006102f016009e020), (712,0xcba1c50b0038012608003f813c03e019), (720,0x38185e01f80f807801c8092019), (724,0x1d58d5e0f003f81bc0c804f), (727,0x5f010007d03c818409a02d), (741,0xd604f026012e089), (743,0x3401980b805802ac1520a60488238110084), (753,0x1dc0ed073039017c0b0057829810c084), (763,0xcf04f824811e084), (766,0x1fe0fc07d03e01ec0e006f033c1800be), (767,0xe505d022810c03a), (768,0xf206a033c1820be04f8274124084), (769,0xf206a033c17c0a004f8274124084), (773,0x1e40e406f034019e0ca06302bc124084), (777,0x2000f9072835c18a0b8), (783,0xeac72d07b03c81dc0ea074039018c0a6), (785,0x1e40ee07202f81600af054824811c084), (786,0x3b01760b00568248118086), (792,0x1c5070835413e091), (793,0xf107703141760b705782b413e03a), (794,0x9f049024411e084), (795,0x10007f03c81b809e04101b807c034019), (796,0x18a0a90490244114089), (797,0x1b80ad0500274128091), (804,0xf207883bc1c80af), (809,0xff07903bc1c80af), (817,0x6f035c17c0bb050027c11c084), (818,0xad049024411a086), (819,0x4001e40f107603901a00cd06082b411802c), (821,0x3c81bc0db066827c13a099049023810801e), (830,0x7f83f41f20f207703901bc0d406682fc132092), (831,0x3fc1f00f207783a41c80c8), (832,0x10007903c41dc0e406803341600a9), (833,0x10007c83c81e20ee072034019a0b0), (834,0x3c81bc0d406782f814009f04c823810801e), (838,0x3f01e40dd06a033c1980be050027c124084), (849,0x1dc0e605f02d815e0aa04f824810c084), (850,0x8003881b80d805001e00b405200c), (852,0x6f02f814009f04b0248112084), (853,0xf206e035019a09f04e826412e084), (854,0x10007903c41d00d40678314160084), (855,0x10007d03c81d80e206e034013c09a038), (860,0xba011e04f015c09e03e011008003200e), (907,0xfe07e03e4180011), (908,0x7903841b00be05b827c132092), (909,0xf907903c41d40e9), (928,0xf2078839017c0af054824811c084), (929,0x7903841b00bb05b827c132092), (930,0x7703781b80d0067833417c0bb04f827412404e), (935,0xaf04f824811e084), (936,0x555060027808001e), (938,0x555060027008001c), (940,0x174013801c), (943,0x8003e41e20e806c033c19a0b7), (944,0xee06783141760b705802bc15a092), (945,0x7903c419a0bb05b82bc15a092), (946,0x174013c01e), (952,0x55507f03300fc04c), (957,0x55507f03800fc060), (966,0x55507f02600fc018), (986,0x76a2d381680ac054), (987,0x10007c83a81d00e405f02dc15e036), (990,0x71015e0a9053024411c08b), (992,0xbf45d107883341920bb05c0248058028), (997,0x57027812407f030817c0a802e), (1000,0xcf064831c1760ad04e824810804f), (1001,0x7c83c81c20bb05b827c132092), (1003,0x3e41c20cd05e0274132092), (1006,0x3e41e40cf05f02ec1700a004f826412c092), (1017,0xee05b82bc15a0a904c824811c084), (1018,0x7903981c80cd05d82c015a0a4), (1020,0x1ac019c09e04901fc0c205f), (1021,0xaaa0e005602480c002c), (1027,0xaaa0e005702480c002e), (1028,0x555057026005c018), (1030,0x1740130018), (1031,0x55504f027003c01c), (1034,0x55506002a0080028), (1035,0xaaa0a804f00a004401e), (1037,0x55507002a00c0028), (1038,0xaaa0a804c0248050018), (1050,0x3d41cc0e406682ec1600ad), (1051,0xaaa0e006001800a8040), (1055,0x55507002780c001e), (1056,0x1c20d8067831417c0bb05c027c132092), (1057,0x15541e40f006002480e0040), (1058,0x15541e40f004e02480e001c), (1064,0x5550640300090040), (1065,0x55507e02b00f802c), (1067,0x3b81d80de06e036c1a00cf066824812004e), (1068,0x55507f02780fc01e), (1071,0xba00c1050824803c018), (1073,0xba00c1050824803c01c), (1079,0xba40c10508078038018), (1080,0xba00c10508248038018), (1091,0xf2078027012407003501980c801c), (1095,0x56027012406a033019005801c), (1098,0x3c81cc0cd05e02b4152091), (1133,0x7903b01cc0dc067833419208c), (1136,0x1740120010), (1149,0x1c40a0010407c03c01c00bc040011), (1163,0x3e41e40f1070833c15a091), (1175,0x38419a0ad054827c124091), (1196,0x4001f20f2078833c15a091), (1199,0x8003e41e40f1068033c15a091), (1200,0x34015a0a9050024812208e), (1201,0x8003e41e40f1077034015a091), (1204,0x3e41e40f1070833415e091), (1205,0x3c419a0a9050027c124091), (1207,0x34015a0a9050027c124091), (1209,0xba009c04c02480c2021), (1211,0x6803241600ad050024812208e), (1219,0x55507803300e004c), (1222,0x2000ff07903901bc0c105f02bc15208e), (1227,0xf2078027812407003501980c801e), (1252,0x555056027805801e), (1254,0x79039019e0be05782a814c09f), (1279,0xf2072033c17c0af0550298124084), (1280,0x1fe0f907903901bc0d406082f815e092), (1289,0xaaa0ae054024805c028), (1311,0x7d83c81dc0e607203781ac0d0067832010c04e), (1312,0x55507f02700fc01c), (1323,0xfd07903b41cc0ad), (1324,0x3f01f20f006082b81240710260104060020), (1325,0x1fe0f9079033c1920c506082f8124045), (1326,0x1fe0f9079033c19a0c506082f8124045), (1327,0xe283fc1f20f2067830416e092), (1329,0xc6810007f83e41e40cf06282b808203f), (1332,0x1e40e4067830417c0b005782b4124084), (1333,0x7903901bc0d0067833417c0b0057824810804e), (1334,0xf2072033c17c0bb05802bc124084), (1345,0xf2072033c17c0bb05802bc124084), (1346,0x1f20c905d82e01600ad0548274124084), (1360,0xcf06683041600a904e8248122084), (1362,0x6783241600ad0500248122084), (1363,0x68033c1600a00490244118084), (1367,0x4001fe0f907903901bc0d606a034019e0cd06402f810c04e), (1370,0x1c5079033c19a0be05b82c015e092), (1376,0xfc07c83c01820ae0490104060020), (1377,0x634057027808203f), (1379,0x1fe0f907903b81c80e106a030417c092), (1381,0x63405b027808203f), (1382,0x3c81dc0e406f035019e0c9049024410804e), (1384,0xf206a033c17c0b7050027c124084), (1385,0xaaa0fc05402480f8028), (1386,0x3fc1f20f207203781a80c105f02dc124036), (1388,0x7802b8124090038007c01e004), (1389,0xf2072033c1820be05782a4124084), (1390,0x7142fc0c105e02ec1700b7049021010007f037017807c03a), (1391,0x1e40e4067830417c0af054824811c084), (1399,0x1e40ee072030417c0af054824811c084), (1402,0x1e40ee072030417c0af056824811c084), (1407,0x1e40ee07202f81760b0057824811c084), (1408,0x3c81bc0d406782f81760a004f824811c084), (1409,0x3c81dc0e406f03501a00cf064824811c04e), (1410,0x3b817c0bc05d82c015e0ad049023c10803a), (1412,0xee06f033c1940c6049024410804e), (1413,0xba00dc0608230038018), (1418,0x6783341600ad0500248122084), (1421,0x2e804001820be05c02b4038010), (1423,0xc906082c015e0ad04e8248122084), (1424,0x7883341760b00568248118086), (1425,0x1c407902b41520a4049024410c085), (1426,0x1e40e406782ec15e0ad053027c124084), (1427,0xba009c04c024c082021), (1429,0xc90490244114089), (1434,0x7141e40e4070837819e0cd065031815e092), (1443,0x6890e2833c1820be05782a412404c), (1447,0x19701740ae056027813809003d0104076030), (1448,0xde06782f81760a004f8264124084), (1450,0x2e80260124037011005c014004), (1451,0x174012006e028013c07c03701780a4040019), (1456,0x2e8030414009404401e40c2059), (1458,0x2020fe07c83c4180011), (1459,0x1fe0f907903901c20de06a033c17c092), (1460,0x3fc1fa0fb07c83c81e20b7), (1461,0x2000ff07c83c81dc0e406f035017c092), (1462,0x10007c83c41b00cd05c02c0152091), (1463,0x10007f83f41f20f207783901b80c1), (1464,0x10007f83f41f60f907903bc1c80b8), (1465,0x34484001c80cf05801f00e004c), (1466,0x1c406a830414009d04d0264124084), (1467,0x4001fe0fd07903b81c80de06a02f8174092), (1468,0x3fc1fa0fb07903b81c80de06a02f8174092), (1469,0x2e8035418a0c105d827c03c01c), (1470,0xee06282f81760b005782b412403a), (1471,0x79039016e0af055829c124084), (1472,0x174816e09c04b8078038018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3310017c073c005f02dd0017c0e6c005f03a50017c1884005f062b0017c05f4005f067d0017c0e1c005f06e90017c1974005f03070017c1824005f06270017c0ecc005f03b10017c00bc00f307db003cc187400f306b3003cc383c00f305b7003cc16e400f30df3003cc172400f305c5003cc08a400f307df003cc2c6400f306cf003cc0e3c00f30339003cc0be400f306cb003cc2b3c00f3025d003cc2f7400f30aa9003cc185c00f30227003cc0ae400f30975003cc25e400f30897003cc229400f30371003cc21b400f30391003cc0d1400f30e4d003cc23d400f3038b003cc083400f30b41003cc22ec00f30337003cc1c7c00f300790049c1fc4012707eb0049c1b2401270a190049c2cc4012707870049c158c0127004f0049c381c01270a230049c054c012701830049c024c1b51033780eb80cde167e0337871a80cde02a206928113c185c044f08d30113c25fc044f08b30113c0d14044f08a50113c08ac044f0227044b409760dd6025d818280976067a025d81a4809760c52025d8142809761142025d81d9809760c4e025d8310809760c56025d80be809760c12025d833e809760fb6025d830e809760452025d819c809760b8a025d82db809760c22025d815880976066e025d84ba8097606e208968017c0cf4005f06eb0017c0c14005f08a10017c0ecc005f06270017c18a4005f06210017c05f4005f06090017c19f4005f07db0017c1874005f02290017c0ce4005f03310017c073c005f02dd0017c1714005f05c90017c16dc005f03a50017c0e1c005f06e90017c1974005f03070017c1b34005f0a1d0017c1b24005f0a190017c1b14005f05610017c1d64005f025d0017c25f4005f08bf0017c33b4005f0e2f0017c0d3c005f06110017c0ac4005f03370017c00bc0ec9034f836680d3e142e034f850c80d3e0c12034f832e80d3e17ba034f850d80d3e1552034f870380d3e0c2e034f804a80d3e1b0209ea812ec1b3404bb06c9012ec1b1404bb0759012ec287404bb0a19012ec158404bb05c5012ec172404bb05b9012ec0cf404bb0629012ec0abc04bb02b9012ec2f7404bb0979012ec286c04bb0765012ec2aa404bb08a5012ec154c04bb0617012ec0d1404bb08b3012ec0de404bb025d01a7c32dc069f08bb072840cde0c520337830480cde0cba0337845680cde0662033780e780cde0dd60337816e80cde07660337831080cde02fa0337833e80cde0c3a033782e280cde0b92033786f980cde0b6e033783ed80cde070e033781d280cde10e60337817c80cde071e0337819e80cde11360337844e80cde0bea033781c880cde073a0337852b80cde0632033781c080cde17ba0337815780cde12fa0337845f80cde066e034f86ed80d3e0d9a034f850e80d3e0d92034f850c80d3e1c5e034f867680d3e1446034f82b080d3e0122034f82b780d3e01a600c0819bc1ba4066f06eb019bc1b3c066f06cb019bc1f7c066f0b19019bc2b3c066f0b41019bc0424066f033701a7c075c069f0b3f01a7c259c069f0e3501a7c061c12b90337838f80cde00f2033783f480cde0fe20337836480cde14320337867680cde1996033782b180cde02a60337851180cde01220337804983062060f06190724408a60b8a022982db808a6137202298442808a604520974806cc182401b3065d006cc1bac01b303b3006cc20e401b302fb006cc21cc01b302d5006cc0b4c01b3060b006cc0b9c01b302c3006cc17dc01b308d3006cc200c01b306a7006cc184401b30a0d006cc18fc01b3086d006cc0a6c01b305e50718401e60c1200798374801e60dd6007981d9801e60762007986ce801e60fc60079806c801e60e3e00798280801e6099a0079827a801e610720079817d801e610e6007984ec801e605aa00798169801e6097200798305801e605ce007982b1801e600f20307826980c1e19da030781b180c1e19e2030780b880c1e00ca093e8076c018401db014b0076c241c01db00ed033840b8e0faa02e3812f80b8e13ee02e3835680b8e063202e381858073a05970b1d0165c260c059709810165c16f4059705cd0165c191c059706550165c0b9c0597083d0165c19040e8d01d3855e8074e18fe01d3801082ee2039b07df00e6c2994039b07a900e6c074c039b01cd0165c2d04059706dd0165c27140597033b00e740a7e0406029f81d980a7e0762029f83dd80a7e0502029f817180a7e0d2e029f816580a7e0fee0890813bc0c1c0f71025983ea82222049b062d0126c1954049b02770126c1a74039d023b8306808ee0c4a023b82e3808ee045a023b8105808ee049a029e809bc1b3c026f023b009bc26cc026f069b009bc0964026f0a23009bc1b24026f0727009bc1c74026f05df04f3402be015e0137809b8248a05470b1104a1406760d8a019d8365806760e4a019d839080676040a09b2805bc15ac016f0b19005bc1f7c016f07a9005bc073c016f039b005bc1de4016f0109005bc0ecc016f03b1005bc156c016f056d005bc15bc016f0571005bc24a4016f019d005bc066c016f095b005bc088c016f02a3005bc02dc066f0081019bc342c066f0b59019bc374c066f0d73019bc379c066f0d51019bc1b3c066f071d019bc1b2c066f02c5019bc2acc066f0a57039140b160eb202c5857082032054701090151c39ac054707df0151c2cb405470d23052a4088e0d920223850b8088e0d8a022381028088e0eb2022384328088e044608928108c21ac042308690108c0cdc0423033b00e7406ce0d9201b38362806ce11c201b38406806ce158601b38680806ce060e01b38100806ce046201b381088219202fb0b7700bec0cfc10d100eb8076803ae01d6017d8483805f602fa09128096c0e84025b06dd0096c04b41b9100fd80ba803f602ee0788807dc03ec01fb00fd00d9c168c036705ad03c4400ce00660cb880aec0ecc02bb03b100aec0b1402bb069900aec297c02bb04f900aec0d5402bb034f02d04048e0a66012382988048e017a0123806581a3a024303850090c15bc024308c90090c07ec1445) (ReplayFast.packedGroup 3 0x20d832e8083610e6020d872e80836068e098e80c1c07540307033500c1c0544127100d981d9803661bc600d986f9803661be2061c8049c00fc0127003705f7400960eb2002583b28009611c200258012831f200f306c9003cc286400f306c5003cc385c00f30765003cc238400f300cb0625400be0dd6002f8182800be0c12002f832e800be0692002f819e800be0c52002f8315800be0c42002f81d9800be050a002f80be800be1142002f8198800be039e002f816e800be005e0079841c801e605f600798439801e605aa00798169801e60c1600798173801e60bee00798469801e6140e00798472801e60cb200d88017c1bac005f06290017c0c14005f033d0017c0d24005f02850017c2284005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58d0037c03bc00df00e90037c049400df09450037c246c00df00ff0037c049c00df01530344401b600de006d826a801b60976006d803680fca00df02290037c01bc0107008301f5408a6096a0229803a80f8a02c301610114c23b4045305730114c33740453055705df404660fbe011985218046614ca0119808c81bca044f06e30113c0aac0dcd) (ReplayFast.packedGroup 1 0x1ac0184006b0da7001ac040c006b014b001ac0604006b0063001ac05c4006b00350037c312c00df0b930037c37dc00df00ed0037c299c00df))))
def a4 : List (Nat × Nat) := [(18,0xba009e04e02400c205c02c013c07c03b), (23,0x1c507f83f41f20e406d830016c099), (25,0x15006802800c005202400f806402200e), (26,0x12f03881840bc054028013c09a04802280f806002f014807c02200e), (54,0x3c01800ae0540240080031), (60,0x63406002d813c090030813c08203e01e00c0040016), (73,0xba409e04e0184082021), (87,0xbf02000fe07a037013c08201f), (91,0xd621c507e83981c80de06782f813e09604001e40ec071030813c08203d), (108,0x32f87141980c8), (117,0x2000e206e02e814009a045018008002200e), (125,0x3ab1c0c29c0ce03701900bc05002780ac04e00e), (126,0xeac703037819009e02f), (140,0xd620f803081680b2054), (144,0x2fc037019a0a004e825008203d), (145,0x180080027810407c03c01c008003e013), (150,0x3b583f018209203881b80c20500268104060020), (155,0x19781ec0ee07382f815e0a904700e806c02c), (174,0xe061c50bc03fc1e40cf066830417c0b704901c8092019), (176,0xc005702a012008003e81c40dc05c028013408203e), (190,0x2000ff07e83c81dc0e406f035017c092), (193,0xf206102f01600a004101f00f0060020), (206,0x6362e883b819e0be055027c05c028), (217,0x63407f833c17c0ae02080fc030010), (230,0x1ac41fe0fb07b039019e0c905302040f2041), (233,0x2aa02100b0050027811406e030010006402200a), (262,0x10007f83f41f20f107603a01b00bf), (264,0x10007f83f41e40ee072037817c0b7), (273,0x31a037819e0be04f825805c01c), (275,0x7101fe0bf), (285,0x3b018a0be05d82c81600ad04f824810c03a), (294,0x3dc1d40c505e02dc14e093), (300,0x1e20ee07603a01c80d40678314160084), (315,0x1fe0f3077033c17c09f), (335,0x1c5079033c17c0b005782a8150098048823010c04f), (337,0xeac7030be02000fa07a03a01c40cc03c), (354,0x2e8037817c0bb04f8258038018), (357,0x3b584001dc0de068033c1980b605702a014e07e), (369,0x10007e83c81e20e406a033c1920c505f82bc14e084), (387,0x2000ff07e83d01b609d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x919017cc0e64047102d580eb80b5601fe02d5808180b5600e602d5803e80b56010202d5809380b5602a202d5811480b56076202d581d980b5601ba02d5806b80b561aa202d5836780b560d9602d582c480b560b0202d5837580b56033602d580a280b5606fe02d581d680b56071a02d5841080b560e9602d5862880b56070a02d582b880b560ada02d5816980b56119e02d5846a80b5604ba02d5812d80b561b8e02d5860e80b5605aa02f9850780be60e4602f9847080be60eb202f9840680be6040602f980f180be6046e02f9843d80be6120202f980fa8133a05ab08eb016ac094c05ab02d5017cc1c8405f308e1017cc1d6405f3080d017cc07cc05f30237017cc1e7405f30b15025e40b56132202d582eb80b5617d602d581ce80b560c9a02d586ab80b560c3a02d5848c80b56073202d5811c80b5607ee02d5855580ee2047305d7011cc1f1c04730665011cc08e4117102d381d880b4e076602d3806e80b4e01ae02d386a880b4e0d9e02d3837580b4e071a02d3816980b560e4a02d5846880b560d8a02d5851180b56144202d5847080b560eb202d582eb80b56040202d5811780b5603e602d584e080b5613fa02d5831c821ea05a702ad0169c081405a7071d0169c1b2405a706c50169c288c05a70a210169c238405a707590169c175c05a709c70169c08bc05a701f30169c193405a708f90169c1f1c10f5025d836380976119e025d846a809760eca025d85fb8097617de025d812d809760e46025d83908097603e60af28114c1b84045306e50114c15b40e95012786858049e0762012783708049e0dc6012783728049e0dce012780308049e10520127813a8049e04f6012781538049e0516012781478049e024a0127809a8049e08f2012782378049e079e012785798049e137a012780ed81992024b06790092c15fc1271010380eb8040e0742010381c38040e0d26010380688040e02a2010380c28040e0332010380df8040e1a16010380938040e07620103809a8040e0dc2010383718040e0dca010383738040e00c20103857e8040e0eca0103813f8040e04ea010382b08040e054e010381458040e0526010382b68040e0d8a010383648040e0d9a010383688040e0daa010380b58040e024a010380b78040e193a010386528040e177e0103848a8040e150e010381ce8040e0732010280b5c054402d70d0b00b5c0ec402d706e500b5c1b8402d7055300b5c061402d705b500b5c04bc02d7072900b5c294402d705850499403fe03ae00ff81c3803fe010a00ff8022803fe022e00ff8349803fe02a200ff80c2803fe1a1600ff81d8803fe0dc200ff8371803fe0dca00ff8373803fe00c200ff813f803fe04fa00ff813a803fe0aa600ff813d803fe0ac200ff8153803fe052200ff8145803fe051e00ff8149803fe0ada00ff807f805ae024a016b82da805ae025e016b8394805ae14a2016b82c2824ca025f059d0097c166c0cdd012580eb804960d26012580a880496024e0125809a804960eca01258362804960e4a01258367804960da60125836b804960fbe012582bd80496091601258376804961a16012581d88049615fa01258373804960dca0125837080496037e012580cc80496030a0125855f80492024f09670093c15fc12710125850b804960d9a01258368804960daa012582b6804960ac2012580eb804960742012585df80496122a012581ce804960732012580818049614ca012583ef804960dae01258369804960d9e012580928049e0e4a012785438049e0d8a012785a18049e026a07648092c0e74024b0ba30092c2a5c024b018d0092c04d4024b048d0092c025c091d010381d68040e0dba0103804b803a201ff06e7007fc1b9401ff01d7007fc1b8401ff0561007fc2e6401ff01bf007fc066401ff0185007fc054401ff00d1007fc011401ff0afd007fc045c01ff0085007fc15b401ff06e3007fc0eb401ff03a1007fc05bc01ff0c9d007fc01bc01ff0ca5007fc2efc01ff0e75007fc245401ff0009007fc0e7401ff0399007fc1d9401ff06c5007fc1b2401ff06cd007fc1b4401ff06d5007fc2a1c01ff06dd007fc025c01d100ef82b2803be023a00ef80c68251a01db06e50076c1b8401db016f0076c329401db0b310076c2ccc01db008b05ce403a6072a00e98379803a6118a00e9808e803a61b1e0c50804bc1974012f08a9004bc227c012f038f004bc0e441265008383728020e0dc6008383708020e1b1a008384168020e121e008383d78020e011200b2803ac1b9c00eb06e5003ac1b8c00eb06e1003ac031400eb00cb003ac034400eb00d5003ac2e4400eb0a6f003ac363400eb00e9003ac243c00eb0097003ac02241221006f8373801be0dca006f8371801be0dc2006f808b801be00ea006f80eb801be008a006f8414801be0ac2006f82b6801be135a006f8013801be0192006f8062801be018e006f8065801be019a006f8067801be01a2006f806a801be02a2006f80c2801be14de006f8483801be1742006f85c7801be06c2006f81af801be00de008380b58020e02de0083836f8020e14ca008383ef8020e0dae008383698020e0d9e008383658020e0d8e0083815d8020e010600ed851b803b6191a00ed85c8803b61c5200ed8097803b601d200ed8382803b60d8200ed83da803b60f4e00ed860e803b60e2a00ed83c6803b60baa00ed8442803b611ae00ed81c7803b6072209328074c1b9401d306e10074c363401d3082d0074c1a7c01d3002b03d74020e0dbe008383708020e0ac2008383728020e00ea008381be8020e0eca0083842c8020e0d8a008383648020e0d9a008383688020e0daa008385438020e195a008385248020e09060083823b8020e0bae0083845f8020e1096008381cc8020e073a066e8037c26b400df00cb0037c15b400df05610037c0df400df0bb50037c2f0c00df08250037c014400df00890037c016c00df00990037c244400df085903d7401860dc60061815481b9a00ab0b19002ac1f7c00ab0a8f002ac015400c300610037c2e1c19a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2fd866b80bf605aa02fd81c380bf6038202fd809880bf6124602fd81d480bf6076202fd81d980bf601ba02fd806b80bf61aa202fd836780bf60d9602fd84ee80bf60b0e02fd80d880bf6028a02fd80a380bf606fe02fd81c680bf61b8e02fd817c80bf6119e02fd812180bf6060a02fd851180bf60e4602fd836480bf611c202fd83b280bf60d9a02fd838e80bf60f4e02fd836880bf61b4602fd82b680bf6183602fd80d280bf60eb202fd83d580bf60fbe02fd859880bf61c7a02fd85d980bf614ca02fd82cf80bf6101a02fd836e80bf60de602fd848c80bf6046e02fd82ea80bf615e202fd830c80bf60cba02fd81ce80bf605fa089e8182c0ec4060b03b30182c0374060b00d70182c3544060b06cf0182c1b2c060b06c70182c162c060b05810182c161c060b06eb0182c0e34060b0305019bc2884066f0721019bc1b24066f08e1019bc1d94066f06cd019bc1c74066f07a7019bc1b44066f0da3019bc15b4066f0759019bc1eac066f07df019bc38f4066f0bb3019bc07cc066f0615019bc2994066f080d019bc1e14066f0783019bc1bcc066f0237019bc1754066f063f057840c160bf2030582eb80c161b760305842d80c1610ba0305835d80c160c96030581af80c160b8a0305814080c161c260305812980c160fe60305831c80c1617ea030582b48241205f3025b017cc0a9c05f30727017cc206405f30a23017cc288405f30b13017cc183405f30beb017cc0e7405f3064d017cc2bcc05f3) (ReplayFast.packedGroup 1 0x2fd80eb80bf601fe02fd808180bf600e602fd803e80bf6010202fd809380bf602a202fd811480bf61c0202fd81d680bf60dd2))))
def a5 : List (Nat × Nat) := [(42,0xd6255403701900a004d01f00e006002f0148098040011), (48,0x71017e09f), (55,0x1c407f03001780b8055029813c09a04b01c40c204101f00bc02200e), (58,0x155038814102800f806002f010007c02200e), (65,0x2aa071025c11e01f00c005e02000f804401c004), (75,0x16007e83e81f20f607603a01780b804001840a0020), (116,0xed617807f03e81f00f0076030017608003f81840aa037), (118,0x35887102fc12e05b82000fe07103200f806002f), (119,0xbc02000fe07903a01840aa037), (127,0x6002fc0fe0710308154082011), (129,0x1800bf03f81c40c20550280104060020), (146,0x58010006102f01540a0020), (147,0x16005f82000fe06102a814008202e01600a0040010), (151,0x5c01000710328140060025), (181,0x50410007103281840aa05001e00e0060020), (276,0x7102800c004001fc082020), (284,0x7403901a80cc06282c015e0ad054824812208d), (302,0x2fd03f81800bf05e02d813c02c0140078038010), (361,0x38a0fe06002fc16c0b004f815407402e01600a0038010), (362,0xb8030017e07f03881b80c2055028010406e020), (380,0x6360b8035018a0bf05d82c015e09204001c40dc05001b00b0050010), (382,0x17006002fc15e09e03f81c40c806102a8140082020), (386,0x71428011c08c03001740b705802bc15a0a604f024810006102f01540a004101f00a0040010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4503174065616960195822480656082a0195824b806561cc604a680a9c14e41205010383748040e0dca010382b68040e1052010381e88040e07b2010381ee8040e07aa010381e98040e1c86010383178040e059a010384668040e1c960103817b8040e07b6010384b680ed2013709e9004dc06fc013700d1004dc15b401370561004dc2f1401370923004dc022c0137009b033a403a601fe00e981d6803a603ae00e981d0803a6070e00e98081803a606e200e98021803a6007e00e9801b803a6032a00e98370803a60dc600e98372803a60dce00e98030803a604fa00e98149803a6054e00e983b2803a60d8a00e98364803a60d9a00e98368803a60daa00e980a9803a6040a00e98039803a602de00e98058803a6193a00e984f4803a6073a00e98068803a6030a00e980cc803a6037e00e9873a803a6194a00e98076803a6150e00e9836b803a601d2025d8369809761696025d83678097617ee025d836581b1a040b04110102c0f3c040b04450102c11bc040b05d503344054e0dca015383708054e03ae015381bb8054e0102015384f48054e0332015380a98081602de020580d280816023a0c9e80a9c1b9402a706e100a9c020402a709e900a9c061402a70e7500a94069e082201a781e78069e088a01a7823c8069e03e6078480a9c1b9402a706e100a9c020402a709e900a9c06fc02a7018500a9c034402a7076500a9c1b1402a706c900a9c1b3402a706d100a9c1b5402a7056d00a9c1b8c02a70c9700a9c245402a7015300d3c0694034f0b8900d3c03b4034f0a8700d3c1b5c034f06f300d3c1b4c034f0b4b00d3c1b3c034f0bf700d3c1b2c0d8d01a581e7806961696048c80cac0eb4032b01d700cac0e1c032b057900cac0ec4032b03b300cac1ba4032b0e0100cac161c032b058100cac0384032b00dd00cac335c032b013100cac24dc032b015100cac0704032b018700cac248c032b019500d2c159c034b008100d2c02fc034b079100d2c244c034b056f00d2c15cc034b05a500d2c2534034b01a704d240656070e01958374806560762019582c0806560b0e019580eb8065602620195849b806560382019584ee80656030e019580a880656076601958070806561c02019581d68065619ae0195806b806560aee019580d2806560ade0195803e80656017e0195848a806560ad6019582b0806560b3e019584a580656032a09a080d2c0e1c034b01d700d2c0ec4034b03b300d2c0384034b0e0100d2c0eb4034b06e900d2c335c034b013100d2c1604034b058700d2c24dc034b01c100d2c248c034b09dd00d2c052c034b018700d2c0544034b00d700d2c0374034b010300d2c00dc034b003f00d2c010c034b037100d2c03fc034b057b00d2c0694040b00730102c3434040b095b0102c1dfc040b05a50102c167c040b076f0102c1cf4040b056b0102c2534040b0573005f40696070e01a581d880696076601a58070806961c0201a581d6806960dd201a5866b80696124601a5806b8069601ba01a580d28081606fe0205848a808161226020582cf808160b4a0205859880816156202058366808160d920205850b808160d8a020585118081604c608e080d2c0ec4034b03b300d2c0374034b00d700d2c3544034b06cf00d2c1bac034b01a50102c1c94040b06c50102c288c040b08e10102c1d94040b0201009340696076201a581d98069601ba01a5806b806961aa201a58367806960d9601a5836380696075a01a5810280696034a025d81568097604ba02d3830782fba040b06c70102c090c040b02b30102c2fc4040b0d950102c1d94040b0bf70102c1c8c040b07210102c078c137901a581c380696076201a581d98069601c201a5870080696075a01a583748069619ae01a58491806960dd601a584678069605a601a5810280696034a02fd816a80bf60d8a02fd847080bf6024e0a22816ac0ec405ab03b3016ac037405ab00d7016ac354405ab06cf016ac038405ab06c9016ac1c9c05ab06cd016ac2d0c05ab0b3106d14049e0d8a012785108049e101a012783ac8049e03c6012780f9821ea020700ff0081c075c020701030093c01cc024f007d0093c0204024f0127016ac054405ab0229016ac0ec405ab03b3016ac061c05ab00e1016ac0e1c05ab01d7016ac03fc05ab0103016ac01cc05ab007d016ac020405ab0127016ac054405ab0229016ac380405ab03ad016ac1ba405ab0cd7016ac070405ab0131016ac248c05ab03b1016ac0ecc05ab00dd016ac035c05ab0d51016ac1b3c05ab0587016ac1bac05ab01b1016ac0dfc05ab02d5017ec0bf4066f0337019cc0acc067302ad019cc371c06730205019cc1c9c06730a19019cc20640673071d019cc1b1406730a23019cc2884067306cd019cc15b406730c1b019cc175c06730da3019cc2ecc067307df019cc203406730a65019cc08c4067306dd019cc25bc06730901019cc185c06730dc3027b40cde024e033780a880cde0452033781d880cde07660337806e80cde01ae033786a880cde0d9e0337837480cde0262033782c380cde0362033781c380cde142e033783d180cde0e4a0337851580cde0d9a0337836280cde14460337851080cde0552033786d180cde11c2033782eb80cde0e3a033783ef80cde0ada0337860d80cde034a0337853280cde1c7a033785d980cde0dba0337859880cde0de60337840680cde0c2e033781cb80cde15560337844a8135a05fb0387017ec075c05fb00ff017ec040c05fb0073017ec01f405fb0081017ec049c05fb0151017ec08a405fb0e01017ec0eb405fb06e9017ec335c05fb01c1017ec04c405fb0923017ec0ec405fb03b3017ec037405fb00d7017ec354405fb06cf017ec0dfc05fb057b017ec0bf4066f0a17019bc27f4066f07a3019bc1c94066f08d5019bc2304066f06cd019bc1bb4066f06c5019bc288c066f0a21019bc368c066f08e1019bc1834066f05f9019bc175c066f07df019bc362c066f0399019bc192c066f0919019bc1c34066f039d019bc1694066f06ff019bc093c1091) (ReplayFast.packedGroup 3 0x730081c3274020709e90081c031c020700d10081c0664020701af0081c06fc02070b390081c306c02070ca50081c026c020703930081c04fc020701390081c04ec020701530081c0b4c020701350081c1d94020701950081c040c04bb06c5012ec097405fb0b4b017ec1b2405fb06f3017ec1b3405fb0a45017ec1b540da102d380c680b4e0b620946812ec061404bb0d1d012ec1e0413c1010383748040e1052010383708040e07a2010381ec8040e07ba010381ea8040e07a601038081809761c86025d80c6809760c5e025d872580f6a032b06e300cac1b84032b038d00cac157c032b053b00cac03bc032b0195012ec0f4404bb03d9012ec0f7404bb03d5012ec0f4c04bb03db012ec390c04bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6e300cac032c032b019900cac06fc032b02d300cac248c032b092500cac0694032b009d00cac0234032b0037033d404fe0dc2013f82b0804fe026a013f809f80656034a0195811480656033202d28081c0424020706e90081c1b84020705610081c20a4020706e70081c1b94020706e30081c044c0207010f0081c075c0207057b0081c0e340207) (ReplayFast.packedGroup 0 0x32b06e100cac1584032b06e700cac1b94032b))))
def a6 : List (Nat × Nat) := [(77,0xc005d82dc10007f037017808203e01d80dc06002f), (116,0x6002fc0fe07103081540a0041), (129,0xfa07b030017809e04d02580fe07103701840aa05102080f805e010), (147,0x5f805802b414009104700a0038018), (159,0x3880c0057027810007f030817c0b0055028810405c010), (169,0x4600b005501c0080032016), (202,0x7102820ae04f02000fe06e03081780b005502080f805c010), (210,0x71015c09e03c00b803c010), (211,0x1780ae04f026805c02c00f0070030010), (258,0x15c0a004f025805c02800f0070030010), (361,0xbc02000fe07902c0154070037), (362,0x17e438a17e05b02000fe07103501780aa03e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1958373806560dd201958084806560762019582c0806560b0e0195870080656013a019580eb80656070e0195815a80656048601958159806560dbe019583b28065614ca0195801b8065602660195855b8065619ce019584b380656028e019580a880656028a019581bf8065600fa0195804080656060a0a2280b7c0ec402df03b300b7c035c02df00dd00b7c354402df06cf00b7c1b2402df072500b7c1b3402df02b500b7c368c02df06df00b7c29940fbd013f8373804fe0762013f81d9804fe01ae013f806e804fe1aa2013f8367804fe0dd2013f8084804fe0b16013f82c4804fe01fe013f80eb804fe070e013f81c6804fe027e016f84fe805be142e016f8515805be0f46016f8469805be0e4a016f8366805be0e3a016f82b0805be17ba016f8362805be1b46016f82b6805be0206016f8470805be0fbe016f858b805be06e2016f8021805be007e016f8532805be057e016f83e6805be0f9e016f82ea805be02de01958510806560cd20195811580656041e019583c28065611e6019580f68082a02df056d00b7c154c02df056100b7c020402df0c9700b7c27a402df06f300b7c1ca402df03730087404fe0dce013f81d8804fe0766013f806b804fe01ba013f86a8804fe0d9e013f8365804fe0d8e013f8374804fe0212013f82c5804fe0b12013f8375804fe013a013f80eb804fe070e013f809f805be0d9a016f838e805be1b46016f82b6805be0fbe016f8532805be0dbe016f815c805be02ce016f83b2805be17ee016f8362805be0e4e016f82b0805be0aa6016f8081805be06e2016f8021805be0126016f85f8805be02d2016f8390805be0102016f84f4805be177e016f8394805be073a016f81b9805be0a8e016f84e381c8a02d3020300b4c099c02d301e300b4c240402d3088100b4c21ec02d302e102494059e0ada016781d88059e07660167806b8059e01ba016786a88059e0d9e016783748059e0212016782c38059e0dd6016780eb8059e072a0167801b8059e0266016780dc8059e12ce016780818059e1766016780a38059e06fe0167803e8059e0102016782b08059e0f4e016783938059e1032016783628059e1446016781018059e101a016783ac8059e046e0126809fc1b9c027f06e9009fc0424027f03b1009fc161c027f06eb009fc0274027f01d7009fc0e1c027f0395009fc1b24027f0a19009fc1b14027f0561009fc2384027f0203009fc04fc02cf0a1b00b3c368c02cf07df00b3c299402cf06df00b3c0ae402cf076500b3c00dc02cf013300b3c06e402cf096700b3c040c02cf014500b3c0dfc02cf007d00b3c020402cf057100b3c307402cf0a2300b3c1d6402cf080d00b3c08dc024d013f8373804fe0dd6013f8101804fe0ac2013f8362804fe0af2013f82bb804fe1c7e013f854f804fe0dd2013f8084804fe0762013f82c5804fe0b12013f82c0804fe1c02013f81d9804fe013a013f80eb804fe070e013f82bd804fe071a013f82b6804fe0aa6013f85ed804fe0206013f81b8804fe0086013f801f804fe006e013f8406804fe0eb2013f83b2804fe0572013f836f804fe0f3e013f8532804fe0dde013f855b804fe027e016784f48059e06fe0167803e8059e0102016780938288a027f0199009fc1ca4027f0373009fc043c027f06f7009fc24ac027f0c97009fc0e64027f0a21009fc099c027f0605009fc078c1175010f82ea8043e0c12010f86bf8043e0bea010f832f8043e1c4e0bc88081c1ba4020701090081c0ec4020701d70081c342c0207015103d0403fe03ae00ff807f8040e0dce010381d88040e0766010383758040e0dd2010387008040e0b0e010382c08040e01c2010380848040e02d20103807b8040e02ce010385988040e19ae0103849b8040e1b46010380a88040e0d9a0103850d8040e0d920103850b8040e0ada010383628040e056a0103815c8040e0eca0103850c8040e006e0748807fc027401ff01d7007fc03a401ff06e3007fc0ec401ff03b3007fc1ba401ff0e01007fc038401ff0169007fc059c01ff0b31007fc335c01ff0da3007fc0abc01ff06cd050b403a6055200e98155803a6054e00e98202803a60dbe00e981f8803a6092200e9850b803a614ca00e9801b803a60d9a00e983ef803a60dae00e986d1803a60da600e98370803a60dca00e985a5803a60d9e00e98148803a6135a00e98279803a60e4a00e98064803a6018e00e986c4803a60d8a00e983d3803a6085600e983ac803a6042a00e980f881e12013b01d7004ec0e1c013b00ff004ec03a4013b0109004ec043c013b06e9004ec1b84013b06e3004ec1b94013b06e7004ec0184013b027f004ec09f4013b0275004ec1584013b0553004ec0a44013b028b004ec0a3c013b0293004ec15b4013b02a7004ec02740207016f0081c285c0207025d0081c1b34020700c90081c031c020701990081c06bc020706d10081c306c020706d50081c06540207013f0081c0b4c020701a50081c00dc020707a70081c307402070a4f0081c0dcc020701410081c336c0207054f00814065602de0195850b806560d9a01958368806560daa0195837280656035e0195860d80656019201958370806560aa6019582c1806560b0a0195808f80656023a0195839480656034a019581b9806560f4e019580a08065619b6019582a78040a02830a2900a0c1b1c0283080500a0c1b74028306f300a0c2d2c0283065d00a0c0edc02830bfb00a0c17540be9010380b78040e142e010383668040e0da20103836a8040e14ca0103866d8040e0fbe010382a58040e0dae010383848040e0da6010383678040e0e4a010383628040e1446010385108040e182208e0804ec0424013b06e9004ec1b9c013b06e5004ec1b8c013b06e1004ec075c013b0103004ec0974013b00cb004ec06fc013b0195004ec0474013b013b004ec0504013b01a5004ec248c013b0925004ec027405fb008d033d40656027e0194812ec1b9404bb06e1012ec075c04bb0229012ec27a404bb0043012ec00fc04bb0037012ec01f4034d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25d80a28097606fe025d803e809760102025d82b880976183a025d8511809761442025d83ac80976101a025d80f9809760c0a025d80f18097619be025d811b809760586087a809fc0274027f01d7009fc0e1c027f06e7009fc0ec4027f03b3009fc1ba4027f0587009fc0374027f00d7009fc3544027f0109009fc04fc04bb016f012ec1b1404bb08e1012ec065404bb0a17012ec1e8c04bb06cd012ec1c7404bb0da3012ec15b404bb07df012ec299404bb06df012ec0adc04bb0765012ec00dc04bb0133012ec259c04bb0103012ec2ecc04bb037f012ec01f404bb0081012ec0e0c04bb056b012ec203404bb0a23012ec288404bb06f3012ec175c04bb0c89012ec2aac04bb0895026b406560d8a) (ReplayFast.packedGroup 2 0x25d8371809760762025d81d98097601ae025d806e809761aa2025d8367809760dd2025d8084809760b0e025d837580976013a025d80eb80976070e025d81ca8097613fa025d850b809761456025d8392809760d9a025d82b0809761b46025d83ef8097614ca025d836f809760562025d83b280976006e025d8099809760372025d84b3809760206))))
def a7 : List (Nat × Nat) := [(78,0x30017e07f03881840aa041), (116,0x2fc1780bb05b82000fc06102a810405c010), (127,0x1800bf05e01c40de06102a810405c010), (129,0x38a0c003881840aa04101f00f0070020), (135,0xf9079035018a0bc059029014009f04e8264124091), (159,0x1800bf05e02e80e206102a810405c010), (160,0x3b587101780b805702900f80780170070030010), (179,0x65d0e2830016c0af03881840aa04101f00ec03e010), (180,0x33c18a0af054828013c099048813009001e), (183,0x17e438a0bf05b81f80aa02e), (202,0x17e01800bf05d02dc15e0710308154082010), (302,0x2e8030017e0bb05b02b8122071030815408202e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d81c38097603ae025d803e8097600e6025d8374809760212025d804080976006e025d801f809760086025d81b88097602e2025d80718097601c2025d83758097602ce025d81be80976013a025d82be809760af6025d810d809760eca025d85fb809760126025d85f88097613f2025d8362809760d92025d8366809760da2025d86d1809760f56025d83ef80976162e025d858c809761062025d8532809760532025d836f809760d82025d8155809760542025d8382809760e4e025d869f809761c46025d83918097603e6025d83c280976051a025d8579809760e42025d8575809761652025d85d8809760302025d81ce8097619f2025d872c809761096025d836e809761b22025d82f880976069208e4810dc38040437038d010dc0ac404370225010dc1b7c0437079f010dc2994043707df010dc2adc04370da3010dc19dc043706cd010dc1b24043706c5010dc23840437080d010dc1d6404370201010dc1754043709b1010dc27cc04370861010dc083c04150167803e8059e00e60167804e8059e03ae016781c38059e0206016781d88059e0766016783748059e01ba0167806b8059e1aa2016780848059e0d9e016783658059e0d8e016780408059e007e016780b38086e0c1e021b80498086e0562021b822e8086e0d0e045880b3c0e1c02cf01d700b3c01f402cf007300b3c040c02cf03b100b3c1ba402cf010900b3c020402cf003f00b3c010c02cf037100b3c05c402cf03b300b3c035c02cf00dd00b3c354402cf00e300b3c038402cf058100b3c161c02cf06eb00b3c17b402cf05e700b3c0df402cf009d00b3c059c04370187010dc086c04bb0da3012ec1b3404bb0a1b012ec1b2404bb0a19012ec1b1404bb09e9012ec1d6404bb00d1012ec054404bb0615012ec39a404bb00f9049b4086e02e2021b80848086e00e6021b81be8086e03ae021b82be8086e0af6021b83ef8086e1066021b858b8086e14ca021b80ca8086e0d8a021b815f8086e0eb2021b83608086e0c2a021b830c8086e0e0a021b85118086e0dba021b869f8086e1c46021b86578086e0e3a0a1880cac2c64032b07df00cac1b3c032b017100cac0424032b007300cac075c032b06c900cac1c9c032b071d00cac27a4032b00d100cac0544032b0d2b00cac03e4126d0187815b803fa02cf003700b3c0ec402cf03b300b3c035c02cf00dd00b3c354402cf06cf00b3c1b2c02cf06c700b3c05c402cf010900b3c038c02cf01d700b3c15f402cf09f900b3c1d9402cf009300b3c1b1402cf061500b3c186402cf06c900b3c1c8c02cf06cd00b3c1c7402cf0da300b3c1f7c02cf0b1700b3c299402cf029900b3c1b7402cf06c100b3c32bc02cf0705069f403fe1c0200ff8375803fe071a00ff836f803fe0f3e00ff8460803fe14ca00ff810d803fe0fbe00ff855b803fe1b4600ff833b803fe0d9a00ff8364803fe0d8a00ff8470803fe040200ff8430803fe101a00ff83ac803fe043a00ff86b7803fe112e00ff80ec8082a01030d0b0040c05440d25007d804e801f60102007d807f801f60206007d81d8801f60766007d80b7801f601ba007d806b801f6027e007d80ca801f6142e007d8366801f61b46007d83ef801f614ca007d8362801f600fa06de809fc0aac027f02a7009fc138c027f0687026e4040e0dca0103814581b9a00fb009d003ec075c00fb0387003ec089c00fb02ab003ec0adc00fb03b1003ec0ecc00fb06e9003ec05bc00fb0765003ec161c00fb00dd003ec035c00fb0d51003ec042400fb0037003ec04cc00fb071d003ec342c00fb0967003ec051c00fb007d0081c1e9c02070a230081c18540eb100ff8040803fe070a00ff804e803fe03ae00ff81c3803fe0af600ff8371803fe076200ff81d9803fe0dd200ff8070803fe01ba00ff806b803fe1aa200ff8084803fe0d9e00ff807f8040e02ce0103809f8040e142e010385158040e0f46010383928040e0d9a010382b08040e0dda010386d18040e0206018783ef8061e007e018785328061e0f0e018783ac8061e0c2a0187830c8061e14460187836e8061e00fa018780b182efa02cf057900b3c15dc02cf06e300b3c38fc02cf0a9f00b3c1ba402cf010900b3c0ec402cf03b300b3c038402cf0e0100b3c0e1402cf01d700b3c1b7c02cf0cd700b3c299402cf07df00b3c368c02cf06cd00b3c1b2402cf0a1900b3c158402cf010300b3c00fc02cf075900b3c185402cf061900b3c288c02cf0bff00b3c01f402cf016305df404fe0dc6013f81d8804fe0766013f806b804fe01ba013f86a8804fe070e013f8157804fe0572013f83b2804fe006e013f8081804fe0ac2013f850c804fe0d9a013f80b381c7201ff06e3007fc0ec401ff03b3007fc035c01ff00dd007fc354401ff06cf007fc1b2c01ff06c7007fc1ba401ff0109007fc038401ff06eb007fc020401ff0385007fc027401ff01d7007fc0e1c01ff06c5007fc1b2401ff0727007fc1c9401ff06cd007fc158401ff0da3007fc040c01ff07df007fc2c6401ff0371007fc010c01ff0037007fc299401ff0787007fc1b7c01ff02b9007fc024c01ff0bf1007fc2fdc01ff0615007fc186401ff0169007fc1c8c01ff06dd007fc2cfc01ff016305df40206013a008180eb80206027e00818074802060dc6008181d88020607660081806e8020601ae008186a8802060d9e00818040803fe0d8a00ff8364803fe0e4a00ff8366803fe055e00ff86d1803fe0dbe00ff853281f7a010301d70040c02740103013f0040c03a4010306e30040c0ec4010303b30040c035c010300dd0040c3544010306cf0040c1ba4010301090040c1604010305870040c3804010300ff0040c0e1c0103038d0040c23840103025d0040c0abc010302ad0040c1b7c010307650040c2994010300370040c04cc010307df0040c2adc01030ce70040c259c01030da30040c0544010301870040c0dfc0103007d0040c020404cf06cd0133c0be404cf06c90133c1d2404cf0a230133c288404cf05710133c175c04cf0aed0133c07cc0eb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10900b1c020402c7003700b1c010c02c7037100b1c05c402c700e300b1c038402c7037d00b1c15f402c708c100b1c234c02c7076500b1c2fdc02c7009300b1c2fc402c709f900b1c17ec02c706c500b1c175402c706c900b1c1b3402c7071d00b1c1b4402c70da300b1c15b402c707ab00b1c1f7c02c70b1700b1c2c6402c7083100b1c299402c7029900b1c1b0402c7070500b1c34fc02c70a9100b1c034402c7018100b1c20ec02c707fd00b1c245402c7056b00b1c159c02c7039900b1c364402c7072100b1c264c02c701e300b1c19a402c70e8d00b1c1b7402c7027900b1c0bec02c701630133c26f408f5025d81d8809760766025d806b8097601ba025d86a8809760d9e025d8365809760d8e) (ReplayFast.packedGroup 2 0x10f82ea8043e0706010f82b58043e0ace010f83798043e1442010f80878099e1afe026787468099e0bb60267817d82f2202c7025d00b1c0ec402c703b300b1c035c02c700dd00b1c354402c706cf00b1c1b2c02c706c700b1c0e1c02c701d700b1c01f402c7007300b1c1ba402c7))))
def a8 : List (Nat × Nat) := [(62,0x6002fc0e206102a810405c010), (64,0x18008003081540a004502080f8060020), (127,0x7141fc0c005f82e81700b7057028012807e02a8070030010), (129,0x71017e0bd), (135,0x1dacbf00f206a03141780b2050027c13a0990490244082039), (159,0xe282fc1760b703f013009002e), (177,0x1c506002fc13c0710308154082010), (179,0x6002fc17a0710308154082010), (195,0x7141800bf05d02e016e0ae050027c12807e02a8070030010), (202,0x3589978bf20cf06002e816c07103201840b8058027810407c02f), (269,0x71419e0bf05d828013e07e02a8070030010), (302,0x1c506002fc1760710308154082010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f1004ec1b34013b06c5004ec148c013b06d1004ec1b54013b0777004ec1b64013b0a9f004ec01cc013b04f3004ec0754013b011d004ec38f4013b05b1004ec0324013b00c7004ec032c013b00e7004ec0544013b0199004ec06bc013b07a7004ec3074013b0947004ec24ac013b0759004ec10ac013b008d004ec063c013b0399004ec1754013b0c4b004ec17d4013b04e7004ec0214013b0661004ec0d64013b009d0087c1c3c021f01cf0087c1c2c021f03190087c22cc021f059b0087c0b6c021f007d0087c04440e11009d827980276023a009d81c680276072a009d845b80276138a009d83e1802760712009d826e802761132009d808a80276110a009d86858027606be09488042c0e34010b09710042c2ffc010b06430042c1914010b0b0d0042c068c0e210073859d81c5a00df03870037c075c00df009d0037c01cc00df00850037c011400df01170037c1a4c00df00810037c032400df00c70037c066400df03b10037c1b8400df06e30037c1b9400df06e70037c201400df02270037c018400df01030037c09fc00df027d0037c09d400df027b0037c158400df05530037c0a4400df028f0037c0a4c00df056d0037c0a9c00df06df0037c299400df07df0037c1b5c00df06d30037c1b3c00df006f0087c1244021f07250087c3074021f06c50087c10ac021f007d0087c0dcc021f055d0087c043c02bf07a700afc13cc02bf075900afc042402bf05d502fa4043e142e010f83668043e0dbe010f85328043e0fbe010f836b8043e023a010f84958043e02be010f86278043e0732010f825b8043e0df2010f80f4822fa0213065d038b401f602a2007d8528801f61266007d82c1801f60b0a07288037c075c00df00450037c021400df06930037c045c00df00810037c0ec400df06e50037c15b400df06e10037c158400df016b0037c1b7c00df06e30037c066400df01850037c054400df00d10037c01bc00fb0009003ec1d9400fb06c5003ec1b2400fb06cd003ec1b4400fb06d5003ec043c00fb0cd9003ec12a400fb0915003ec244c00fb0717003ec0e6400fb039d004b401ce013a007380eb801ce070e0073803e801ce00e6010980b3804260212016383708058e0dc6016383728058e100a016381138058e00c2016384148058e04fe0163813e8058e04ea0163813d8058e0ac2016384f48058e0aa6016382b68058e0dbe016380648058e018e016380668058e01a2016380a88058e0332016385328058e0fbe0163836b8058e0da6016383678058e0d96016383638058e02c6017180b8805ee1696017b8470805ee17ee017b81fe805ee0d8a017b801b805ee183a017b8364805ee161e017b81e0805ee0d9a017b8200805ee0baa017b832e805ee0bea017b81b9805ee14a2017b8089805ee110a017b8454805ee0732017b8123805ee18b607208089c0e3c022702fb0089c24cc02270113037c405c60dbe01718372805c60dc601718370805c602e2017b8470805ee07fe017b8362805ee021e017b8364805ee0daa017b836881b3202e306df00b8c1b9c02e306e300b8c1b8402e3017100bdc12a402f70c1d00bdc110c02f705d500bdc085402f7023700bdc0774112d01718372805c60dc601718370805c6023a017182d8805c61256017180af805c6021e01718627805c607320171836a805c60da20171850a805c60d9a01718364805c60d8a01718510805c60eca017180f3805c6183a0171845f805c6101a017182ec831c202c706df00b1c299402c707df00b1c1b5c02c706d300b1c1b3c02c706cb00b1c1b1c02c706e500b1c15b402c706e100b1c158402c706e700b1c1b8c02c7007300b1c075c02c7009300b1c056402c70b4b00b1c058c02e3075900b8c119402e306c500b8c043c02e306c900b8c1b5402e306d103664058e0f4e016380958058e0a760163847f8058e09520163804c8058e023a016382d88058e1406016384958058e1266016380458058e02f6067480acc2fdc02b307a705fd4043e023a010f82d88043e105e010f85018043e1256010f80458043e02b2010f859982a1a0213007d0084c01cc0213009d0084c075c021303870084c0ec4021303b30084c1bac021306e90084c161c021305810084c0384021300dd0084c035c02130d510084c0424021f00810087c00fc021f025d0087c058c021f010f00b8c1d6402e306c500b8c1b2402e306cd00b8c368c02e307df00b8c065402e30a6500b8c0adc0dbd010f80b18043e04ba010f81c38043e03ae010f803e8043e00e6010f81d88043e0dd2010f80848043e0102010f801f8043e0086010f81b88043e06fa010f804e8043e021e0171815b805c60dbe01718532805c60fbe017186d1805c60d9a01718364805c60d8a01718406805c60baa017182fd8061a021f025d0087c01f4021f06e90087c05c4021f01090087c0ec4021f058b0087c1624021f05810087c161c021f06eb0087c059c021f00730087c0df4021f01d70087c0e1c021f010f00c0c1b3403030a1b00c0c1b2403030a1900c0c15b4030306c500c0c1584030309e900c0c154c03030bbf00c0c2384030300d100c0c05440303072900c0c0e740303093700c0c0dcc030300f900c0c39a403030bc300c0c07cc0303037904254043e02c6010f812e8043e070e010f80eb8043e00fa010f80398043e0762010f83748043e0212010f80408043e0086010f81b88043e02e2010f81d98043e01ae010f806e8043e1aa2010f80718043e01c2010f82c08043e0b0e010f83758043e02ce010f81be8043e0afa010f82bd8043e071a010f83688043e1b46010f83d58043e0fbe010f84198043e162e010f858c8043e032a010f85ee8043e14ca010f83628043e11c2010f84068043e057e010f82ea8043e0d82010f83828043e1a7e010f80878060604ce0181838e80606143201818711806061446018180f9806060f0a0181811580606043e01818334806060c5e01818510806061652018180c080a2e1cb2028b837980a2e0c120d7e8133c0df404cf0a910133c03440f21) (ReplayFast.packedGroup 3 0x1150073c044401cf010b0073c039c021f0a1f0087c3174021f049b0087c2914021f00090087c2d4c021f053d00414039e073600e781cc8039e0dbe00e782bd8039e071a00e781ac8039e116600e7816e8039e05b600e783178039e144a00e782858039e059a00e7817b8039e148a00e785568039e105600e782cc8186a013b0227004ec1b7c013b0a65004ec1f7c013b06d7004ec1b4c013b06cf004ec1b8c013b06e7004ec0a9c013b06e5004ec15b4013b0293004ec0a3c013b06e1004ec154c013b0561004ec09ec013b0275004ec09f4013b027f004ec040c013b0829004ec0184013b0805004ec0114013b006f004ec0e1c013b057b004ec13bc013b0491004ec285c013b0725004ec13ac013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f80688043e0af6010f84998043e00fa010f80958043e0252010f829f8043e0b36010f85438043e0e7e010f836a8043e144a010f851a8043e0da2010f83668043e0d92010f85738043e0d8a010f84258043e03f607588073c0e6c01cf00d10073c032c01cf06df0073c299401cf07df0073c1b9401cf06e10073c154c01cf057b0073c0e2c01cf) (ReplayFast.packedGroup 0 0x43e02a2))))
def a9 : List (Nat × Nat) := [(55,0x1800bf03881840aa041), (57,0xe203f81f20f20788300124011), (62,0x28208003081540a003c01c00c8048020), (66,0x1d00e7e7150be03f81f80f807a82000fc066030815407803b), (78,0x3880c005f82900fc06102a810405c011), (115,0xe205041fc0fa07903c41d80eb07202e015409e04c825812407e03481980c205502880f807803801800bc040011), (132,0xfe07c83d4180011), (135,0xed414107602f015c0aa05202000fc07003501a40cc06102c01540a003e01e00ec07003201800bc04c020), (137,0x1a20cba16007c836413208003881840b8020), (172,0x5d208e02781380900308154076010), (307,0x1d58e0655406002000dc06402080f807603801800bc01c004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f83968043e00fe010f803d831ea01cf00450073c02f401cf09670073c15bc01cf05710073c15b401cf007f0073c1c7401cf06c90073c1b1401cf0a230073c288401cf080d0073c1d6401cf0be90073c262409f9008982b0802261042008981d8802260b12008982c0802260dd6008981c380226071a008984698022611aa0089850b8022613fa008983d18022605420089835080226065600898366802261b46008983ef8022614ca008983798022603aa0089871e80226128e008982b980226074a0089836e80226069608a08042c0114010b006f0042c0e54010b06e10042c1b8c010b06e50042c1b9c010b08050042c089c010b08290042c040c010b027f0042c09d4010b027b0042c1584010b028f0042c0a4c010b02a70042c0214011301cb0044c2bf4011302290044c0324011300c70044c0544011301990044c0234011300890073c04d401cf07a70073c307401cf01250073c045401cf01110073c042c01cf009d0073c039c021f04e50087c13c4021f04ed0087c13a4021f04530087c10a4021f04db0087c1384021f05d50087c2714021f031f0087c17d4021f06610087c0d64021f01cf0087c0b6c116500e784028039e021200e780738043e0bea010f82138043e0baa0450804ec01c4013b00090646402260dc2008982b080226010a008980e580226008a008981148022603320089804680226037e0089806880226019e008980668022615fa00898371802260dce00898153802260dca008981478022604ea008980818022610520089803080226044e008984028022600de008981c380226072a0089804e802260212008982fa8022601ce0089824480226093a0089803880226194a0089864e8022201cf07170073c1b9c01cf00730073c0d5c01cf09bf0073c2b8c135d009d83b2802760d8a009d8364802760d9a009d8368802760daa009d8370802760ac2009d8414802760dca009d8371802760afa009d82bd80276091a009d837980276094e009d824f8027608d6009d803880276194a009d853280276193a009d83ef80276148a009d836b802760da6009d8367802760d96009d8363802760532009d8360802760e0a009d852480276195a009d823a802760902009d81908027604da08488046c047405a5008980388022606ce00898030802260eca00898362802260d92008983668022602a20089806880226019e0089806680226018e00898371802260dce00898153802260dca008982b6802260dc2008982a9802260ac20089841480226044e008980228022600de008981c38022600e6008985a08022618de0089823480226132e0089836b802260b6a0089852480226195a00898369802260e52008982398022608fe00898367802260aa200898365802260d8e0089814c80226011a008982098022612aa0089808f802261206008983d78022601120b9a8046c1754011b0c350046c1f3c011b0c67037c402160dc60085837380216054e00858372802160ada0085814980216051e00858370802160ac20085813a8021604fa008580818021610520085803080216044e0085840280216008a0085803780216070e0085804e8021611f60085806480216018e00858042802360212008d82fa80236011a00e782528039e00e604a08046c1b94011b06e10046c1e9c011b0c1d0046c022c011b00730046c1184011b05d5021f4022e08c6008b82ea81102010b00450042c1b94010b056d0042c1b84010b05610042c23ec010b01990042c0344010b00cb0042c01c4010b00850045c147c011704a50045c07540117011d0045c16c40117009904a340216008a00858372802160ada00858370802160ac20085847d8021603320085806880216019600858038802160116008580ea80216023a008582d880216128e0085804280236013204a08045c0114011706e50045c15b4011706e10045c1584011708fb0045c0344011700cb0045c031c011700c90045c01c4011705530045c20a4011708050045c1b8c0117057d0045c15ec011704a90045c12c4011706f70045c0024011707a70045c3074011706ef0045c3234011704650045c110c01170a9f0045c1754011707770045c17d4011706d50045c0e8c011706d10045c1b34011706c90045c1b14011702bf0045c1b04011707050045c01d4011700830045c04ec011701390045c14f4011709e10045c14a40e510085836f802160af600858378802160a4600858022802160dca008582b6802160dc2008582b08021611f6008580d78021603320085806880216019e0085806680216019600858063802160192008580388021614ca008583ef802160dae00858369802160d9e00858365802160d8e008582a980216105200858402802160dc6008580ea80216023a008582d880216128e0085849580216011a0085804580216031e008581cc8021602a60085804c8021608da008583b2802160532008585f8802160d8a00858364802160d9a00858368802160daa008583bb802160db20085854f80216021e0085838780216010a00e782fa8039e06ce00e782ea8039e0e5200e785a98039e0f9e00e786558039e0e1600e780958039e095600e7818d8039e116a00e783ec82782010b06df0042c15ec010b06f10042c06bc010b06e50042c021401cf06610073c039c039d010f83b28043e10b2010f85cd8043e0dbe010f85328043e0fbe010f836b8043e0da6010f83678043e0d96010f80878045e105a011783d78045e170e011784f28045e08ee011784c581c8a021f07650087c1b14021f06c90087c1b34021f06d10087c1b54021f08590087c1b7c021f0a650087c1f7c021f06d70087c1b4c021f06cf0087c1b2c021f005d0087c015c021f0a450087c1c8c021f0a490087c262c08ed00998371802660dc20099804580266011a00998373802660dca009980048026612220099804c8243a01cf06df0073c1b9401cf06e10073c154c01cf039b0073c0c6401cf010f0073c044401cf010b0073c039c022f043b008bc10f4022f0359008bc0b6c1165) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x38d0044c0224022f0117009dc096c027702af009dc04a402770a65009dc29cc027707df009dc368c027706cd009dc1b24027706c5009dc2034027702bf009dc1b0402770ab7009dc1c14027707af009dc14b402770023009dc241c02770759009dc183c027306c9009cc0dfc0273007f009cc01ec02730a21009cc2b5c02730a23009cc2b1402730be9009cc0c74027308eb030e404a60ac20129836f804a60de6012980e580b4a022f03b1008bc161c022f0581008bc0114022f06e9008bc042c022f0671008bc0544022f03b3008bc035c022f00dd008bc3544022f00e7008bc286c022f01d5008bc368c022f06f3008bc29940fbd010f82b08043e02a2010f82b68043e0056010f82a98043e1c2e) (ReplayFast.packedGroup 2 0x44c15f4011303870044c0114011303b10044c16240113058b0044c0ecc011300e10044c038c011305870044c1ba4011305810044c31f40113010b0044c04cc011306710044c052401130c4b0044c006c0113010f0044c051401130a0b0044c15840113019b0044c050c011301510044c002c0113036f0044c38040113))))
def a10 : List (Nat × Nat) := [(66,0xe2030017e0a40308154082011), (68,0xe283e01e20c005f81840aa04101b80b803e011), (69,0x1fc0f304a81f8038018), (70,0xbc02000fe0790308154070037), (76,0x38812e08f01dc07c030017808003e011), (78,0x5b8178082037017808003e011), (115,0x65e0a003c41800ba04001840bc05c028013009004101f00e0030011), (135,0xb083000e806402080f8076037010007c036014009004400c004), (148,0x76b0bc03f81f006102c0154082037), (156,0x31a03c41a80c505e02ec15409902080c405c011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb984cd802e618f600b9839c802e60a8a072c800ec14ac003b093b000ec00741335001f81c38007e008a001f80428007e0762001f81d98007e01c6001f806e8007e01ae001f83748007e0216001f80058007e0b0e001f82c08007e18fa001f80998007e0ce2001f80a88007e0286001f80a48007e1896001f80738007e021e001f803f8007e0aee001f82b48007e003e00b98493802e60a5600b9849d802e6003a099a800fc0e1c003f0045000fc0214003f03b1000fc0ecc003f00e3000fc0374003f00d7000fc1ba4003f010b000fc002c003f0587000fc1604003f0c7d000fc04cc003f0671000fc0544003f0143000fc0524003f0c4b000fc039c003f010f000fc02e4003f056b000fc15a4003f0db5000fc0e0c003f007b000fc01fc003f0071000fc0dfc003f0369000fc051c003f036f000fc3544003f06cf000fc0d94003f006f000fc0d84003f052d000fc007c02c7052700b1c045c02c7013b00b1c058c02cf0a1700b3c1e8c02cf072500b3c28ac02cf06cd00b3c1b1402cf0a2300b3c288402cf0da300b3c009402cf061500b3c2d0402cf079b00b3c213402cf098b00b3c196402cf031d00e74058e022e0163809d8058e0762016381d98058e01ae0163806e8058e1aa2016383678058e01c6016382c08058e0b0e016383748058e06ca016381c38058e0afa016380b18059e0e4e016783628059e1446016780af8059e004a0167830a8059e04c2079a80b1c045c02c7013b00b1c0ec402c7058700b1c160402c706e900b1c042c02c7067100b1c070402c703b300b1c035c02c700dd00b1c038c02c700e100b1c1bac02c7036500b1c0e1c02c7057d00b1c15ec02c702b500b1c090c02c706b700b1c1bb402c7015f00b1c1b2402c7016f00b1c1b3402c70c8100b1c368c02c707df00b1c2d0402c70a6500b1c0cb402c706f300b1c1b7402c7010900b1c2d9402c7090900b1c276c02c70a2700b1c1dd402c706f900b1c249402c703a504714057e0d8a015f85118057e1442015f84068057e004a015f815f8057e0c2a015f842e8057e0d82015f84e58057e03c2015f838281bea027703b1009dc0ecc027700d7009dc037402770d51009dc1c7402770a1b009dc1b2402770a17009dc286402770da3009dc1b1402770a23009dc288402770243009dc2d040277080d009dc2fa40277085b009dc0c5409fd011781d88045e07660117806b8045e01ba011786a88045e0d9e0117808b804ee142e013b8392804ee1456013b8366804ee1446013b8510804ee1b46013b8306804ee1aae013b8426804ee1682013b8127804ee063a013b83d1804ee131601ce808bc0a9c022f025b008bc1c9c022f0d5705114007e0a5a001f82b58007e0ad2001f81d88007e0766001f806b8007e01ba001f80718007e1c02001f80228007e0afa001f82bb8007e1336001f800f8045e0e720117849e8045e162e011785398045e0f4e011786d18045e0de6011785f98045e0d9a0117809c8045e054e0a188087c15e4021f05770087c242c021f09070087c14ac021f002d0087c0304021f05690087c159c021f099b0087c00741275002d8296800b60ade002d82b8800b60ada002d849e800b6005a099c8073c021401cf06e90073c0e1c01cf03b10073c161c01cf05810073c011401cf010b0073c04cc01cf06710073c052401cf0c4b0073c050c01cf01510073c31f401cf000b0073c0ecc01cf00dd0073c038c01cf00e10073c162c01cf05890073c15f401cf05790073c158401cf001b0073c043c01cf00e7008bc01c4022f00c1008bc241c022f056f008bc15c4022f052d008bc24f4022f002d04ce4039e0afa00e781c38039e008a00e780428039e076200e782c48039e0b1600e781d98039e01c200e780718039e0b0e00e783748039e0b0200e7863e8039e021600e780998039e0ce200e780a48039e189600e7800d8039e021e00e780a28039e141600e782b08039e104200e780a18039e02a200e780058039e06de00e7806b8039e01ba00e786a88039e00de00e780448039e027200e7808b8039e119e00e7838e8039e143600e785f98039e1b6600e783648039e1b4600e783628039e0fbe00e785a08039e101a00e7815f8039e14ca00e781a88039e01ce013b8304804ee0d82013b80e8804ee0e0a013b836e804ee0f5e013b832e804ee0046013b8732804ee0eb2013b827e804ee0c320e46809cc0ec4027303b3009cc035c027300dd009cc3544027306cf009cc038c0273057d009cc285c027309fd009cc1c94027306cd009cc1b1402730da3009cc2c5c02730b41009cc0afc027306c1009cc1c14027307af009cc14b402730927009cc241c0273035f009cc0dfc0273007f009cc31141441011780428045e16be011781d88045e0b0e011782c08045e008a011783748045e0216011783388045e02a2011782bc8045e0aee0117871f8045e153e011781d98045e01ae0117806e8045e0dd6011780378045e071a011781578045e0e2e011780848045e022e01398366804e61b46013983ef804e6168201398532804e606ae01398196804e60dbe01398474804e603960139838d804e60d1601398405804e610ea01398513804e605da06f8808bc0abc022f0717008bc1844022f0109008bc096c022f0045008bc0e1c022f06c9008bc1b14022f080d008bc1824022f0117009cc0d5c0273032d009cc04e402770e65009dc23a402770693009dc1c6c027701cb009dc202c0a15011783648045e008a011781c38045e17fa011780e58045e017a011784b38045e0d16011782b78045e00fe011785628045e144201178555814120113057d0044c0e1c011300450044c0ec4011305890044c162c011303b30044c0384011300e30044c161c011306e90044c160401130c7d0044c042c011301330044c19c4011301490044c312c0113001b0044c043c0113019b0044c15e4011305770044c38fc01130a9f0044c01bc0113057b0044c0224022f0b41008bc1e94022f0703008bc368c022f0129008bc1b34022f0a1b008bc0abc142d) (ReplayFast.packedGroup 3 0x5770016c0074005b09270016c0d84005b052d0016c00b401730117005cc38f4017300bd005cc072c017300b9009dc149c0277013b00afc058c02bf067300afc36dc02bf016f00afc1b1402bf0a2300afc288402bf080d00afc009402bf061500afc1eb402bf079b00afc213402bf065900afc193402bf01cf00afc1e3c02bf0c8900afc262c02bf015f02744058e06fe016381c38058e1456016383938058e1b8e016383628058e1446016385108058e101a016380128058e0c2a016383028058e0f36016381308057a027703b1009dc0ecc027700d7009dc037402770d51009dc04ec02c7071d00b1c19cc143100b981d8802e6076600b98071802e601c200b982c5802e60b1200b982be802e60aee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x450016c0214005b03b10016c0ecc005b00e30016c0374005b00d70016c1ba4005b010b0016c002c005b05870016c1604005b0c7d0016c04cc005b06710016c0544005b01430016c0524005b0c4b0016c039c005b010f0016c01ec005b007f0016c01c4005b037f0016c0dbc005b0d510016c1b3c005b03650016c01bc005b057d0016c15e4005b) (ReplayFast.packedGroup 0 0x5b001f0016c0e1c005b))))
def a11 : List (Nat × Nat) := [(14,0x2b012006c02800c005c012004), (15,0xc005f82900c205502080e403e011), (22,0xc005f82900c2055020807c030011), (68,0x7141f00c005f81840aa04101b80b803e011), (115,0xc005f82900c205502080dc03e011), (135,0x14008803000aa050026012008203e01b00c004001b00b804401c004), (156,0x7142200f905702900e0055028010405c02000d804401c006)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6eb009dc15f402770765009dc0aa4027702b7009dc1b7c02770a65009dc29cc027707df009dc2adc027702bf009dc368c027706c1009dc286c02770705009dc15b4027700c1009dc0314027700d1009dc05440277090b009dc19c402770abd009dc03dc0277005b0486404e606fa013981d8804e607660139806b804e601ba013986a8804e60d9e01398071804e601c201398374804e6070e013982be804e60e4e0139850c804e60d8a01398366804e60eca013986d1804e60fbe01398419804e6162e0139858c804e614ca0139807e804e6057e0139836f804e60d8201398158804e60e0a0139838e804e60ada01398548804e601a200c0808bc0ec4022f03b3008bc035c022f00dd008bc3544022f06cf008bc1bac022f038d008bc045c02730727009cc2864027306c5009cc1b3402730765009cc2034027306d1009cc368c027307ab009cc1f7c02730833009cc2d0402730a65009cc19dc027306df009cc1bcc027306dd009cc0cac02730609009cc197402730e65009cc13dc02730699033e4045e0dd6011781c68045e022e01398364804e60d9a01398368804e61b46013983d5804e60fbe01398419804e6168201398532804e60dbe01398379804e60dba01398144804e60d4201398195804e616d208a0808bc1ba4022f00e7008bc0034022f0579008bc15dc022f0e3f008bc2a7c022f03b1008bc0ecc022f00d7008bc0374022f00e3008bc0384022f0e01008bc1bac022f0387008bc15f4022f057b008bc1b14022f0765008bc2034022f02a9008bc0adc022f05fb008bc1e7c022f06df008bc2ff4022f0bff008bc1bbc022f0a65008bc29cc022f06f1008bc1bdc022f07df008bc2adc022f02bf008bc148c022f0109008bc368c022f06c1008bc3994022f0a1b008bc1c14022f050b008bc15b4022f0699008bc0ba4022f031f008bc1c2c022f0359008bc222c022f07e5008bc1db4022f0309008bc2884022f070f008bc159c022f0bb7008bc0344018100e781d88039e076600e7806b8039e01ba00e780b78039e0d8a00e783b28039e056600e7815b8039e09ba00e783438138a0173001f005cc0214017303b1005cc0ecc017300d7005cc037401730d51005cc1b3c017306cb005cc1ba40173010b005cc01140173006f005cc0e1c0173037f005cc01c40173007f005cc01ec0173002d005cc02e401cf00e7008bc1b24022f016f008bc1c94022f06cd008bc072c022f02a7008bc0acc022f0243008bc1b44022f0da3008bc342c022f071d008bc2ae4022f0765008bc3654022f07ab008bc1f7c022f0151008bc15b4022f0721008bc20c4022f0e3d008bc216c022f031506c84039e1b6e00e7803d8039e00fe00e780388039e06fe00e780858039e076200e781d98039e01ae00e7806e8039e1aa200e780228039e0d8a00e785118039e144200e783b28039e101a00e784da8039e056600e781548039e056e00e7850b8039e0e3a00e783668039e1b4600e783ef8039e168200e785328039e17d200e7836f8039e09ae00e780988039e190200e781918039e060600e7836e8039e0c2e0b9e805cc00b4017303b1005cc0ecc017300d7005cc037401730d51005cc1b3c017306eb005cc01bc01730387005cc28ac01730727005cc2864017306c5005cc288c01730a21005cc1b3401730765005cc203401730da3005cc0ab4017302b9005cc1f7c01730b41005cc1c7401730a65005cc2fa40173056d005cc1b7c017304f7005cc072c01730a4b005cc342c01730315005cc054401730e3d0379400b60762002d81d9800b601ae002d806e800b61aa2002d8367800b60b0e002d8374800b6070e002d8016802e6145600b98393802e6143200b98362802e60d9a00b983b2802e61b4600b98156802e6057200b983ef802e60e3a00b98532802e60ada00b9836f802e6039600b9809882eca005b03b10016c0ecc005b00d70016c0374005b0d510016c161c005b06e90016c0e1c005b002d005cc1b1401730765005cc0acc017302a9005cc0adc01730a17005cc1c74017306cd005cc15b401730da3005cc1f7c01730a65005cc1b7c017301cb005cc04c41765002d81d8800b60766002d806b800b601ba002d86a8800b60d9e002d82c3800b60dd2002d81c3800b60d92002d80b7800b60e4a002d80e5800b60262002d8153800b61766002d82b681c72003f0085000fc0ec4003f03b3000fc035c003f00dd000fc3544003f06cf000fc1ba4003f010b000fc038c003f058b000fc1604003f0587000fc1bac003f0045000fc01bc003f0387000fc04cc003f000b000fc31f4003f0671000fc0544003f0145000fc0524003f0143000fc312c003f0369000fc039c003f010f000fc0dfc003f0071000fc01fc003f007b000fc007c005b002d005cc274401730905005cc0d7c017300b9008bc045c02730139009dc1b2402770725009dc0a9c0e39013981d8804e60b0e013982c0804e6008a01398338804e60286013981d9804e601ae0139806e804e61aa2013982c4804e6144601398510804e60bf20139845d804e610ba013984db804e6073201398325804e60486013986b9804e6142e013983d1804e60272013b838e804ee0fea04e0808bc0dfc022f06cf008bc28ac022f0727008bc2864022f0dc7008bc288c022f0a21008bc1c74022f0249008bc2fac022f060d008bc23ac022f04f7008bc315c022f0253008bc31940d7900b981d8802e60b1600b982c3802e60b0200b98022802e60dd200b98085802e6026600b98338802e6028a00b98482802e613a200b981c3802e6076600b98071802e601ba00b9806b802e6001600b9863e802e602a200b980a1802e6029200b98625802e6021e00b9803d802e600fe00b98038802e61aa200b98367802e601c200b982c4802e60afa00b982b6802e6005600b985d9802e6157a00b9863d802e6039600b98396802e60a8a00b9805c8045e1456011783938045e1b8e011783628045e0e0a0117815f81b020173057d005cc36dc0173016f005cc1c14017306c5005cc0afc0d81) (ReplayFast.packedGroup 3 0x1cf009dc0c640fc900b9800f802e6010a00b98374802e6021600b98375802e6076200b98022802e600de00b981c3802e6071a00b9805c804ee0102013b81d7804ee03aa013b80e5804ee03a2013b808b804ee0ad2013b8016804ee001a013b809c804ee0276015f83628057e0d92015f83668057e0da2015f86d18057e0f56015f83ef8057e1066015f85a08057e14ca015f836f8057e0de6015f836e8057e0512015f83508057e0656015f85b48228202770045009dc02140277001f009dc02e402770387009dc1ba40277010b009dc0ec402770081009dc072c0277006f009dc0ebc027701d5009dc074402770117009dc15a40277002d009dc003402770139009dc160402770587009dc38040277))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cf00afc0e1c02bf076500afc0afc02bf02b100afc0ae402bf06c100afc1c7402bf072500afc1c1402bf056d00afc003402bf00fd00afc385c02bf00d1054840086021600218482800860042015f80a28057e1216015f807c819c20277032b009dc0c5402770607009dc202c027709d5009dc289c02770331009dc1be402770697009dc0bb40277) (ReplayFast.packedGroup 0 0xafc1b2402bf))))
def a12 : List (Nat × Nat) := [(15,0x6002fc14806102a810403e011), (16,0x6781840b805802780e006002000c8050022008), (22,0x7141800bf03081540a004101b00b803c019), (92,0x6002fc14806102a810406c011), (115,0x71417e0b703f015405c01e), (139,0xe284001800bf03f01f00f007002a810406c0300100078030011), (156,0x38a0c005f82d80fc05502080e006c030017808003c00e), (157,0x32e87142000ff07e83e41e40f106782a4098048), (175,0x3ab1c0ccbc5f92e803fc1800bf049019009e04101b80c004402000f0048022004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f80e8805be0396016f80ea805be075e016f800f805be0002016f8362805be0eca016f805c805be1042016f81d9805be01ae016f806e805be0b02016f82c3805be0dd6016f836f805be0de6016f836e805be0562016f85af805be0c0e016f80b780606062a0181809d8060613aa0181850d806060662018182b68060619c60181870b8060604da018180688060602a2018187348060601ee067080b7c021402df06e900b7c059c02df000d00b7c019402df000100b7c1b1402df00b900b7c042c02df03b100b7c0ecc02df00d700b7c037402df058100b7c161c02df0e0100b7c1bac02df004500b7c01bc02df038700b7c15f402df0b4100b7c2f8c02df09f500b7c368c02df02bf00b7c286c02df06c100b7c15b402df070500b7c385c02df00c500b7c034402df015100b7c241c02df090b00b7c19c402df00f700b7c24fc02df090d00b7c016c15d1016781c38059e010a016783748059e0216016781d88059e008a016780328059e0102016780e88059e0396016780ea8059e075e0167800f8059e0002016783628059e0eca0167805c8059e07660167806b8059e01ba016782c08059e0b0e016783758059e00de016780b88059e0ada0167870b8059e018a016780a88059e0ce20167807c8059e1216016781af8059e02ce016f836f805be0de6016f836e805be0572016f85af805be142e016f8366805be1b46016f809d82d0202cf057900b3c15dc02cf0e3f00b3c2a7c02cf0e0100b3c15ec02cf0a6500b3c1f7c02cf079300b3c368c02cf06ef00b3c1c0c02cf06cd00b3c285c02cf02b900b3c2a240ded0065800f80196000200658362801960eca006582bc801960aee00658042801961c7e0065854f801960dd200658085801960762006581d98019601ae0065806e801961c020065837580196008a0065803780196070e006582bd80196071a006581bf8019600e20065803d801961446006580b38019602de006580bd80196030200658532801960fbe006583c9801961b4600658377801960e060065836680196142e0065815c8019600ca06f680c0c0ecc030306df00c0c1bcc030302b900c0c2d7c0303009500c0c136403030687026f405ee03aa017b871e805ee02a20d0a80b8c0ec402e303b300b8c035c02e300dd00b8c354402e3016300b8c368c02e307df00b8c299402e306df00b8c0ac402e302b900b8c1c74142d016f81d8805be0766016f806b805be01ba016f82b8805be0ae6016f82b6805be0eb2016f80b1805be1b46016f83ef805be1682016f8532805be1312016f836e805be0dbe016f8513805be0696016f8190805be0656016f871581be202cf000100b3c01ec02cf0a2300b3c01c402cf037f00b3c007c02cf06c500b3c1d9402cf00b900b3c158402cf008500b3c1ba402cf010b00b3c0ec402cf058100b3c011402cf006f00b3c0e1c02cf038d00b3c0eb402cf01cb00b3c342c02cf015100b3c066c02cf00bd00b3c15b402cf016300b3c1b4402cf0da300b3c1eac02cf07df00b3c2d0402cf0a6500b3c01940251016383668058e1436016381568285a00cb06070032c1bac00cb03b30032c2d9400cb03150032c2a040d590001805c800060ac20001800f80006010a000181d88000607660001806b8000601ba000186a8800060d9e00018374800060216000182c0800060b0e0001837580006008a0001803780006070e000181c6800060d9200018366800060da2000186d1800060f56000183ef80006168200018532800060002006581d680196039600658098801961a16006584b38019602a2006580cd8019606fe006580388019600fe0065803d80196017a00658094801960e4a006581c2801960ada0065838b8019616ca00658196801960e3a006584ed8019612120065812d80196055a006582388019609260065823e8019611d6006583038019605c60dba8000c0214000306c90000c1b3400030da30000c1f7c00030a650000c20c40003006f0000c2d04000306d10000c1eac0003001f0000c0ec4000303b30000c035c000300dd0000c3544000306cf0000c1b2c000306e90000c042c000306eb0000c0114000303870000c0e34000306df0000c000400cb006500b1c0dfc02c7007100b1c01ec02c7072500b1c0ae402c702af00b1c1d9402c7071d00b1c1c8402c7072300b1c15b402c7009500b1c364402c701d500b1c38f402c7015106854025606a20095818a802560c0e0095854081ab200cb00010032c021400cb06c90032c1b3400cb0da30032c1f7c00cb0a650032c1b7c00cb006f0032c2d0400cb0b190032c2c5c00cb08330032c1b4400cb07ab0032c02e400cb001f0032c0ec400cb03b30032c035c00cb00dd0032c354400cb06cf0032c1b2c00cb06e90032c042c00cb00e30032c038400cb06eb0032c011400cb03870032c15f400cb00810032c057c00cb03af0032c075400cb01d10032c1c8400cb06f30032c04ec0db9000182be80006010a00018374800060762000181d98000601c60001806b8000601ba000186a8800060d9e0001800f800060d9200018366800061b460001841980006162e000183ef8000614ca0001836f8000600ca000180378000616820001858c8000601720001841080006021600018070800060b16000182c480006008a000181c3800060aee0001803f800060102000180af8000603aa000180e880006000206dc8032c1b2c00cb06c70032c003400cb0a8d0032c1c9400cb07050032c0ae400cb02990360400060fbe00018532800060dbe00018364800060ac200018367800060d96000181c38000600020065839280196055e0065838e801960ada006582a9801961c2e0065839480196018a006582a380196120e006583918019606c2006581328019606420065830b8213200030b190000c1f7c000305610000c0d94000300fd0000c012400030cc70000c320c00030b5b0000c0344000300650000c02540003000100b1c030402c70e0d00b1c155402c7055900b1c239c02c7009100b1c316c02c7019300b1c167c133d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16781d78059e03aa016780e58059e03a2016780b3805be02de018585328061614e6018583ef80616156e018583c980616057e018586d1806160cee01858377806160e0601858360806160e0a018580c08061614360185815880616044a0185837b806160d7e01858084806160c0e0185818a806161d0a018584ea806160c7a018584c2806160fc20185832a8061606860185872180616117e0185816c8142a0303000d00c0c042c0303004500c0c15b403030e1700c0c0314030300d100c0c05440303090700c0c242c0303067100c0c03dc0303093f00c0c24340303005b0574405be010a016f8374805be02ce016f8006805be06fa016f81c3805be0216016f81d8805be008a016f8032805be0102) (ReplayFast.packedGroup 2 0x196003e00658000801960d8a006583b280196010a0065805c801961042006582bc801960aee0065871f80196153e00658374801960216006581d88019607660065806b8019601ba006582c0801960b0e00658700801960dd6006580228019600de006581c3801960afa006582bd80196071a006580328059e0102))))
def a13 : List (Nat × Nat) := [(0,0x2fc830017e0a40308154082011), (50,0x6002fc1520a40308154082011), (74,0x1fe0f907903c41a80cf06282c015a0a9), (177,0x65c05f827c07402e), (184,0x71417e09f03f015407402e), (189,0x18007903081540a004502080f8078020), (192,0xaa80cf06001840b8058027810407c03b01b80c005e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d10010c368c004307ab0010c1f7c00430b170010c2d04004303590010c2994004302bf0010c1f54004306c10010c1c14004300210032c1c9c00cb002d0032c022400cb06f30032c1d9400cb017b0032c0ab400cb056d038e400b60eae002d8191800b60642002d830e800b6147a07168010c0e1c004302a70010c0acc004302430010c1c74004307650010c384c00430c7d0010c00ac0df5001f81d88007e0766001f806b8007e01ba001f86a88007e0d9e001f83658007e0dd2001f80858007e0b16001f82c08007e0b0e001f83758007e008a001f80378007e070e001f80408007e075e001f80ea8007e0396001f80e88007e003e0021800580086022e002182b480086005a0021800180086001a00218390800860272002183b280086056e0021825f800860d0e04c08005c1ba40017010b0005c0ec4001703b30005c035c001700dd0005c038c001705810005c161c001700450005c04cc0017000b0010c31f4004306710010c0544004301490010c050c0043010f06254007e070e001f83748007e0216001f81d88007e008a001f80408007e03a2001f80e58007e03aa001f81d78007e0002001f81d98007e0c9e001f82e48007e12f6001f82c58007e0b02001f82c38007e0dd6001f82f88007e0bd6001f80378007e071a001f84108007e0ac2001f80328007e003e0021801080216000600858406802160d8a00858364802160d9a00858368802161b46008583d5802160fbe008585a080216050a00858532802160faa00858379802160dba008584eb8021606420085838d802160676089c8010c007c0043006f0010c0004004303b30010c193c004305c90010c25ec004303870010c1ba40043010b0010c0ec4004300450010c0204004303af0010c0754004301cb0010c0744004308210010c0194004300d70010c037400430d510010c1b3c004306cb0010c038c004300e10010c1604004305870010c15f400430a210010c1a54004307210010c1b240043080d0010c1b3400430da30010c1f7c00430b170010c2c640043015f0010c04cc00430a0b0010c05140ce1001f80378007e0002001f81d98007e0c9e001f82e48007e12f6001f81c38007e0dd2001f80858007e0762001f80228007e0102001f81d78007e03aa001f80e58007e03a2001f84108007e00ca001f83758007e003e00218010802160d9a008583648288200cb05790032c15dc00cb0e3f0032c2a7c00cb03b30032c172400cb064f0032c1bac00cb05f10032c17ac00cb057b0032c0e3400cb079f0032c2ff400cb0bff0032c1bbc00cb03590032c1f5400cb03210032c1bdc00cb09d70032c21dc00cb089d0032c1c6c00cb02650032c0d0411a1002180378008600020021837580086070e00218374800860216002181d880086008a0021804080086075e002180ea800860396002180e880086003e00218410800860af2002182bb800861c7e0021854f80086076600218327800861c02002182f8800860bd2002181c6800860042006585f1801960f4a0065873b8019617ce00658017801961ac20065853c80196066608aa8010c1b34004306c90010c1b14004306e90010c042c004303b10010c0114004300810010c0744004301d50010c0ebc004305790010c15dc00430e3f0010c2a7c004303b30010c17240043064f0010c035c004300dd0010c162c004305890010c1604004305870010c3804004306eb0010c17c4004305e90010c15f40043057b0010c0e34004307d50010c0cac004309d70010c008400cb06dd0032c299400cb0a730032c2adc00cb07930032c0afc00cb06ef0032c1b0400cb06f50032c1c1400cb0e650032c1c6c00cb05090032c304c00cb06830032c286c00cb02650032c0604142d002184eb80086073200218366800860ac2002181b9800860be2002182f5800860642002184ab80086113a0021813280086067e0021850b8008614360021862d800860ada002182a981caa003f03b3000fc1724003f064f000fc17c4003f05e9000fc0e34003f06d1000fc368c003f07ab000fc1f7c003f0833000fc2d04003f0a65000fc0d64003f06df000fc1bcc003f06dd000fc1a84003f067d000fc39940c39000180228000600de000181c380006071a00018042800060762000181d9800060dd600018374800060b0e000182c0800060b160001806e8000601ae0001808580006003e0001805c800060ac200018000800860d8a002183b28008600ca002185108008600fe0021804080086075e002180ea800860396002180e88008600060021840680086004200c58368803161b4600c583d5803160fbe00c5841980316168200c58532803160cee00c5836f803160de600c5836e80316065600c5832e803160c1200c58732803160df200c58513803160d32067c8010c0004004306c50010c0114004300850010c1bac004306e90010c0ec4004305870010c16040043058b0010c02e4004305610010c019400430a210010c01fc004300030010c2034004303870010c042c004300810010c0744004301cb0010c0754004303af0010c007c004307650010c2084004305790010c15dc00430e3f0010c2a7c004305890010c01bc004306cd0010c0084018b056d0062c154c018b0e170062c031402df00d100b7c054402df072900b7c19c402df054700b7c03dc02df00f900b7c288c02df0c8300b7c241c02df0a1700b7c0d8402df02b900b7c2ff402df0bff00b7c0c8402df026500b7c185c1099016782978059e0a5a00a28010c15e4004305770010c38fc00430a9f0010c0ec4004303b30010c035c004300dd0010c3804004306eb0010c0d940043057b0010c0e34004301630010c286c0043037d0010c0ac4004302250010c1e7c004306df0010c2ff400430bff0010c1bbc00430a650010c1bdc00430ab70010c0424004306090010c19dc004308e90010c1c6c02cd000380018008202cf06df00b3c299402cf09d500b3c21cc02cf063d00b3c261402cf07e100b3c0ca402cf034300b3c390c02cf096500b3c0bb40a15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f0042c0e1c010b038d0042c0dfc010b00710042c01ec010b0a230042c1b24010b07250042c1b34010b06d10042c368c010b07ab0042c1f7c010b0b410042c2994010b00650042c1bcc010b01d50042c05ec010b0d0b0042c15b4010b019b0042c1c74010b02af0042c0a9c010b0129039340196062a006583568008606a20b64800fc0ec4003f03b3000fc035c003f00dd000fc3544003f06cf000fc1b2c003f06e9000fc042c003f0001000fc1724003f064f000fc038c003f0581000fc161c003f06eb000fc17a4003f0045000fc01bc003f0387000fc15f4003f038d000fc25ec003f001f0010c0dfc004300710010c01fc00430dbf0010c2884004307210010c1b24004307250010c1b340043) (ReplayFast.packedGroup 2 0x8983d4802260fbe008985a08022606b200898532802260faa00898379802260dbe0089836e802260fca0089818a802260632008984ea80226066201ce8042c0004010b001f0042c175c010b03b10042c0ecc010b00d70042c0374010b0d510042c1b3c010b06e90042c042c010b05c90042c1604010b06eb0042c0114010b))))
def a14 : List (Nat × Nat) := [(0,0x30017e0a40308154082011), (1,0x6781840b805802780e00600290100064028011), (5,0x38a0c0030815408203e01b00c003e011), (15,0xe2830017e0a80308154082011), (16,0x10107c83c4180011), (22,0x7c83c41dc0e406a034018a0c005802b4108011), (50,0x3e41e40f106a033c18a0c005802a4108011), (66,0xe2830017e06102a8104062011), (68,0x6b108003901a80cf06282e015208403f01f00f0070), (179,0x9d02e807c03c01d80c801a00b)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x981138002607e200098074800261696000980ea813ca0003006f0000c0004001305e90004c0dcc0013000b0004c1b8c001306e70004c089c001300610004c0a9c001300090022c01c4008b007f0022c01ec008b00450042c12dc010b05d7026440116145200458370801160dca004582a9801160ada004582b08011610520045837380116008a008580e58021604520085803e80216149e0085808a8021602220085809a802160eca0085824480216090e008583e0812120013000b0004c1b8c001306e70004c0a9c001306e10004c1b94001305530004c15b4001302930004c0a440013027f0004c15840013027b0004c09f4001308290004c0184001302270004c0004001303730004c17c4001305e90004c17ac001300450004c01bc001303870004c15ec0013038d0004c0304001301510004c2944001300090042c1b34010b06d10042c1b54010b07770042c2a7c010b00890042c021402170b410085c35ac02170bfd0085c1b5c021707930085c072c02170afd0085c39dc0217007d0085c293c02170a470085c2f9c021701110085c0e4c021707f90085c1be4021707090085c2d1402170e4306b040216008a00858372802160ada00858370802160ac200858060802160aa600858414802160af60085800680216010a010b80e58042e0216007c8044c1b54011307770044c2a7c011300450044c1b940113056d0044c1b84011305610044c0304011301af0044c0664011300d10044c032c011305530044c0e54011303a70044c07540113011d0044c16c40113077d0044c24ac011301290044c01f40113008d0044c251c01130a650044c04440113059f0044c1f7c011307090044c0224021f00c50087c2ffc021f0b0d0087c27b4021f01a30087c165c150d00c5818082812011304550044c0264089500858372802160ada00858370802160ac2008582a980216008a008580608021614a2008580df8021602a200858068802161052008582bd80216001a008580e58021615fa0085803e80216149e00858523802160716008580888021607260085809a80216010a0089803980226003e06ba8042c1ddc010b06d90042c1b94010b06e30042c1b84010b057b0042c0e34010b04990042c1bcc010b04a30042c1254010b04a70042c125c010b048d0042c2994010b06f10042c2714010b0e430042c3274010b0ca50042c1f84010b07110042c0b34010b03270042c0b6c05c9000d83bb80036153e000d836f8003614ca000d83c9800360dde000d803981bda001300450004c0e1c0013000b0004c1b940013056d0004c1b84001305610004c0304001301af0004c0344001300cb0004c1b8c001306e70004c0a9c001305530004c0a4c001302910004c09fc0013027d0004c20a4001300610004c089c001300010004c0dcc001305f10004c17a4001305eb0004c01bc0013057d0004c15ec001303950004c1b2400130a170004c1b14001307650004c0024001b009d0006c31cc001b0b910006c009c001b03930006c04d4001b01330006c1d64001b02bf0006c1b7c001b06c10006c2994001b07050006c020c001b00750006c14f4001b013d0006c0454001b01110006c1ca4001b0b0d0006c16c4001b000d0042c0214011307770044c1e4c01130a9f0044c1bbc01130073037b402160daa0085851280216142a0085800f802160a420085818082812003f00210471400360af2000d82bb800360a2a000d85fe800360a1a000d8287800360a36000d828c80036153e000d85a2800361c860a108005c0004001703730005c17a4001700450005c01bc001703870005c15e4001705770005c0e34001703b10005c0ecc001706eb0005c1ba400170e3f0005c161c001705810005c16240017058b0005c193c001705c90005c042c00170a9f0005c007c001705d70005c0214001700810005c0ebc001701d50005c072c001701d10005c022400170da30005c1b34001706c90005c1b1400170a230005c15bc0017000d0005c2ff40017000b0062c1584018b0e170062c0544018b07290062c19c4018b05530062c04cc018b0a1b0062c0ac40ec9000b82bc8002e0aee000b871f8002e153e000b81c38002e0dd2000b80858002e0762000b80228002e010a000b80408002e0396000b80378002e001a000b85fe8002e071a000b80008002e0bd2000b81d98002e0dd6000b83278002e0b92000b800f8002e075e000b80ea8002e03a2000b80448002e1b46000b83668002e0d92000b83628002e001600c5850c80316056e07648006c0004001b001f0006c175c001b038d0006c01bc001b05e90006c0ecc001b06eb0006c193c001b05c90006c0e1c001b06e90006c042c001b03b10006c0114001b00850006c0204001b03af0006c0754001b01cb0006c0744001b00890006c368c001b06cd0006c1b24001b0a230006c1b14001b05790006c15dc001b0e3f0006c2a7c001b00d70006c0374001b00e30006c0384001b05810006c161c001b0e010006c15f4001b057b0006c1f54001b000d0062c1ecc018b06f30062c1bbc018b03590062c2994018b0a730062c1bdc018b06f50062c1f94018b0ab70062c0afc018b031f0062c0c64018b06c10062c141c018b01cf0062c1c14018b03170062c2a34018b06ad0062c0914018b02690062c2714018b0a170062c0a24018b00b9050c400360dd6000d8000800360766000d832780036071a000d82e4800360faa000d800f800360bae000d8037800360bd2000d81c3800360dd2000d8085800360762000d802280036010a000d804080036075e000d80ea800360396000d80e8800360112000d86d1800360d9a000d8364800361446000d83628003601c6000d8070800360b02000d82c38003606e6000d85af80036062a000d80328003606b2000d84458003604d2000d81ce80036142e000d800680316017200c5800580316143200c583b280316022e00c58154803160ad200c585168286a0173056f005cc15f40173057b005cc385c017300d1005cc054401730bd7005cc03dc0ce1) (ReplayFast.packedGroup 3 0x450038c01c400f70b4b003dc002c00f705b1003dc01ec00ff05d7003fc11dc00ff0721003fc00dc00ff0749003fc2d2400ff0c73003fc107400ff021503ac401ee0dbe007b8532801ee0fbe007b836b801ee0da6007b8367801ee0d96007b8372801ee0ada007b8414801ee0dce007b8371801ee0dc2007b8391801ee095a007b8241801ee057e007b801b801ee0e92007b85a4801ee0f9a007b8639801ee042a044e8038c01ac00e306df0038c299400e307df0038c1b5c00e306d30038c1b3c00e306cb0038c3a1c00e305d701f4401160be2004581d78011603aa00458005801161696004584568011607f60045818a80fa2001704c50005c175c09a100098371800260dce00098153800260206))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x718390801c60966007186fe801c6006e007186ab801c6098e007180f9801c615f207588022c0004008b00090022c019c008b006b0022c089c008b06df0022c2994008b07df0022c1b5c008b06d30022c1b3c008b06cb0022c1b94008b056d0022c1b84008b06e30022c09fc008b02750022c20a4008b00610022c1b9c008b006f0022c35e4008b) (ReplayFast.packedGroup 1 0x1c60dbe00718532801c60fbe0071836b801c60da600718367801c60d9600718370801c60ac200718373801c607d200718261801c608ee))))
def a15 : List (Nat × Nat) := [(0,0x1800bf0308154082011), (4,0xe202fc0fc06102a810405c010), (5,0x3f81f00a503f01e0058028), (6,0xd5e1c407f03c418009203f01e00e4011), (15,0x7c83d81e80f10648300170011), (34,0x3880c005f82940fc06102a8104062024), (56,0x1c407f02f01600aa054029013c07e03801840aa04101600a0048010), (92,0x33c1800ae03201840b805802a814009e04101f00dc06002f016808001c004), (98,0x1fc0fd07d03e01e80e0066830017809d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x850044c0d740113053d0044c1ca4011305b10044c110c011302150232401c614820071803d81e3200af0553002bc15b400af0561002bc12a400af01d5002bc27a400af077d002bc314c00af044b002bc01ec082d0049802280126000200498004801260dce0049837280126052200498370801260ac2004983718012604f60049813a8012604fa004980818012600c2004981138012600de004981c3801260092005780448015e1696005780388015e00ae00cf82508033e095200cf81398033e03aa00cf808e8033e0b6200cf842d8033e13d200cf81cc8033e0332092a802bc2d2c00af06e1002bc1b9400af0553002bc15b400af0561002bc20a400af0805002bc1b9c00af06e3002bc00dc00af00c1002bc032400af00c7002bc1e9c00af0c1d002bc015c019f00850067c2904019f007b03c64015e019e0057829e8015e01d2005782fa8015e02160057802b8043e0a9a010f83948043e125a010f82d88043e06c2010f82218043e0f0a04648085c108c021705d50227403a60be600e981d1803a60e5200e982a6803a6084600e98227803a6046e06688044c0124011300450044c0004011300090044c089c011306df0044c2994011307df0044c1b5c011306d30044c1b3c011306cb0044c1b1c011306e10044c1b94011305530044c15b4011306e70044c0a3c011305610044c1b8c0113027b0044c09d4011301030044c20a4011300610044c20140113006f0044c0e1c0113057d0044c2384011303e10044c0f7c011303fd0044c0fec011302bb0044c00dc011306c30044c0304011307070044c0324011300c70044c056401130c1d0044c0f04011305d50044c17d4011303a30044c02140113053d0044c1ca40113054d0044c1c8c0113026d0044c145c15350085806a8021601a200858065802160dca00858370802161026008586c6802161722008583d8802160d3e0085801581eba009300450024c0004009300090024c089c009306df0024c2994009307df0024c1b5c009306d30024c1b3c009306cb0024c1b1c009306e10024c1b94009305530024c15b4009305610024c1b8c009302750024c040c009308290024c0184009308050024c0e1c0093057d0024c0124010b03e10042c0f7c010b03e90042c0aec010b00370042c1b0c010b00c10042c1c1c010b00c90042c031c010b00cb0042c0344010b01590042c3074010b03c10042c1754010b05f50042c0e8c010b007f0042c204c010b0d8d03f3401fe0a7a007f82a481ca2009300450024c0004009300090024c089c009306df0024c2994009307df0024c1b5c009306d30024c1b3c009306cb0024c1b1c009306e30024c1b9c009302a70024c1b94009302910024c040c009308290024c0184009306e10024c0e1c00930b4b0024c01c400930049003fc010c00ff0037003fc024c00ff007b020b401260aa6004982b6801260ac20049806080126019200498067801260092007f803d801fe00fe008580428022609060089823b80226095200898225802260a8e077c8042c15b4010b05610042c0304010b00cd0042c0324010b06df0042c2994010b07df0042c1b5c010b06d30042c1b3c010b07a70042c113c010b07590042c1134010b0a410042c015c010b0aeb0042c2cf4010b081303ff401fe00fe008583d380216089e00858226802160a8e0085802b824b200ff0483003fc11dc00ff0547003fc015c1259007b83c2801ee03e202148024c154c00930049003dc120c00f70477003dc12a400f70417003dc151c18a50049806880126019e0049806680126018e0049860e80126083a00498211801260f1a00498024801ee182a007b802b801ee1ae2007b859b8204a00e30b4b0038c011400e306e50038c15b400e306e70038c0a4400e301030038c018400e302270038c01bc00e303870038c01c400f7026f003dc07fc00f70bfd003dc128400f70519003dc2a7c00f70037003dc0cd400f70777003dc032400f700c7003dc384400f707a7003dc10fc00f707850230401c6169600718022801c6044e0071836f801c614ca007183ef801c60dae00718369801c60d9e00718365801c60d8e00718372801c60ada00718373801c6051e00718370801c60ac200718371801c604ea00718081801c600c200718402801c600de007181c3801c61592007186ab801c61092007181b0801c603e6007181ce801c6012600718060801c60192007180d7801c600e2007b8250801ee0f4e04608038c0e3400e303950038c37f400e309a90038c25c400e309c30038c17d400e309ed0038c0d9c00e305130038c2a2c08cd0045800080116001200458113801160dbe00458532801160fbe0045836b801160da600458367801160d9600458372801160ada0045837380116051e00458370801160ac2004580818011600c20045803780116070e004581ca8011606fe004580358011600ce00458022801c606e600718038801ee07d2007b8261801ee08ee007b8390801ee0966007b85a5801ee1bfa007b801b801ee1aae007b84e1801ee098e007b805e801ee06c2007b80f9801ee146607588038c011400e303730038c000400e300090038c019c00e3037f0038c089c00e306df0038c299400e307df0038c1b5c00e306d30038c1b3c00e306cb0038c1b9c00e306e50038c0a3c00e306e30038c1b8400e3027b0038c09d400e3006f0038c0e1c00e3085b0038c217400e303990038c01ec00e303fd0038c0fec00e30e870038c145c153500458000801160012004580338011600d6004581bf80116044e0045836f8011614ca004583ef801160dae00458369801160d9e00458365801160dce0045837280116051e00458371801160dc20045813d8011604ea004580818011600c20045803780116070e00458022801c600e2007f842d801fe10ba007f81cc801fe00f6007f81fe801fe07f6007f8743801fe0a2e0a9a803dc1b9400f7056d003dc20a400f706e7003dc2d2c00f701e3003dc077c00f701db003dc082c00f709c1003dc134400f70423003dc16c41929) (ReplayFast.packedGroup 3 0x98372800260dce000981138002600c200098414800260206000982b0800260522000982b6800260aa60009836f8002614ca000983ef800260dae00098369800260d9e00098365800260d8e0009800480116008a004980248015e06e60057802b8022611c2008981f08022607be008981fe8022607f6008983628022605760089801b802260d920089836180226018200898366802260e0e0089836880226010a0089836a802260a7a008983bb802260e520089854f802260b62008982d98022617fe0089859d80ffa00af06e1002bc1b9400af0553002bc15b400af0561002bc20a400af06e7002bc1b8c00af0b4b002bc015c011300370044c0304011300c70044c31cc01130c1d0044c01c40113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x458121801161a2a0045844680116008a0049871e801260dee004983ab8012614a6004983df801260ace0049838d80126017a004981d781ab2008b075d0022c00dc008b00cb0022c0544008b0e330022c38d4008b002b0022c0ebc008b01d50022c1bec008b06ad0022c1bdc008b0255038d4002600020009803780026070e000982be800260dc2) (ReplayFast.packedGroup 1 0x1160ada00458401801160dd600458179801160dd2004581d980116070e004581b780116006e0045846080116119e0045810180116065a00458135801161042))))
def a16 : List (Nat × Nat) := [(4,0x7101800bf03f01840aa041), (34,0x1da4c685540e283f81e40f106a030017e09103f01840b805802080ec03e004), (56,0x15541fc0bc05d82dc13409204881f8038018), (61,0x5e02ec16e09d04d0264124091), (63,0xa081d00aa03c01c00c8052005), (66,0xaa81c40a080f8078030017808003e004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdbd005cc15bc017300b9006ac030401ab00f3006ac034417ad00a1850b802860dd200a1800b802860d9200a182bd802861c0200a182bc802860aee00a1871f80286153e00a180748028601aa00a08074c1b6c01d306ef0074c20c40f2500d581d880356076600d580718035601c200d582c0803560b0e00d58374803560dd600d582be803560af600d581bf8035604de00d58511803560ade00d5805c8035600ae00d580798035601a20bd68050c1bac014302f30050c0cac014303b10050c0ecc014300d70050c0374014300e30050c0384014305810050c161c014306e90050c028401ab0b5f006ac1aec01ab07b3006ac1a1c01ab01d5006ac38d401ab0151006ac38f401ab0693006ac15cc01ab0dbd006ac255c0a2100a1850b80286002e00a18099802860d9200a182be802860af600a180508035601aa00e98068803a602a200e9871a803a60ce200e981d7803a603aa00e980e8803a601e600e98073803a6144600e986de82f5a01cf02f30073c0cac01cf09570073c257c0de900d5817980356065600d582b0803560e9200d58060803561c7a00d581d78035603a200d586de8035612be00d584ab81bd2014302f30050c0cac014306c50050c0e140143056f0050c15c4014305730050c288c014307590050c255c014301f30050c011401430e350050c0ebc014301d50050c257c0de9004580a28011602920045860e801161c66004584068011606da07848014c15e4005305770014c002400530e3f0014c2a7c005303b10014c0ecc005300d70014c0374005300e30014c0384005305810014c161c00530e010014c1ba4005306eb0014c00040053006f0014c0e1c0053057d0014c15ec0053038d0014c1b7c0053079f0014c2ff400530a650014c29cc005306ef0014c1f7c00530ab70014c368c005306cd0014c1b24005306c50014c2384005302bf0014c0bcc005306c10014c1c14005300290022c286c008b00890022c0284008b02030022c0a9c008b0c3d0022c09ac008b02ad0022c3454008b0a190022c0dd4008b0045006ac1d9401ab075d006ac158401ab0e35006ac04cc01ab0151006ac2ebc01ab00bd006ac203401ab0571006ac042c01ab023703ac402860d9200a1836f8028614ca00a1855b802860dd200a1850b802861a7e00a1808780286014200d581378035604e600d5851180356144200d582b780356193600d580688015a014306eb0050c0bcc014306e90050c0ecc014300450050c38d4014301510050c1a4c01430dbd0050c38bc014305d70050c30fc01430afb0050c27040143050b0050c18e4014306970050c20e4014303170050c22e4014301cf0050c08fc0415008981b88022600860089801f80226006e0089810d81d92008b03b30022c0ebc008b01d50022c276c008b06f70022c0d64008b00890022c1a0c008b08390285400a6001200298700800a60dbe00298532800a6156e002982be800a614e6002983ef800a61b4600298366800a60d9200298362800a6057e00298360800a60e0a002982bc800a60aee0029871f800a6153e00298037800a617fa00298375800a6000200298470800a605e6002982bd800a60f3e00298377800a60762002981d9800a601c600298070800a60b02002982c3800a60dd2002981c3800a6071a00298401800a6008a002983b2800a6040200298074800a601a2002980a8800a601fe002980148028606fa00a18088802861b7a00a187178028612c200a181b8802861c6a00a181d78028603aa00a184af81bda005306df0014c2994005307df0014c368c005306cd0014c1b24005302f30014c1b14005307650014c0804005300cf0014c0ecc00530d150014c06bc005301990014c03540053056d0014c200c0053057b0014c15e4005305770014c38fc00530a9f0014c1e7c005306ef0014c0ec4005300e30014c03840053058b0014c1624005305810014c3804005303870014c285c005300e70014c0cb400530a190014c3704005305530014c1c2c005307290014c00a4014303970050c073c014300590050c0e74014303190050c1afc014301d104f640166065a005984fb801661b8a005983ab80166075e005981cc80166125606f68014c0dcc005306df0014c299400530ab70014c15f400530a730014c1b14005302bf0014c1b04005307050014c0bcc0053057b0014c1bc4005305230014c0e3400530a450014c1c3c005300590014c0284005300a30014c068c005306bf0014c00a4022b0a23008ac151c022b0a21008ac0c34022b0753008ac0c940d590029830b800a61bfa00298125800a606420029837d800a6138e0029801481d6200b30379002cc169c00b305ab002cc0164022b0b07008ac288c022b06bf008ac185c1bf90111869f80446021e0111848680446176e0111802e82912021f01750087c05dc150d00ff8366803fe06fe00ff8135803fe04de00ff850b803fe1b0200ff869f803fe121a00ff80ba803fe02ee0a868074c000401d300090074c1b7c01d30a650074c1f7c01d30da30074c1b3401d306c90074c1b1401d308e10074c1bac01d3038d0074c0ec401d305870074c160401d303b30074c038c01d3079f0074c15e401d305770074c38fc01d30a9f0074c01bc01d30bfd0074c15ec01d306ef0074c380401d30ab70074c15f401d30a730074c0afc01d306c10074c1c1401d300450074c1d9401d302010074c15b401d308030074c0bcc01d300d70074c037401d303870074c03a401ff0371007fc010c01ff003f007fc011c01ff080d007fc1d6401ff05d5007fc042c01ff037f007fc09ac01ff0791007fc234401ff0383007f4042e1202010b82658142a01d302010074c0bcc01d30e3d0074c1bdc01d300570074c033c01d30d150074c02f401d303af00444033e0d8a00cf82b48033e0ace00cf84068033e144200cf81188033e03c608808044c1ab4011309db0044c0c4c011303590044c1a0c0a15005781bf8015e04e6005780608015e0ace0a208024c1ab4009309db0024c1c6c009303590024c0c640ead) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b850c8006e0d8a001b84708006e0112001b83b28006e002e001b80508006e17c6001b83d28006e13ea001b83508006e0e06001b815f8006e0d82001b83828006e0172001b83068006e003600238011801161c6a004583a4801160ae2004583ac8011603e600448011c0ebc004701d50011c074400470e770011c2f9c0047065d0011c23940047064d0011c295c004702850011c0cc41079001b80998006e018e001b80658006e183a001b84908006e1c66001b84068006e0036002381b68008e0f5e00238011803560eb200d580f981e1201730561005cc285c017306c9005cc0ec4017303b3005cc038c017300e1005cc160401730587005cc1ba4017306eb005cc15f40173057b005cc288c0173) (ReplayFast.packedGroup 2 0x1b80148006e0542001b81588006e0556001b81578006e0af2001b82bb8006e0012001b871f8006e153e001b81d88006e0766001b806b8006e01ba001b80718006e0b02001b82c38006e1c02001b83748006e0dd6001b80008006e00de001b81c38006e0afa001b82bd8006e071a001b83648006e142e))))
def a17 : List (Nat × Nat) := [(13,0x31a030017e0bb03f01840aa041), (20,0x3f81800bf03f01840aa041), (36,0x4001fa0f907903c41a80d00678314160084), (43,0xbf0140078830016209102080f8078020), (44,0x7690bc03f81e20ec068033c1600af03f01d00b0038), (68,0x174038a0cf05f82ec0fc06102a8104042010), (92,0x31a07141800ae05601840aa04101f00dc04000e), (103,0x2fc034016009f0488238082039), (115,0x1da42000ff07903c419e0b005682440f8078), (116,0x3b41cfcd5e072), (133,0x7f034019e0b0050026412409104701f8098048), (135,0xed46af037819009e02f), (136,0x3b51abcaa812e039019009e03e01d80c005e004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd0008c0224002302b70008c0284002307270008c154c002300ff0008c045c0023037f0008c01ac002300670008c0044002b0139000ac38d4002b0043000ac00fc002b0053000ac0144002b005f000ac0174002b0b31000ac0e5c002b005b000ac0054012307310048c1cd401230091004fc0e94013f018f004fc1bcc013f0351004fc1fb4013f083d004fc073c013f03a9004fc0cec013f0941036e400560aa6001582bc80056180200158606800561812001584d380056013e0015800a8028e075200a384d18028e035600a380da8028e1c4a00a380488028e0de600a381d28028e06a208a0802dc0e5c00b700a7002dc06b400b70733002dc024400b70c0d002dc0e9400b7018f002dc1d9c00b706f3002dc1e2c00b70351002dc1b7400b707ed002dc20f400b7033b00e7401460aa6005182be801460af20051802d80146014600518052801460e660051848e8014600a20c7a802dc269c00b70a7b002dc302400b70051002dc1cbc1239005381d88014e07660053806b8014e01ba005386a88014e0e3a005382a98014e0ada005383668014e0f52005381c68014e1066005383508014e16820053858b8014e01c6005380708014e0b16005382c48014e0af2005382928014e00b6005380a18014e0e5e005383998014e123a005386968014e00a6013d81d4804f2028703b100a1c0ecc028700d700a1c037402870d5100a1c1c740287005b00a1c14940287056d00a1c038c028700e100a1c16240287058100a1c15dc02870c0100a1c301402870c0d00a1c302c02870c0300a1c239c0287014300a6c0294029b00a700a6c065c029b091d00a6c3164029b005300a6c267c029b066d04954050e0762014381d98050e01ae0143806e8050e1aa20143838e8050e00b6014382928050e0aa6014383668050e0f52014381c68050e1066014383508050e16820143858b8050e01c6014380708050e0af2014386968050e07520143809e8050e0b2a014380298050e0ece014384d18050e123a014380d4827b2027b032b009ec1f7c027b0a65009ec2c64027b03b3009ec2cc4027b0e37009ec1b74027b034b009ec2424027b07ed009ec20f4027b0a27009ec332c027b06f9009ec1944027b02ed0730404e60afa01398004804e60dd601398374804e60762013982c3804e60b02013982c4804e60b16013981d9804e601c201398071804e60ada013982a9804e6070e0139808b804e600d601398033804e600220139800d804e601ae0139806e804e600de013982bc804e60aee013980a8804e60296013980a6804e6029e013980cd804e6036201398396804e60d2201398600804e6180a01398606804e6181601398604804e6180601398021804e6007e0139800a804e6134e01398292804e600b601398473804e6123a0139862c804e600a601398336804e61256099e800ac15e4002b00a3000ac027c002b005d000ac268c002b076704f64004601ea0011800880056002a0139807c804e618f601398396824da022f03b1008bc1604022f0587008bc1ba4022f06eb008bc27a4022f0151008bc045c027300f5009cc03e4126d011784f48045e01a2011782b68045e0762011781d98045e01c6011780708045e0afa011782bd8045e17860117849f8045e00b60117802e82ea201ff07df007fc002401ff03b1007fc0ecc01ff00e1007fc1ba401ff0b19007fc03f401ff00d7007fc037401ff0d51007fc006c01ff071d007fc1b3401ff06cf007fc1b2c01ff06c7007fc2c5c01ff02bb007fc1b0c01ff0a65007fc01bc01ff0b41007fc20cc01ff07a9007fc00a401ff00e3007fc1bac01ff0001007fc0e1c01ff057d007fc0ebc01ff0047007fc075401ff01d1007fc1bcc01ff06dd007fc04ec01ff00ff008bc2384022f0707008bc1c84022f0d3f008bc01ac022d00ff83ef803fe076200ff81d9803fe01c200ff8374803fe163200ff807e803fe162e00ff8419803fe0f5200ff806b803fe01ba00ff86a8803fe0d9e00ff8071803fe0dd600ff82be803fe071a00ff8179803fe040200ff84ac803fe01fe0139815f804e60d8201398382804e61a7e0139808b804e606fe0139868a80122022f056d008bc2c64022f07df008bc2a44022f00d1070b403fe0ada00ff8365803fe0e4200ff8575803fe0e4600ff8035803fe14e200ff80688385a011300fd0044c15b40113032b0044c2994011306c70044c2fdc011307650044c0a64011302f30044c1b04011307050044c34fc01130089007fc03fc022f0a91008bc099c022f00d1008bc011c018100ff8195803fe05e600ff8044803fe0d8e00ff81bf803fe00ce00ff8391803fe12ae00ff836e803fe004600ff81b8803fe022e00928044c15ac011305670044c1bcc011307210044c0d44011302730044c0c5410e9001b80148006e0012001b81d88006e0766001b806b8006e01ba001b86a88006e0d9e001b83658006e0d8e001b80718006e01c2001b82c48006e0b02001b82c38006e0dd2001b83758006e0002001b80378006e070e001b82be8006e0af6001b81c68006e055e001b81558006e0562001b81508006e003600898366802260da2008986d1802260f56008983ef8022610660089858b802261632008985a08022614ca00898350802260656008980508022601fe008981b880226008e0089801b80226011201398049804e617ee0139814c804e60d8a01398179804e60d8201398393804e60e4a01398382804e601fa0139869f804e6022e01398711804e60e4601398137804e603e6013983cc82a9a022f037f008bc019c022f0799008bc2a9c022f01f303914045600d60a92807fc008c01ff06dd007fc0d2c01ff083d007fc0e9401ff00d5007fc1bcc01ff01d5007fc251c01ff019b071a40356069600d5832e80356066200d584728035611d200d583268073a0143032b0050c15ac014305610050c159c014306f30050c2064014307270050c0d44014302f30050c2884014302730050c0c5410e9004580ea81e52004701d10011c15cc00470e350011c05440179) (ReplayFast.packedGroup 3 0x7230028c014400b70721002dc151c00b70729002dc01dc00a7056d0029c1e4400a7004700604014604d6005181958014600a2005380118014e0dba005381a58014e1212005384e78124a00a303710028c010c00a3016905f84005612ae0015836e800560046001581b8800560126001580f9821f2002300090008c0ec4002303b30008c035c002300dd0008c35440023001b0008c1b240023071d0008c15b4002306eb0008c00a40023006f0008c2d040023032b0008c1ea40023038d0008c20cc002306a10008c1f7c00230a650008c2c6400230b170008c1b3c002306cb0008c038c002300e10008c162c002305890008c1604002305870008c1ba4002300010008c0e1c0023057d0008c1c940023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c90008c1c740023056d0008c1bac002300290008c01bc00230b410008c0cac002307df0008c2994002306cf0008c1b2c002306c70008c162c002305890008c1604002305870008c1ba4002300010008c0e1c00230011000ac0ad4002b02b9000ac0284002b0727000ac2fdc002b0765000ac154c002b02f3000ac080c002b026b000ac005400a3) (ReplayFast.packedGroup 0 0x8c0024002303b10008c0ecc002300d70008c037400230d510008c006c0023))))
def a18 : List (Nat × Nat) := [(8,0x6b12fc830017e07e030815408201e), (13,0x30017e0bb03f01840aa041), (17,0x18007d03081700b004f02080f8070020), (34,0xf207603a01840bc05c02c0104070020), (41,0xa003000c204101f00ec070030), (80,0x76b31b03fc1e20cf05b0104072010), (106,0xff07e83e81f20f707903c418a0bb), (138,0x3ab1c0caa812e037019008203e01780a401c004), (139,0x1c506002000dc06102a810407c03b01c00dc06002f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x395002ec014c00bb037f002ec016c00bb0023002ec02f400bb0e3d002ec0ebc00bb005d0051c039c014707030051c2f9c01470e770051c0244014702850051c19740147037f0051c1e4c01470ab70051c1a84014700890051c0d1c0147033b0051c0cf401470d610051c017c01470e2f0051c0ae4014702030051c073c0147009f0051c14140147030f0051c0bd4115d009f81758027e1c8a009f80fb81d6a012306990048c1a5c0a090089830b802260cba0089841e80226113a008981988295a00bb0387002ec002400bb06e9002ec0ec400bb0587002ec160400bb06eb002ec00a400bb0011002ec368c00bb06cd002ec000400bb06c9002ec1b1400bb08e1002ec016c00bb0023002ec0dfc00bb0e01002ec1e4c00bb038d002ec2adc00bb06a1002ec006c00bb0a1b002ec15e400bb0577002ec38fc00bb0a9f002ec0ecc00bb00d7002ec037400bb058b002ec162400bb006f002ec394400bb0dbd002ec0ad400bb02b9002ec0cbc00bb0765002ec04cc00bb005d0044c2f9c01130e770044c19740113005f0044c3584011303070044c1d64011307a70044c394c011301470044c03d40ce1005f83038017e0cba005f83098017e0666005f84508017e115a005f819d8017e062201ce802ec0bcc00bb07ed002ec273c00bb0089002ec1a040a0d00518364801460d8a00518470801460ada005181c38014614ca005186b58014600a2005d81958017605e6005d80298017606fe005d802d801760046005d871e801760dba005d83798017612ae005d873080176062a0e50802dc0dfc00b706c9002dc1b1400b70371002dc010c00b7003f002dc00dc00b70765002dc0ae400b70201002dc285c00b70dbd002dc01ac024d00118014800460012001181d88004607660011806b8004601ba001186a8800460d9e001182c0800460b0e00118374800460dd6001180008004600de001181c380046071a001183ef800461066001185a08004614ca00118195800460022005b83628016e11c2005b81798016e00a2005b802d80176075e005d81a58017606a2005d836e801760de6005d8011801761b32005d81b8801760086005d801f80176006e005d802f801760f32005d855380176101a005d83ac801760eca005d86e0801760bee005d80fa801761202061c802dc000400b70009002dc1bac00b703b1002dc0ecc00b700d7002dc037400b70d51002dc1b3c00b70029002dc01bc00b70b41002dc1f7c00b70a65002dc004400b70051002dc20cc00b7057d002dc2c5c00b706c5002dc0afc00b706c1002dc1c1400b708e1002dc0bcc00b7032b002dc1ea400b7038d002dc1a8400b70b19002dc006c00b700e1002dc162c00b70589002dc160400b70587002dc1ba400b70387002dc016c00bb005d0048c1bcc012309590048c288c0123056f0048c02240123026b0048c09cc012308d30048c288401230091004fc017c013f0047002b402460a8e009181d88024607660091806b8024601ba009186a8802460d9e009180718024601c2009182c5802460b12009181c38024601a20091839480246009e00918515802460aa601708027c03f4009f0d3f064d4012e0732004b83258012e0612004b84988012e1996004b80258013e009e0a2a8044c288c0113056f0044c1fb4011308750044c28f4011306830044c0c54011304f70044c13f401130a210044c3944011305530044c151c0113072900294017605e6005d8362801760656005d81c380176074e005d80ea8017600ba008981d280226128e008980cc8022603360089871a8022606e20089802180226006e00898406802260eca008981008022600be008983f68022610ea00898440802261202008983288022603c60854802fc0dfc00bf026f002fc02fc00bf056f05114017603aa005d83d4801760fbe005d8532801761066005d8350801760d8a005d81798017600b6005d8195801761632005d81c3801761142005d802e8017e06fe005f81358017e04de005f81398017e11a6005f85118017e1442005f81008017e0ade005f805f8017e02a2005f80cc8017e1b32005f871a8017e1256005f836e8017e06e2005f81cc8017e02aa005f84778017e1116005f84a98017e0c9a005f81658017e0c3a005f84e28332a00bb03a9002ec0bcc00bb07ed002ec21dc00bb0875002ec0e7400bb0657002ec0e6400bb01cf002ec24ac00bb030b002ec066c00bb01b5002ec38d400bb08a7002ec0dc400bb06dd002ec1e6400bb0909030e4016e0656005b81c38016e0512005b815b8016e1142005b83b28016e006e005b80118016e0dba005b85b48016e0de6005b80ea8016e1c6a005b80a88016e0336005b83458016e1256005b81cc8398200a306c50028c238400a303830028c15a400a3056b0028c159c00a300a10028c203400a306f30028c288400a302890028c078c00a303510028c09cc00a3031505b1400460012001183758004600520011803780046168200118195800460f52001181c680046106600118350800460fbe00118532800460036001181d88004607660011806b8004601ba001186a8800460d9e001182c5800460b12001182c0800460b0e0011837480046000200118364800460e3a001182b6800460022005181b780146006e005180288016e0ad6005b80508016e0de6005b81448016e06a2005b84508016e0752005b85b48016e0dba005b80e88016e161a005b80d8838d200a303b10028c0ecc00a30d510028c1b2400a3071d0028c15b400a306cd0028c1bac00a30b410028c0cac00a307a90028c20cc00a306a10028c1f7c00a30a650028c1b3c00a306e90028c0e1c00a300230028c1b7400a3034b0028c005400a3037f0028c014c00a301510028c014400b70e35002dc0a2400b701d5002dc228400b70b690379401460d96005183938014611a6005182a98014604d6005181348014604ca00518470801460e4200518394801460a8e0722800ac0ecc002b07ed000ac2dcc002b06f9000ac20e4002b0e2b000ac1ab4002b0319000ac0c2c039d) (ReplayFast.packedGroup 3 0x5d81c3801760706005d82b4801760ac2005d82b380176101a005d850c801761442005d80f180176056a005d815b80176142e005d83b280176002e005d801b801760266005d8729801760eb2005d811b8017611ba005d81b48017604f2005d85c580176137a005d8031801760292005d86de801760ce2005d8079839a200a300090028c380400a3057b0028c01bc00a300010028c1bac00a306e90028c0ec400a305870028c160400a303b30028c035c00a300dd0028c354400a306cf0028c00a400a300110028c368c00a306cd0028c006c00a30a1b0028c014400bb0793002ec1b2400bb06c5002ec238400bb056d002ec15e400bb0577002ec38fc00bb0a9f002ec03a400bb0387002ec0e3400bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x290031c006c00c700110031c368c00c700010031c1b3400c706c90031c1b1400c708e10031c017400c700510031c054400c700a30031c034400c703870031c018c014b00b90052c1d94014b02b7050c4028e01ea00a3807c819c200c706cd0031c285c00c701330031c005c00c706710031c03cc1cd1005d8366801760d92005d8362801761436) (ReplayFast.packedGroup 0 0x31c002400c706eb0031c1ba400c703b10031c161c00c705810031c162c00c7))))
def a19 : List (Nat × Nat) := [(8,0x1ac41800bf03f01840aa041), (10,0xcba1c508003f41e40f1077035019e0b003e01c0098048), (37,0x1d58e0663609403e41e20e906282d815c06401c00c0052024), (39,0x1d58e06554097019009e03e01780b4052004), (40,0xa0030017e07e0308154082038), (45,0x63407f833c17e0910308104062021), (46,0x65c07f833c17e0ba04881840b80580278104072014), (47,0x2000ff07e83e41e40ee06f035c18a0a9), (49,0x1800bf05702b00fc06102a8104060020), (68,0x1dac2000ff07e83e81f20f2077037815a07e), (72,0x38a0f007281c0098048), (79,0x10007e83d01c00cf06683001600ad04f024411c020), (81,0xb0033c0c205c02c013c04000f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151002dc052c00b708fd002dc254400b700bd002dc1a4c00b70361002dc1d3400b70383002dc15a400b70567002dc0dfc00b70087002dc203400b70a21002dc23dc00b705d7002dc078c00b70af3002dc05e400b7085d002dc224400b70379002dc0dd400b70363048e400a60d9200298362800a60c2a00298015800a60762002981d9800a601ba00288015c0004005708e10015c0044005706e10015c1b8c005706e50015c1b9c005700610015c20a4005702910015c01ec005707650015c2034005700370015c00ac00b7011f0505400a60c2a00298000800a60d9200298362800a611c2002980f9800a60022002980e5800a600de002980148016e0eca005b801b8016e026a005b802d80176009a005d81c580176014e005d80928017601ae005d80a88017607620228802dc004400b7002b002dc04d400b70037002dc000400b706c9002dc1b1400b708e1002dc072c00b70387002dc174c00b70829002dc1e1400b703b1002dc203400b70581002dc346c00b70a0b002dc054400b70a19002dc36dc0d25004d8008801360eca004d801580136006e004d830a801360002004d84708013603e6004d81d68013600de004d81c380136071a004d80268016e0b6e005b82ee8016e0b8a005b871c8016e1182005b846a8016e00a2005b84068016e0ad2005b808f8016e1416005b83708016e0762005b83748016e1072005b84f88016e0b0e005b806b8016e0046005b82848016e0a0a005b81908016e04de06248028c08dc00a30b5d0028c1e1400a308df0028c1eb400a3063f0028c085c0c5d004d8008801360eca004d801580136026a004d80008013611c2004d80f9801360396004d81d6801360586004d802380136101a004d811b80136154e004d8131801361182004d810a82352008f00370023c15a4008f011f0023c2d34008f0a0b0023c0d7c008f06e10023c2244008f03b10023c1a2c008f0151068d400ae026a002b801b800ae0396002b8063800ae028a002b8114800ae1a3603b08014c1854005300010014c1b14005308e10014c07cc005300110014c072c0053006f0014c0184005302010014c08bc005303b10014c1ba4005309950014c161c005305810014c035c005300a70014c21fc005308ef0014c25bc0053035f0014c2884005305670014c006c0053080d0014c010c00530b4d0014c05141c69001b83c28006e03b2001b810e8082a002300010008c01bc002300090008c0ec4002303b30008c1bac002300dd0008c035c00230011000dc368c003706cd000dc1b24003706c5000dc238400370047000dc029c0037001b0014c0dc4005300430014c00fc005300370014c2034005307590014c1d94005305d50014c07cc005306150014c2654005302010014c231c0053087f0014c23bc0053021d0014c07640415001b80378006e0012001b83758006e0762001b81d98006e01ba001b806b8006e0002001b80088006e1b46001b83668006e0d92001b83628006e11c2001b80538006e008e001b83748006e0b0e001b82c08006e0b16001b80148006e0036002b802e800ae00a2002b80a8800ae01a2002b8065800ae018e002b8064800ae1436002b8071800ae01c2002b82c4800ae070e002b82be800ae0146002b802d800ae142e002b8026800ae1432002b815b800ae0eca002b8099800ae0f4e002b8719800ae0ce2002b83ac800ae06da002b80158018e01e6006380f98018e0c2a006383c28018e0d6a006384068018e057e006386cb8018e0d82006383d78018e0e0a006382dd8018e0b7e006382e081bf2009b0a170026c1bac009b06e90026c0544009b00a30026c0dec009b00d30026c0344009b00cd0026c0324009b06c90026c1b14009b08e10026c15b4009b03b30026c0ec4009b03870026c2084009b05530026c234c009b07290026c0804009b053f0026c0294009b02bf0026c19c4009b06c10026c03dc009b004d0031c018c0eb100a781778029e05d600a7817981412009b053f0026c23f4009b09510026c1d34009b07690026c301c009b004d0053c01ac127d00a58364802960d8a00a5829f80296057e00a583608029611c200a5810080296142e00a581bd80296071600a580798029600c600a583ac8029611fa00a584a8802960e9a00a583b480296180e00a580268029600d6093e8031c285c00c7022f0031c265400c709610031c23bc00c70e2f06974016e0d92005b83628016e056a005b815c8016e0406005b81318016e1432005b83b28016e183a005b80998016e0f4e005b84068016e0ce2005b83ac8016e0716005b811b8016e132a005b80f98016e11de0aa68023c0024008f06eb0023c1ba4008f03b10023c161c008f05810023c162c008f00290023c006c008f00110023c368c008f00010023c1b34008f06c90023c1b14008f08e10023c0174008f00510023c0544008f00cb0023c031c008f00c90023c286c008f0047002dc016c00c70dbd0031c394400c700a30031c0ad400c702b90031c286400c707650031c307400c701330031c1e9c00c70b8b0031c203400c707590031c0da400c702370031c17540cd1004780048011e0dd6004783748011e0762004782c38011e0b02004782c58011e00520047800d8011e0022004786d18011e0002004783668011e0d92004783628011e11c20047802e8011e00a2004780a88011e1436004781c38011e00c60047802380296006e00a583b280296057200a5815b80296142e00a5850c80296022e00a5807b8029601e609368031c002400c700110031c368c00c706cd0031c1b2400c70a230031c1bac00c706e90031c0ec400c705870031c160400c7058b0031c00a400c7001b0031c000400c706c50031c238400c7005d0031c014400c701510031c032c00c700c70031c032400c70a1b0031c15b400c705890031c028c00c700630052c0ad4014b02b90052c2864014b07650052c154c014b0c1d0052c04cc014b07a70052c2e2c014b07290052c2034014b07590052c0da4014b05470052c08dc014b05d50052c19a41441) (ReplayFast.packedGroup 3 0x5d002dc0ec400b703b3002dc1ba400b7005b0031c160400c700dd0031c035c00c70e350031c17ac00c7060d0031c029c00c701470031c054400c708fd0031c02f400c706930031c1d2c00c703610031c15a400c705670031c0dfc00c70a190031c203400c70a210031c078c00c708f10031c224400c708790031c081c1181005d801f801760022005d80e5801760dca005d8030801760452005d83b280176019207a6802dc1b2400b706c5002dc00a400b70759002dc14ec00b7012b002dc00fc00b70571002dc000400b708e1002dc0dec00b70011002dc072c00b7006f002dc0e1c00b703b1002dc0ecc00b706e9002dc160400b700e3002dc037400b700d7002dc38d400b700a7002dc051c00b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b83ac8016e0b0e005b82c08016e01c2005b806e8016e01ae005b86a88016e0262005b83ef8016e1632005b801f8016e126a005b838e8016e14ca005b80e08016e152a06dc8014c0044005301cb0014c0eb4005300010014c01bc005303870014c1b24005306c50014c238400530029002dc1d6400b70571002dc00fc00b7012b002dc14ec00b7) (ReplayFast.packedGroup 1 0x16e0d9a005b80088016e0396005b81d68016e070e005b80818016e0c1a005b830b8016e0c2a005b81d88016e0766005b83748016e1b46))))
def a20 : List (Nat × Nat) := [(8,0x1800bf03f01840aa041), (13,0xbc04f82741320920488230112084), (20,0x31a033c1800bf05681840aa041), (21,0x5d00e2030017e0bc04e81840aa041), (35,0x11806802fc12208e04602000c205e02a810403e019), (38,0xba00d006783141800bf056827813a0920308154098041), (40,0x1a80bc05b829013a0990490244118088), (45,0x6352e8030017e0bd05681840aa041), (46,0x2e807101800bf030815408201d), (83,0x1a20cf04881c0098048)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b80e58016e075a005b834b8016e17f2005b83ba8016e0e4e005b80948016e031a005b80e282492002b03b1000ac0ecc002b0d51000ac1b3c002b06cb000ac1b1c002b02bb000ac004c002b0bfb000ac1854002b0ae5000ac1b04002b0015002dc0dc400b70037002dc382c00b70299002dc175400b70609002dc19dc00b70d7f002dc18bc00b7021f002dc23cc00b708c7002dc17dc00b701ef002dc218400b7020f0105400560762001581d9800561aa200158367800560d9600158363800560026001585fd800560dd20015871a8005602a2001583498005606fe0015802d8005600460015836e8005606ae0015800a8029613b60358802dc2b9400b70569002dc159c00b70713002dc1c8400b705d7002dc262400b70aab01fa4004e15ca001381d88004e0766001386a88004e0d9e001383658004e0dd2001382b88004e007e0013871a8004e02a2001383498004e017a0013871e8004e06fe001382b48004e0ace001383798004e0e26001383908004e0bae001385558004e07ea0013834c8004e05d2001381ac829d2001f057b0007c00a4001f06cd0007c1b44001f06d50007c1ddc001f0a9f0007c03a4001f00110007c072c001f00010007c01bc001f06e10007c1b94001f06e70007c0184001f08290007c040c001f05610007c15b4001f028f0007c003c0027003f0009c04ac0027053b0009c2bf4002702290009c0324002701990009c23f4002707a70009c0234002703610009c004c00b703dd002dc0f6400b703d7002dc2cec07b5001385a58004e093e0013802e81bd2001f06e50007c1b9c001f028f0007c0a44001f06e10007c1584001f01030007c20a4001f00610007c1b8c001f057b0007c00a4001f06cd0007c1b44001f06d50007c1ddc001f0a9f0007c03a4001f00110007c072c001f006f0007c016c001f000f0009c2d2c002701f30009c01ec002700130052c2bf4014b02290052c0664014b008d0052c1bcc014b06f50052c2994014b005d0052c1e4c0e05005d81908017604de084e8009c07cc002703710009c2cbc002708c70009c09bc002705ef03cd4003e0af6000f80148003e0d9a000f83688003e0daa000f83bb8003e153e000f80748003e00b6000f83718003e0dce000f81538003e0dca000f81488003e0dc2000f813a8003e04fa000f80818003e1052000f80308003e06f6000f80088003e0396000f80008003e070e000f80078004e06e2001380218004e006e001381da8004e034e001385fb8004e0baa0013846e8004e0d8e001384638004e15320013840f8004e06be001382e18004e0d96001381058004e03d6001383678004e181e001381e88004e0da6001381e68004e0dae001380358004e1b0e0013864e8004e02ae001380ad82cc2001f06e50007c1b9c001f028f0007c1b8c001f02a70007c15b4001f06e10007c09fc001f05530007c1584001f027b0007c09d4001f01030007c0184001f08050007c15ec001f00290007c1b34001f06d10007c1b54001f07770007c2a7c001f00e90007c0044001f01cb0007c0004001f006f0007c0e1c001f0afd0007c08a4001f00c70007c0664001f008d0007c003c002703f90009c0f5c00270e770009c2f9c002701350009c30740027065d0009c293c002703bb0009c0dcc002705d502fa4003e15fa000f84148003e00ba000f80078004e07b20013859d80f72001f01bf0007c0344001f00c70007c2bf4001f06e50007c15b4001f06e10007c154c001f05610007c20a4001f08050007c1b9c001f01cb0007c04d4001f0c1d0007c293c001f03730007c021c001f0b3b0007c0fbc001f03bf0007c1754001f05f50007c197c001f03590007c003c0027079b0009c208c00270c2b0009c07e40027071b0009c073c0027020b0009c0b44116d000f857e8003e0dca000f83718003e0dc2000f82be8003e0af6000f81bf8003e04da000f86468003e193a000f86528003e07ce000f80098003e001e0b8c8043c2b8c0779005d8370801760ac2005d80e5801760332005d804680176037e005d80688017615fa005d8372801760ada005d82a9801760dc6005d82be801760af6005d81ed8017607da005d837a80176026a005d819080176149e005d81b9801761092005d81bf8017604da005d864680176193a005d86528017607ca005d800980176001e0b8c802dc1b9400b7056d002dc1b8400b70561002dc20a400b70061002dc004400b701cb002dc000400b7006f002dc016c00bb03c3002ec0f1400bb03c7002ec00dc00bb0749002ec2bf400bb0199002ec0f2c00bb008d002ec2cec0791005b83718016e0dce005b81538016e0dc2005b82b08016e04f6005b813a8016e00c2005b83728016e0022005b80e58016e00de005b85a58016e00b6005d802180176006e005d8207801760892005d822380176023a005d81698017604de005d80cc8017613d2005d86c9801760bae005d80f18217200b70b4b002dc1b9400b706e7002dc0a3c00b7056d002dc1b8400b70553002dc158400b70103002dc018400b70011002dc072c00b7006f002dc2bf400b70229002dc066400b7008d002dc117c00b706f5002dc112400b70dfd002dc04d400b703730527401360052004d802d80136009a002b80158017600ba07588026c0004009b08e10026c0134010f07590043c00fc00c5004d80008013611c2004d8037801360052004d8366801361b46004d85a08013604de004d81d9801360762004d806e8013601ae004d8053801361066004d80f980136009a008781008021e045e087c8031c004400c701cb0031c0ec400c705870031c160400c706e90031c38d400c701b10031c070400c701510031c051c00c700290031c1b3400c70da30031c1f7c00c70a650031c01bc00c70b410031c04c400c703b30031c037400c700e30031c038400c7058b0031c1b4400c707ab0031c0dec00c700010031c0e1c00c705710031c23f400c709510031c38f400c7074d0031c1bcc00c701650031c256400c703570031c1b7400c70ba50031c1d9c13d9) (ReplayFast.packedGroup 3 0x17840c8005e1662001782b68005e0732001780b98005e0e3a001784918005e0552001781538005e0b56001785fb8005e0e4a0017800b801ae00d600a5848e802960e4200a581ba802960bf200a582eb8216a00b70615002dc2b9400b706c1002dc0ec400b703b3002dc035c00b700dd002dc354400b706cf002dc1b2c00b706c7002dc0e3400b70371002dc00dc00b70e0b002dc0a6400b705d5002dc19dc00b7005b0052c0fd4014b06990052c27c4014b02e90052c07ec014b03590052c2f24014b05f70052c231c014b08c90052c0874014b02df0052c082c014b02cf01734016e14ca005b83798016e0762005b81d98016e01ae005b806e8016e1aa2005b83678016e0262005b80708016e0b02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1383748004e0262001380708004e0b12001382c08004e0b0e001383688004e0f56001380268004e0d8a001380e58004e0002001381c38004e071a001380098005617f60015800a8005e0de6001782b58005e00b60017871a8005e008a001780a88005e0382001780a58005e0336001780c68005e0312001783498005e1c7a001783458005e1256) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1381d88004e07660013806b8004e01ba001386a88004e0d9e001383658004e0d8e0013815d8004e0fbe001385328004e00de001385a08004e1632001384198004e0022) (ReplayFast.packedGroup 0 0x4e0052001383668004e001e001386d18004e162e))))))
def a21 : List (Nat × Nat) := [(7,0xe2033c1800bf05681840aa041), (9,0x67830017e0ad04801840aa041), (21,0x2e807101800bf05e01840aa041), (38,0x2e8033c1800bf05681840aa041), (46,0x3f41e20bc05682a812208c), (49,0x71419e0c005f82b412206102a810404001d), (67,0x7101e60a404e8240030010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8107800fe11be003f844b800fe0bce003f82f0800fe00b6003f8468800fe007e006381128018e0cb60063833b8218200b7026b002dc097c00b7094f0282400fe11a2003f8112800fe1006003f8430800fe0536003f83cb819da005303b10014c0ecc005300d70014c037400530d510014c1b3c005306cb0014c01bc005300a70014c0044005306e90014c04c4005300e10014c1604005305870014c003c005301cb0014c0e1c005306c50014c1c8c005306c90014c15bc005306cd0014c368c005306f90014c1f7c005308330014c2c6400530b410014c1a5c00530b2b0014c0b0c005307750014c22040053037f0014c09cc0053026b0014c1c84005307250014c159c005300bf0014c2f14005300d10014c0544005301bf0014c24dc005309230014c36841aed0015800a800a6006e00298021800a606e2002981d8800a607660029806b800a601ba002986a8800a60d9e00298365800a600de00298053800a6002200298374800a6026200298070800a60b02002982c3800a6001e002980e5800a6070e002981c6800a60052003f8362800fe0e46003f8364800fe0ade003f8366800fe1b46003f8419800fe1682003f8009800fe04e6003f8135800fe06fe003f8390800fe0e4a003f82b3800fe02f2003f805f800fe178a003f8068800fe02a2003f80df800fe126e003f8491800fe1b420d768014c2034005307650014c0804005308ef0014c21fc005301e50014c076400530029001fc1424007f040b001fc186400350029835d800a60402002982ea800a61cae0029851d800a6081a004c800ac00dc002b0043000ac0dc4002b006f000ac0ec4002b03b3000ac0374002b00d7000ac029c002b0011000ac1ba4002b0131000ac038c002b00e1000ac161c002b0e01000ac003c002b01cb000ac0e1c002b057d000ac15ec002b038d000ac0eac002b0573000ac00540053080d0014c1d94005305d50014c0804005308ef0014c00a4007f087d001fc21fc007f037f001fc078c007f01e5001fc0764007f06bb001fc1bb4007f003f002dc1a6400b70a77002dc28ec00b7004d002dc2adc00b70409002dc1dd400b701a105e7401360416004d833b801360c5e004d810e8013604260860801fc2854007f037f001fc102c007f04cf001fc12f4007f0505001fc12bc007f0709001fc159c007f026b001fc0afc007f07df001fc02fc007f04d7001fc1b04007f00d1001fc1c14009d00298037800a60762002981d9800a601ba0029806b800a6014e00298100800a611de002982ea800a60756002981ca800a603ea002980f6800a6002e00298104800a60052003f8105800fe0ba2003f8413800fe0bce08968014c0ecc005303b10014c035c005300dd0014c01bc005300a70014c0804005308ef0014c07d4005301ed0014c005c005302090014c0dfc005305d50014c15cc005303ab0014c0044005306e90014c04c4005305810014c161c0053000f0014c072c005303ad0014c0e1c005303950014c083c005308df0014c225c005306690014c220c005303830014c1824005300bf0014c230c005300d10014c0544005301af0014c24dc00530c550014c27b4005300f30014c36840053039d0014c00a4007f0697001fc253c007f02d7001fc0dd4007f025f001fc24fc007f08b1001fc1e8c007f03590445400a606fe002981d8800a607660029806e800a6144e0029806b800a601c600298070800a6070e002982be800a60af600298267800a60df200298282800a609ee002980b1800a604d60bd6800bc2204002f0901000bc0764002f040b0105400560762001581d98005601ae0015806e800561aa2001583678005600de001580538005601c2001582c0800560b0e00158374800560022001581c3800560d8a00158364800560d9a001586d1800561066001585a080056002a001783cc8005e0026001781618005e03ea001780f68005e1102001785138005e165606f8800ac1b14002b0573000ac0eac002b06cb000ac04c4002b01cb000ac0dfc002b0273000ac09ac002b0721000ac1c94002b0567000ac05e4002b00bf000ac2f14002b0bcf000ac0344002b0151000ac35dc002b00f5049b4004e0f320aa68007c01bc001f00290007c1b34001f06d10007c0134001f000f0009c0ec4002703b30009c1ba400270da30009c1eac002705870009c1604002700d70009c037400270d510009c1f7c002708330009c2d04002706cf0009c2994002706cb0009c004c002b00a7000ac09bc002b0015000bc1bcc002f0959000bc0d5c002f06dd000bc005c007f0615001fc07cc007f003f002dc0dc400b707990553400fe0ae6003f8008800fe0396003f81c3800fe1c6a003f8011800fe0362003f82b3800fe13da003f8390800fe073a09ba800bc00a4002f06cd000bc003c002f0da3000bc1f7c002f0a65000bc0054002f06f3000bc01bc002f0b41000bc1b44002f07ab000bc004c002f0959000bc0d5c002f06dd000bc09bc002f03b1000bc0ecc002f00dd000bc035c002f00a7000bc3544002f06cf000bc1b2c002f06c7000bc20cc002f0581000bc161c002f06e9000bc0134002f0387000bc00fc002f0063000bc008c002f0569000bc159c002f0bed000bc1c84002f05d7000bc078c1889001580378005600520015836680056001e001586d1800561682001580098005604de001581d88005607660015806e8005601ae00158053800560fbe00158532800561066001582c4800560b02001582c3800560da2001583d5800560dd200158008800560396001581c3800560ad60015800b80056007e0015871a8005600c6001580118005603360015836e80056125600158190800560c2e001581cc80056002a005b84448016e03ee005b81ac8016e0d2e0456801fc0dc4007f003f002dc1e6400b70aa5002dc2c5408ad001781378005e0c2a001780f98005e002a001781b88005e0f320aa6800ac15ac002b0e35000ac008c002b019b000ac1b74002b092b000ac0c84002b0399000ac2134002b0889000ac193c06b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f10014c289c00530029001fc00dc007f02c3001fc005c007f0881001fc2034007f035f001fc15a41699003781c3800de0d2600378201800de1b6a003782b7802f2002b006f000ac0ec4002b03b3000ac0374002b00d7000ac029c002b0581000ac3804002b000f000ac0044002b01cb000ac0eb4002b0387000ac0e34002b0371000ac010c002b0037000ac0054007f01f5001fc07b4007f01f1001fc289c007f0029001fc2034007f0765001fc1754007f0201001fc005c007f037f001fc0824007f003f002dc174400b70403002dc2adc00b708df002dc225c00b7056f002dc299400b70407002dc0e0c00b70609002dc02fc00b701990094400fe014e003f8100800fe002e003f82ea800fe0416) (ReplayFast.packedGroup 2 0x3f81d8800fe0766003f806e800fe01ae003f8210800fe08fa003f8267800fe008e003f841c80b0a005300110014c072c005300150014c0e1c005303b10014c161c005305810014c1ba400530e350014c0544005306930014c0dfc005301450014c01bc005303b30014c0374005300d70014c029c0053000f0014c07d4005301fd0014c07b40053))))
def a22 : List (Nat × Nat) := [(7,0x33c1800bf05681840aa041), (9,0x68033c18a0b0050024812208c), (10,0x38a0cf06002fc13a0910308154082021), (11,0x68033c1980b0050026412208e0450210098048), (20,0x38a0cf06002fc13a09104681840aa041), (27,0x2800cc06002fc1580930400130082020), (31,0x38a118068033c1980bf0560278130092048823010006102f015408202c), (38,0x7903681a80cf050027c13a099049023810c084)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa7001fc003c007f0013001fc08bc007f0237001fc00fc008706870021c1a64008709f10021c0b0c008708910021c0d7c008700430023c15a416990043835d8010e0396004383498010e101a0043820f8010e0866004383628010e0ade004380338010e00ee004381ac8010e0e4a0043871e8010e0e960043820c8010e086a00438526810b2007f0011001fc072c007f0387001fc0ec4007f0587001fc1604007f06e9001fc38d4007f0151001fc1a4c007f0145001fc01bc007f03b3001fc0374007f00d7001fc029c007f0131001fc003c007f003f0021c15bc008700670021c01dc00870e3d0021c1d2c008700bd0021c15a40087041b0021c10dc008704250021c10e40087042f0021c0cb41499) (ReplayFast.packedGroup 1 0x1fc38d4007f0151001fc1a4c007f037f001fc0514007f03b3001fc035c007f00dd001fc3544007f06cf001fc01bc007f))
def a23 : List (Nat × Nat) := [(31,0x71419e0c005f827412409104602000fe06102e01600aa04f022810407c020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1887 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1887 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1887 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1887 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1887 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1887 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1887 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1887 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1887 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1887 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1887 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1887 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1887 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1887 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1887 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1887 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1887 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1887 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1887 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1887 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1887 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1887 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1887 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1887 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1887 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1887 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1887 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1887 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1887 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1887 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1887 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1887 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1887 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1887 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1887 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1887 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1887 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1887 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1887 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1887 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1887 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1887 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1887 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1887 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1887 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1887 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1887 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1887 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1887 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1887 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1887 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1887 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1887 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1887 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1887 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1887 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1887 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1887 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1887 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1887 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1887 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1887 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1887 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1887 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1887 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1887 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1887 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1887 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1887 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1887 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1887 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1887 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1887 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1887 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1887 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1887 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1887 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1887 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1887 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1887 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1887 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1887 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1887 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1887 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1887 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1887 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1887 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1887 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1887 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1887 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1887 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1887 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1887 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1887 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1887 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1887 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1887 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1887 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1887 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1887 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1887 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1887 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1887 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1887 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1887 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1887 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1887 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1887 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1887 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1887 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1887 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1887 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1887 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1887 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1887 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1887 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1887 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1887 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1887 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1887 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1887 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1887 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1887 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1887 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1887 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1887 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1887 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1887 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1887 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1887 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1887 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1887 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1887 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1887 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1887 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1887 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1887 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1887 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1887 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1887 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 34, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1887 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8994) : outRef i%2≠0 → outRef i/2<1887 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he105_123 : i<7872
      · by_cases he105_114 : i<7296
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
              · by_cases he112_113 : i<7232
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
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
      · by_cases he123_132 : i<8448
        · by_cases he123_127 : i<8128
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
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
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
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
        · by_cases he132_136 : i<8704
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
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8994 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8994 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8994 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8994 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8994 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8994 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8994 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8994 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8994 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8994 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8994 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8994 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8994 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8994 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8994 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8994 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8994 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8994 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8994 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8994 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8994 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8994 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8994 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8994 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8994 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8994 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8994 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8994 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8994 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 31, newAt (1856+i.val)<8994 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1887) : newAt i<8994 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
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
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
